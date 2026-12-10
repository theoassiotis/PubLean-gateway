module

public import LaguerreEvolution.Internal.ExponentialPolynomialMomentDeterminacy
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace LeanGateway.WishartLaplaceUniqueness

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {α : Type*} {m : ℕ}

/-- Compactification by a finite family of nonnegative linear tests. -/
def expCoordinates (q : α → Fin m → ℝ) (x : α) : Fin m → ℝ :=
  fun i => Real.exp (-(q x i))

theorem measurable_expCoordinates [MeasurableSpace α]
    {q : α → Fin m → ℝ} (hq : Measurable q) : Measurable (expCoordinates q) :=
  Measurable.of_eval fun i =>
    Real.measurable_exp.comp ((measurable_pi_apply i).comp hq).neg

theorem expCoordinates_injective {q : α → Fin m → ℝ} (hq : Function.Injective q) :
    Function.Injective (expCoordinates q) := by
  intro x y h
  apply hq
  funext i
  exact neg_injective (Real.exp_injective (congrFun h i))

theorem norm_expCoordinates_le_one {q : α → Fin m → ℝ}
    (hq : ∀ x i, 0 ≤ q x i) (x : α) : ‖expCoordinates q x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  change ‖Real.exp (-(q x i))‖ ≤ 1
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hq x i))

theorem eval_monomial_expCoordinates (q : α → Fin m → ℝ)
    (d : Fin m →₀ ℕ) (c : ℝ) (x : α) :
    MvPolynomial.eval (expCoordinates q x) (MvPolynomial.monomial d c) =
      c * Real.exp (-(∑ i, (d i : ℝ) * q x i)) := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [expCoordinates, ← Real.exp_nat_mul, ← Real.exp_sum,
    ← Finset.sum_neg_distrib, mul_neg]

theorem integrable_exp_linear_nat [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {q : α → Fin m → ℝ} (hqm : Measurable q) (hq : ∀ x i, 0 ≤ q x i)
    (d : Fin m → ℕ) :
    Integrable (fun x => Real.exp (-(∑ i, (d i : ℝ) * q x i))) μ := by
  apply Integrable.of_bound (by fun_prop) 1
  apply ae_of_all
  intro x
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_one_iff.mpr
  exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hq x i))

theorem integrable_eval_expCoordinates [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {q : α → Fin m → ℝ} (hqm : Measurable q) (hq : ∀ x i, 0 ≤ q x i)
    (p : MvPolynomial (Fin m) ℝ) :
    Integrable (fun x => MvPolynomial.eval (expCoordinates q x) p) μ := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    apply ((integrable_exp_linear_nat μ hqm hq (fun i => d i)).const_mul c).congr
    exact ae_of_all μ fun x => (eval_monomial_expCoordinates q d c x).symm
  | add p r hp hr =>
    apply (hp.add hr).congr
    exact ae_of_all μ fun x => (map_add (MvPolynomial.eval (expCoordinates q x)) p r).symm

theorem measurable_polynomial_eval (p : MvPolynomial (Fin m) ℝ) :
    Measurable (fun z : Fin m → ℝ => MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    simp only [MvPolynomial.eval_monomial]
    unfold Finsupp.prod
    fun_prop
  | add p r hp hr =>
    have heq : (fun z => MvPolynomial.eval z (p + r)) =
        (fun z => MvPolynomial.eval z p) + (fun z => MvPolynomial.eval z r) := by
      funext z
      exact map_add (MvPolynomial.eval z) p r
    rw [heq]
    exact hp.add hr

/-- Integer nonnegative combinations of the tests determine every polynomial
moment after compactification. -/
theorem integral_eval_expCoordinates_eq [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q : α → Fin m → ℝ} (hqm : Measurable q) (hq : ∀ x i, 0 ≤ q x i)
    (hL : ∀ d : Fin m → ℕ,
      (∫ x, Real.exp (-(∑ i, (d i : ℝ) * q x i)) ∂μ) =
        ∫ x, Real.exp (-(∑ i, (d i : ℝ) * q x i)) ∂ν)
    (p : MvPolynomial (Fin m) ℝ) :
    (∫ x, MvPolynomial.eval (expCoordinates q x) p ∂μ) =
      ∫ x, MvPolynomial.eval (expCoordinates q x) p ∂ν := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    simp_rw [eval_monomial_expCoordinates]
    rw [integral_const_mul, integral_const_mul, hL]
  | add p r hp hr =>
    simp only [MvPolynomial.eval_add]
    rw [integral_add (integrable_eval_expCoordinates μ hqm hq p)
      (integrable_eval_expCoordinates μ hqm hq r),
      integral_add (integrable_eval_expCoordinates ν hqm hq p)
      (integrable_eval_expCoordinates ν hqm hq r), hp, hr]

/-- Compactification automatically supplies exponential-norm integrability;
no moment or exponential-tail assumption on the original matrices is needed. -/
theorem integrable_exp_norm_map_expCoordinates [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {q : α → Fin m → ℝ}
    (hqm : Measurable q) (hq : ∀ x i, 0 ≤ q x i) :
    Integrable (fun z : Fin m → ℝ => Real.exp ‖z‖) (μ.map (expCoordinates q)) := by
  rw [integrable_map_measure (by fun_prop) (measurable_expCoordinates hqm).aemeasurable]
  apply Integrable.of_bound
    (Real.measurable_exp.comp (measurable_expCoordinates hqm).norm).aestronglyMeasurable (Real.exp 1)
  apply ae_of_all
  intro x
  change ‖Real.exp ‖expCoordinates q x‖‖ ≤ Real.exp 1
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr (norm_expCoordinates_le_one hq x)

/-- A finite separating family of nonnegative tests determines finite laws
from only their nonnegative integer Laplace combinations. -/
theorem measure_eq_of_integer_laplace_eq [MeasurableSpace α] [StandardBorelSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q : α → Fin m → ℝ} (hqm : Measurable q) (hq : ∀ x i, 0 ≤ q x i)
    (hqi : Function.Injective q)
    (hL : ∀ d : Fin m → ℕ,
      (∫ x, Real.exp (-(∑ i, (d i : ℝ) * q x i)) ∂μ) =
        ∫ x, Real.exp (-(∑ i, (d i : ℝ) * q x i)) ∂ν) : μ = ν := by
  have hFm := measurable_expCoordinates hqm
  have hF := hFm.measurableEmbedding (expCoordinates_injective hqi)
  apply hF.map_injective
  apply LaguerreGeneral.Internal.realPi_measure_eq_of_polynomial_moments_exp_norm m
    (μ.map (expCoordinates q)) (ν.map (expCoordinates q)) 1 1 zero_lt_one zero_lt_one
  · simpa only [one_mul] using integrable_exp_norm_map_expCoordinates μ hqm hq
  · simpa only [one_mul] using integrable_exp_norm_map_expCoordinates ν hqm hq
  · intro p
    rw [integral_map hFm.aemeasurable (measurable_polynomial_eval p).aestronglyMeasurable,
      integral_map hFm.aemeasurable (measurable_polynomial_eval p).aestronglyMeasurable]
    exact integral_eval_expCoordinates_eq μ ν hqm hq hL p

open Matrix
open scoped ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ}

instance matrixProperSpace (n : ℕ) : ProperSpace (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (ProperSpace (Fin n → Fin n → ℂ))

instance matrixPolishSpace (n : ℕ) : PolishSpace (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (PolishSpace (Fin n → Fin n → ℂ))

instance matrixMeasurableSpace (n : ℕ) : MeasurableSpace (Matrix (Fin n) (Fin n) ℂ) :=
  borel _

instance matrixBorelSpace (n : ℕ) : BorelSpace (Matrix (Fin n) (Fin n) ℂ) := ⟨rfl⟩

abbrev PSDCone (n : ℕ) := {X : Matrix (Fin n) (Fin n) ℂ // X.PosSemidef}

def ProbeIndex (n : ℕ) := Fin n ⊕ (Fin n × Fin n × Bool)
  deriving Fintype, DecidableEq

def probeVector : ProbeIndex n → Fin n → ℂ
  | Sum.inl i => Pi.single i 1
  | Sum.inr (i, j, b) => Pi.single i 1 + Pi.single j (if b then Complex.I else 1)

/-- A nonnegative real linear functional on the cone. -/
def probe (X : PSDCone n) (i : ProbeIndex n) : ℝ :=
  (star (probeVector i) ⬝ᵥ (X.val *ᵥ probeVector i)).re

theorem probe_nonneg (X : PSDCone n) (i : ProbeIndex n) : 0 ≤ probe X i :=
  (Complex.nonneg_iff.mp (X.property.dotProduct_mulVec_nonneg (probeVector i))).1

theorem quadratic_single (X : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) (a : ℂ) :
    star (Pi.single i a) ⬝ᵥ (X *ᵥ Pi.single i a) = star a * X i i * a := by
  simp only [Pi.star_single, single_dotProduct, Matrix.mulVec, dotProduct_single]
  ring

theorem quadratic_pair (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) (a b : ℂ) :
    star (Pi.single i a + Pi.single j b) ⬝ᵥ (X *ᵥ (Pi.single i a + Pi.single j b)) =
      star a * X i i * a + star a * X i j * b +
        star b * X j i * a + star b * X j j * b := by
  simp only [star_add, Pi.star_single, Matrix.mulVec_add, add_dotProduct,
    dotProduct_add, single_dotProduct, Matrix.mulVec, dotProduct_single]
  ring

@[simp] theorem probe_diag (X : PSDCone n) (i : Fin n) :
    probe X (Sum.inl i) = (X.val i i).re := by
  simp only [probe, probeVector, quadratic_single, star_one, one_mul, mul_one]

theorem probe_real_pair (X : PSDCone n) (i j : Fin n) :
    probe X (Sum.inr (i, j, false)) =
      (X.val i i).re + (X.val j j).re + 2 * (X.val i j).re := by
  have hRe : (X.val j i).re = (X.val i j).re := by
    simpa using congrArg Complex.re (X.property.isHermitian.apply i j)
  simp only [probe, probeVector, Bool.false_eq_true, ↓reduceIte, quadratic_pair,
    star_one, one_mul, mul_one, Complex.add_re, hRe]
  ring

theorem probe_imag_pair (X : PSDCone n) (i j : Fin n) :
    probe X (Sum.inr (i, j, true)) =
      (X.val i i).re + (X.val j j).re - 2 * (X.val i j).im := by
  have hIm : -(X.val j i).im = (X.val i j).im := by
    simpa using congrArg Complex.im (X.property.isHermitian.apply i j)
  simp only [probe, probeVector, ↓reduceIte, quadratic_pair, star_one, one_mul, mul_one,
    Complex.star_def, Complex.conj_I, Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
  linarith

/-- Finitely many positive rank-one tests separate the whole PSD cone. -/
theorem probe_injective : Function.Injective (fun X : PSDCone n => probe X) := by
  intro X Y h
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  apply Complex.ext
  · have hi := congrFun h (Sum.inl i)
    have hj := congrFun h (Sum.inl j)
    have hij := congrFun h (Sum.inr (i, j, false))
    simp only [probe_diag] at hi hj
    simp only [probe_real_pair] at hij
    linarith
  · have hi := congrFun h (Sum.inl i)
    have hj := congrFun h (Sum.inl j)
    have hij := congrFun h (Sum.inr (i, j, true))
    simp only [probe_diag] at hi hj
    simp only [probe_imag_pair] at hij
    linarith

theorem continuous_probe (i : ProbeIndex n) : Continuous (fun X : PSDCone n => probe X i) := by
  unfold probe
  fun_prop

def finiteProbes (X : PSDCone n) : Fin (Fintype.card (ProbeIndex n)) → ℝ :=
  fun i => probe X ((Fintype.equivFin (ProbeIndex n)).symm i)

theorem finiteProbes_nonneg (X : PSDCone n) (i : Fin (Fintype.card (ProbeIndex n))) :
    0 ≤ finiteProbes X i := probe_nonneg X _

theorem continuous_finiteProbes : Continuous (finiteProbes : PSDCone n → _) :=
  continuous_pi fun _ => continuous_probe _

theorem finiteProbes_injective : Function.Injective (finiteProbes : PSDCone n → _) := by
  intro X Y h
  apply probe_injective
  funext i
  have h' := congrFun h ((Fintype.equivFin (ProbeIndex n)) i)
  simpa only [finiteProbes, Equiv.symm_apply_apply] using h'

/-- Closedness supplies a standard Borel cone, including singular matrices. -/
theorem isClosed_psdCone (n : ℕ) :
    IsClosed {X : Matrix (Fin n) (Fin n) ℂ | X.PosSemidef} := by
  simp only [Matrix.PosSemidef, Set.ofPred_and, Set.ofPred_forall]
  apply IsClosed.inter
  · exact isClosed_eq (by fun_prop) continuous_id
  · apply isClosed_iInter
    intro v
    apply isClosed_le continuous_const
    simp only [Finsupp.sum]
    fun_prop

instance standardBorelPSDCone (n : ℕ) : StandardBorelSpace (PSDCone n) :=
  (isClosed_psdCone n).measurableSet.standardBorel

theorem measurableEmbedding_compactifiedProbes :
    MeasurableEmbedding (expCoordinates (finiteProbes : PSDCone n → _)) :=
  (measurable_expCoordinates continuous_finiteProbes.measurable).measurableEmbedding
    (expCoordinates_injective finiteProbes_injective)

/-- A finite nonnegative integer combination of rank-one probe matrices. -/
def probeCombination (d : Fin (Fintype.card (ProbeIndex n)) → ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑ i, (d i : ℝ) • Matrix.vecMulVec
    (probeVector ((Fintype.equivFin (ProbeIndex n)).symm i))
    (star (probeVector ((Fintype.equivFin (ProbeIndex n)).symm i)))

theorem probeCombination_posSemidef (d : Fin (Fintype.card (ProbeIndex n)) → ℕ) :
    (probeCombination d).PosSemidef := by
  unfold probeCombination
  apply Finset.sum_induction _ _ (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
  intro i _
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul (Nat.cast_nonneg _)

theorem trace_mul_rankOne (X : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    (X * Matrix.vecMulVec v (star v)).trace = star v ⬝ᵥ (X *ᵥ v) := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

/-- Every compactified monomial is an actual matrix Laplace test. -/
theorem trace_probeCombination (X : PSDCone n)
    (d : Fin (Fintype.card (ProbeIndex n)) → ℕ) :
    (X.val * probeCombination d).trace.re = ∑ i, (d i : ℝ) * finiteProbes X i := by
  simp only [probeCombination, Finset.mul_sum, mul_smul_comm, Matrix.trace_sum,
    Matrix.trace_smul, Complex.re_sum, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, trace_mul_rankOne,
    finiteProbes, probe]

/-- The matrix Laplace transform on positive semidefinite tests determines
finite measures on the entire closed complex PSD cone. -/
theorem measure_eq_of_psd_laplace_eq
    (μ ν : Measure (PSDCone n)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hL : ∀ S : Matrix (Fin n) (Fin n) ℂ, S.PosSemidef →
      (∫ X, Real.exp (-(X.val * S).trace.re) ∂μ) =
        ∫ X, Real.exp (-(X.val * S).trace.re) ∂ν) : μ = ν := by
  apply measure_eq_of_integer_laplace_eq μ ν continuous_finiteProbes.measurable
    finiteProbes_nonneg finiteProbes_injective
  intro d
  have h := hL (probeCombination d) (probeCombination_posSemidef d)
  simpa only [trace_probeCombination] using h

def traceReal (X : PSDCone n) : ℝ := X.val.trace.re

theorem traceReal_nonneg (X : PSDCone n) : 0 ≤ traceReal X :=
  (Complex.nonneg_iff.mp X.property.trace_nonneg).1

theorem continuous_traceReal : Continuous (traceReal : PSDCone n → ℝ) := by
  unfold traceReal
  fun_prop

theorem diag_re_le_traceReal (X : PSDCone n) (i : Fin n) :
    (X.val i i).re ≤ traceReal X := by
  unfold traceReal Matrix.trace
  rw [Complex.re_sum]
  exact Finset.single_le_sum (fun j _ =>
    (Complex.nonneg_iff.mp (X.property.diag_nonneg (i := j))).1) (Finset.mem_univ i)

theorem abs_re_entry_le_traceReal (X : PSDCone n) (i j : Fin n) :
    |(X.val i j).re| ≤ traceReal X := by
  have hi := diag_re_le_traceReal X i
  have hj := diag_re_le_traceReal X j
  have hRe : (X.val j i).re = (X.val i j).re := by
    simpa using congrArg Complex.re (X.property.isHermitian.apply i j)
  have hP := probe_nonneg X (Sum.inr (i, j, false))
  rw [probe_real_pair] at hP
  have hN := (Complex.nonneg_iff.mp
    (X.property.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j (-1)))).1
  rw [quadratic_pair] at hN
  simp only [star_one, star_neg, one_mul, mul_one, mul_neg, neg_mul, neg_neg,
    Complex.add_re, Complex.neg_re, hRe] at hN
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem abs_im_entry_le_traceReal (X : PSDCone n) (i j : Fin n) :
    |(X.val i j).im| ≤ traceReal X := by
  have hi := diag_re_le_traceReal X i
  have hj := diag_re_le_traceReal X j
  have hIm : -(X.val j i).im = (X.val i j).im := by
    simpa using congrArg Complex.im (X.property.isHermitian.apply i j)
  have hP := probe_nonneg X (Sum.inr (i, j, true))
  rw [probe_imag_pair] at hP
  have hN := (Complex.nonneg_iff.mp
    (X.property.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j (-Complex.I)))).1
  rw [quadratic_pair] at hN
  simp only [star_one, star_neg, one_mul, mul_one, mul_neg, neg_neg,
    Complex.star_def, Complex.conj_I, Complex.add_re, Complex.neg_re,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at hN
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem norm_entry_le_traceReal (X : PSDCone n) (i j : Fin n) :
    ‖X.val i j‖ ≤ 2 * traceReal X := by
  calc
    _ ≤ |(X.val i j).re| + |(X.val i j).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ traceReal X + traceReal X := add_le_add (abs_re_entry_le_traceReal X i j)
      (abs_im_entry_le_traceReal X i j)
    _ = 2 * traceReal X := by ring

theorem norm_le_traceReal (X : PSDCone n) : ‖X.val‖ ≤ 2 * traceReal X :=
  (Matrix.norm_le_iff (mul_nonneg (by norm_num) (traceReal_nonneg X))).mpr
    (norm_entry_le_traceReal X)

/-- Trace sublevels in the whole PSD cone are compact, independently of a spectral model. -/
theorem isCompact_trace_sublevel (R : ℝ) :
    IsCompact {X : PSDCone n | traceReal X ≤ R} := by
  have hclosed : IsClosed {X : Matrix (Fin n) (Fin n) ℂ |
      X.PosSemidef ∧ X.trace.re ≤ R} :=
    (isClosed_psdCone n).inter (isClosed_le
      (show Continuous (fun X : Matrix (Fin n) (Fin n) ℂ => X.trace.re) by fun_prop)
      continuous_const)
  have hcomp : IsCompact {X : Matrix (Fin n) (Fin n) ℂ |
      X.PosSemidef ∧ X.trace.re ≤ R} := by
    apply (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) ℂ) (2 * max R 0)).of_isClosed_subset
      hclosed
    intro X hX
    rw [Metric.mem_closedBall, dist_zero_right]
    have h := norm_le_traceReal (⟨X, hX.1⟩ : PSDCone n)
    exact h.trans (mul_le_mul_of_nonneg_left (hX.2.trans (le_max_left R 0)) (by norm_num))
  have h := (isClosed_psdCone n).isClosedEmbedding_subtypeVal.isCompact_preimage hcomp
  convert h using 1
  · rfl
  · ext X
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, X.property, true_and, traceReal]

theorem integrable_exp_neg_trace (μ : Measure (PSDCone n)) [IsFiniteMeasure μ]
    {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun X => Real.exp (-s * traceReal X)) μ := by
  apply Integrable.of_bound (by unfold traceReal; fun_prop) 1
  apply ae_of_all
  intro X
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs)
    (traceReal_nonneg X))

/-- A trace Laplace transform controls the probability outside trace sublevels.
The estimate needs no moment calculation. -/
theorem trace_upper_tail_from_laplace (μ : Measure (PSDCone n)) [IsProbabilityMeasure μ]
    {s : ℝ} (hs : 0 < s) (R : ℝ) :
    (1 - Real.exp (-s * R)) * μ.real {X | R ≤ traceReal X} ≤
      1 - ∫ X, Real.exp (-s * traceReal X) ∂μ := by
  have hi := integrable_exp_neg_trace μ hs.le
  have hnonneg : 0 ≤ᵐ[μ] fun X => 1 - Real.exp (-s * traceReal X) := by
    apply ae_of_all
    intro X
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (traceReal_nonneg X)))
  have h := mul_meas_ge_le_integral_of_nonneg hnonneg ((integrable_const 1).sub hi)
    (1 - Real.exp (-s * R))
  have hset : {X : PSDCone n | 1 - Real.exp (-s * R) ≤ 1 - Real.exp (-s * traceReal X)} =
      {X | R ≤ traceReal X} := by
    ext X
    constructor
    · intro hX
      change 1 - Real.exp (-s * R) ≤ 1 - Real.exp (-s * traceReal X) at hX
      change R ≤ traceReal X
      have hE : Real.exp (-s * traceReal X) ≤ Real.exp (-s * R) := by linarith
      have hL := Real.exp_le_exp.mp hE
      nlinarith
    · intro hX
      change R ≤ traceReal X at hX
      change 1 - Real.exp (-s * R) ≤ 1 - Real.exp (-s * traceReal X)
      apply sub_le_sub_left
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left hX (neg_nonpos.mpr hs.le)
  rw [hset, integral_sub (integrable_const 1) hi] at h
  simpa using h

/-- The same trace test controls entrance from distant initial matrices. -/
theorem trace_lower_tail_from_laplace (μ : Measure (PSDCone n)) [IsFiniteMeasure μ]
    {s : ℝ} (hs : 0 < s) (R : ℝ) :
    Real.exp (-s * R) * μ.real {X | traceReal X ≤ R} ≤
      ∫ X, Real.exp (-s * traceReal X) ∂μ := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun X => (Real.exp_pos (-s * traceReal X)).le)
    (integrable_exp_neg_trace μ hs.le) (Real.exp (-s * R))
  have hset : {X : PSDCone n | Real.exp (-s * R) ≤ Real.exp (-s * traceReal X)} =
      {X | traceReal X ≤ R} := by
    ext X
    simp only [Set.mem_ofPred_eq, Real.exp_le_exp]
    constructor <;> intro hX
    · nlinarith
    · exact mul_le_mul_of_nonpos_left hX (neg_nonpos.mpr hs.le)
  rwa [hset] at h

end

end LeanGateway.WishartLaplaceUniqueness
