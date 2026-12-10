module

public import LeanGateway.PoissonBoundary
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import LaguerreEvolution.Internal.OrderedNonnegativeMomentDeterminacy

@[expose] public section
namespace LeanGateway

open scoped BigOperators
open MvPolynomial MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The polynomial Vandermonde used to antisymmetrize a symmetric test polynomial. -/
def vandermondePolynomial (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  (Matrix.vandermonde (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℝ)).det

@[simp] theorem eval_vandermondePolynomial {n : ℕ} (x : Fin n → ℝ) :
    MvPolynomial.eval x (vandermondePolynomial n) = vandermonde x := by
  rw [vandermondePolynomial, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.vandermonde]

/-- Expanding an alternating polynomial into the monomial alternants. -/
theorem sum_coeff_mul_alternant {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    (∑ d ∈ q.support, q.coeff d * (Matrix.of fun i j : Fin n => x i ^ d j).det) =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * MvPolynomial.eval (x ∘ σ) q := by
  classical
  simp_rw [Matrix.det_apply', Finset.mul_sum]
  simp only [Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ hσ
  have heval : MvPolynomial.eval (x ∘ σ) q =
      ∑ d ∈ q.support, q.coeff d * ∏ i, x (σ i) ^ d i := by
    conv_lhs => rw [q.as_sum, map_sum]
    apply Finset.sum_congr rfl
    intro d hd
    simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
  rw [heval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  ring

/-- Antisymmetrizing a symmetric polynomial times Vandermonde gives `n!` identical terms. -/
theorem sum_sign_eval_symmetric_mul_vandermonde {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) (x : Fin n → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
      MvPolynomial.eval (x ∘ σ) (p * vandermondePolynomial n)) =
        (n.factorial : ℝ) * MvPolynomial.eval x p * vandermonde x := by
  classical
  have heval (σ : Equiv.Perm (Fin n)) : MvPolynomial.eval (x ∘ σ) p = MvPolynomial.eval x p := by
    rw [← MvPolynomial.eval_rename, hp σ]
  have hv (σ : Equiv.Perm (Fin n)) : vandermonde (x ∘ σ) =
      (Equiv.Perm.sign σ : ℝ) * vandermonde x := by
    exact Matrix.det_permute σ (Matrix.vandermonde x)
  simp_rw [map_mul, eval_vandermondePolynomial, heval, hv]
  have hterm (σ : Equiv.Perm (Fin n)) :
      (Equiv.Perm.sign σ : ℝ) * (MvPolynomial.eval x p *
        ((Equiv.Perm.sign σ : ℝ) * vandermonde x)) = MvPolynomial.eval x p * vandermonde x := by
    have hs : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ) = 1 := by
      have h := congrArg (fun z : ℤˣ => (z : ℝ)) (Int.units_mul_self (Equiv.Perm.sign σ))
      simpa only [Units.val_mul, Int.cast_mul, Units.val_one, Int.cast_one] using h
    calc
      _ = ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ)) *
          MvPolynomial.eval x p * vandermonde x := by ring
      _ = _ := by rw [hs]; ring
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Every symmetric polynomial is a finite linear combination of generalized Schur determinants. -/
theorem symmetric_eval_eq_sum_homogeneousMatrix_det {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) (x : CChamber n) :
    MvPolynomial.eval x.val p = (n.factorial : ℝ)⁻¹ *
      ∑ d ∈ (p * vandermondePolynomial n).support,
        (p * vandermondePolynomial n).coeff d * (homogeneousMatrix x.val (fun i => d i)).det := by
  let q := p * vandermondePolynomial n
  have hinterior (z : CChamber n) (hz : CollisionFree z) :
      MvPolynomial.eval z.val p = (n.factorial : ℝ)⁻¹ *
        ∑ d ∈ q.support, q.coeff d * (homogeneousMatrix z.val (fun i => d i)).det := by
    have h := sum_coeff_mul_alternant q z.val
    rw [show q = p * vandermondePolynomial n from rfl,
      sum_sign_eval_symmetric_mul_vandermonde p hp z.val] at h
    simp_rw [← homogeneousMatrix_alternant] at h
    have hsum : (∑ d ∈ (p * vandermondePolynomial n).support,
        (p * vandermondePolynomial n).coeff d *
          ((homogeneousMatrix z.val (fun i => d i)).det * vandermonde z.val)) =
        (∑ d ∈ q.support, q.coeff d * (homogeneousMatrix z.val (fun i => d i)).det) *
          vandermonde z.val := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    rw [hsum] at h
    have hh := (mul_right_cancel₀ (vandermonde_ne_zero hz)) h
    have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    calc
      _ = (n.factorial : ℝ)⁻¹ * ((n.factorial : ℝ) * MvPolynomial.eval z.val p) := by
        rw [← mul_assoc, inv_mul_cancel₀ hf, one_mul]
      _ = _ := by rw [hh]
  have hleft : Continuous (fun z : CChamber n => MvPolynomial.eval z.val p) :=
    p.continuous_eval.comp continuous_subtype_val
  have hright : Continuous (fun z : CChamber n => (n.factorial : ℝ)⁻¹ *
      ∑ d ∈ q.support, q.coeff d * (homogeneousMatrix z.val (fun i => d i)).det) := by
    apply continuous_const.mul
    apply continuous_finsetSum
    intro d hd
    apply continuous_const.mul
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    exact (continuous_completeHomogeneousInt _).comp continuous_subtype_val
  exact (isClosed_eq hleft hright).mem_of_tendsto (tendsto_positiveStrictApprox x)
    (Filter.Eventually.of_forall fun k => hinterior (positiveStrictApprox x k)
      (collisionFree_positiveStrictApprox x k))

/-- A generalized complete-homogeneous determinant is either zero or a signed Schur polynomial. -/
theorem homogeneousMatrix_det_eq_signed_schurAt {n : ℕ} (d : Fin n → ℕ) :
    (∀ x : Fin n → ℝ, (homogeneousMatrix x d).det = 0) ∨
      ∃ (y : DChamber n) (c : ℝ), ∀ x : Fin n → ℝ,
        (homogeneousMatrix x d).det = c * schurAt x y := by
  classical
  by_cases hd : Function.Injective d
  · let σ := Tuple.sort d
    let y : DChamber n := ⟨d ∘ σ, (Tuple.monotone_sort d).strictMono_of_injective
      (hd.comp σ.injective)⟩
    right
    refine ⟨y, (Equiv.Perm.sign σ : ℝ), ?_⟩
    intro x
    have hdet : schurAt x y = (Equiv.Perm.sign σ : ℝ) * (homogeneousMatrix x d).det :=
      Matrix.det_permute σ (homogeneousMatrix x d)
    have hs : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ) = 1 := by
      have h := congrArg (fun z : ℤˣ => (z : ℝ)) (Int.units_mul_self (Equiv.Perm.sign σ))
      simpa only [Units.val_mul, Int.cast_mul, Units.val_one, Int.cast_one] using h
    rw [hdet, ← mul_assoc, hs, one_mul]
  · left
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hd
    intro x
    apply Matrix.det_zero_of_row_eq hne
    funext k
    simp [homogeneousMatrix, hij]

/-- Exponential trace tilt that converts Poisson-link columns into symmetric polynomial moments. -/
def poissonTilt {n : ℕ} (μ : Measure (CChamber n)) : Measure (CChamber n) :=
  μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-∑ i, x.val i)))

theorem measurable_poissonTiltDensity (n : ℕ) :
    Measurable (fun x : CChamber n => ENNReal.ofReal (Real.exp (-∑ i, x.val i))) := by fun_prop

instance poissonTilt_isFiniteMeasure {n : ℕ} (μ : Measure (CChamber n)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (poissonTilt μ) := by
  apply isFiniteMeasure_withDensity
  apply ne_top_of_le_ne_top (measure_ne_top μ Set.univ)
  calc
    (∫⁻ x : CChamber n, ENNReal.ofReal (Real.exp (-∑ i, x.val i)) ∂μ) ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_one.mpr
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun i _ => x.property.2 i))
    _ = μ Set.univ := by simp

/-- The exponential tilt retains a full unit of positive exponential trace moment. -/
theorem integrable_exp_trace_poissonTilt {n : ℕ} (μ : Measure (CChamber n)) [IsFiniteMeasure μ] :
    Integrable (fun x => Real.exp (∑ i, x.val i)) (poissonTilt μ) := by
  rw [poissonTilt, integrable_withDensity_iff_integrable_smul'
    (measurable_poissonTiltDensity n) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero] using (integrable_const (1 : ℝ) : Integrable (fun _ => (1 : ℝ)) μ)

theorem integrable_poissonLinkMass_measure {n : ℕ} (μ : Measure (CChamber n))
    [IsFiniteMeasure μ] (y : DChamber n) : Integrable (fun x => poissonLinkMass x y) μ := by
  apply (integrable_const (1 : ℝ)).mono' (continuous_poissonLinkMass y).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_of_nonneg (poissonLinkMass_nonneg x y)]
  exact (hasSum_poissonLinkMass x).summable.le_tsum y (fun z _ => poissonLinkMass_nonneg x z) |>.trans_eq
    (hasSum_poissonLinkMass x).tsum_eq

def schurMassConstant {n : ℕ} (y : DChamber n) : ℝ :=
  vandermonde (dReal y) / ∏ j, ((y.val j).factorial : ℝ)

private theorem schurMassConstant_pos {n : ℕ} (y : DChamber n) : 0 < schurMassConstant y := by
  apply div_pos (vandermonde_pos_of_strictMono (dReal_strictMono y))
  exact Finset.prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos (y.val j)

private theorem poissonLinkMass_eq_schurMassConstant {n : ℕ} (x : CChamber n) (y : DChamber n) :
    poissonLinkMass x y = schurMassConstant y * (Real.exp (-∑ i, x.val i) * schurAt x.val y) := by
  unfold poissonLinkMass schurMassConstant
  rw [← Real.exp_sum]
  simp only [Finset.sum_neg_distrib]
  ring

private theorem weighted_schurAt_eq {n : ℕ} (x : CChamber n) (y : DChamber n) :
    Real.exp (-∑ i, x.val i) * schurAt x.val y = poissonLinkMass x y / schurMassConstant y := by
  rw [poissonLinkMass_eq_schurMassConstant]
  exact (mul_div_cancel_left₀ _ (schurMassConstant_pos y).ne').symm

/-- Schur moments under the trace tilt are exactly the observed Poisson-link columns. -/
theorem integral_schurAt_poissonTilt {n : ℕ} (μ : Measure (CChamber n)) [IsFiniteMeasure μ]
    (y : DChamber n) :
    Integrable (fun x => schurAt x.val y) (poissonTilt μ) ∧
      (∫ x, schurAt x.val y ∂(poissonTilt μ)) =
        (∫ x, poissonLinkMass x y ∂μ) / schurMassConstant y := by
  have hint : Integrable (fun x : CChamber n => Real.exp (-∑ i, x.val i) * schurAt x.val y) μ := by
    simpa only [weighted_schurAt_eq] using (integrable_poissonLinkMass_measure μ y).div_const (schurMassConstant y)
  constructor
  · rw [poissonTilt, integrable_withDensity_iff_integrable_smul'
      (measurable_poissonTiltDensity n) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul] using hint
  · rw [poissonTilt, integral_withDensity_eq_integral_toReal_smul
      (measurable_poissonTiltDensity n) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, weighted_schurAt_eq]
    exact integral_div _ _

private theorem integrable_homogeneousMatrix_det_poissonTilt {n : ℕ}
    (μ : Measure (CChamber n)) [IsFiniteMeasure μ] (d : Fin n → ℕ) :
    Integrable (fun x : CChamber n => (homogeneousMatrix x.val d).det) (poissonTilt μ) := by
  rcases homogeneousMatrix_det_eq_signed_schurAt d with hzero | ⟨y, c, heq⟩
  · simpa only [hzero] using (integrable_const (0 : ℝ) : Integrable (fun _ : CChamber n => (0 : ℝ)) (poissonTilt μ))
  · simpa only [heq] using (integral_schurAt_poissonTilt μ y).1.const_mul c

/-- Equality of the Poisson-link observations yields all tilted symmetric polynomial moments. -/
theorem symmetric_moments_poissonTilt_eq {n : ℕ} (μ ν : Measure (CChamber n))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hlink : ∀ y : DChamber n,
      (∫ x, poissonLinkMass x y ∂μ) = ∫ x, poissonLinkMass x y ∂ν)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    (∫ x, MvPolynomial.eval x.val p ∂(poissonTilt μ)) =
      (∫ x, MvPolynomial.eval x.val p ∂(poissonTilt ν)) := by
  have hschur (y : DChamber n) :
      (∫ x, schurAt x.val y ∂(poissonTilt μ)) = ∫ x, schurAt x.val y ∂(poissonTilt ν) := by
    rw [(integral_schurAt_poissonTilt μ y).2, (integral_schurAt_poissonTilt ν y).2, hlink y]
  have hgen (d : Fin n → ℕ) :
      (∫ x : CChamber n, (homogeneousMatrix x.val d).det ∂(poissonTilt μ)) =
        ∫ x : CChamber n, (homogeneousMatrix x.val d).det ∂(poissonTilt ν) := by
    rcases homogeneousMatrix_det_eq_signed_schurAt d with hzero | ⟨y, c, heq⟩
    · simp only [hzero, integral_zero]
    · simp_rw [heq, integral_const_mul, hschur y]
  let q := p * vandermondePolynomial n
  have hexpand (ξ : Measure (CChamber n)) [IsFiniteMeasure ξ] :
      (∫ x, MvPolynomial.eval x.val p ∂(poissonTilt ξ)) = (n.factorial : ℝ)⁻¹ *
        ∑ d ∈ q.support, q.coeff d *
          ∫ x : CChamber n, (homogeneousMatrix x.val (fun i => d i)).det ∂(poissonTilt ξ) := by
    calc
      _ = ∫ x : CChamber n, (n.factorial : ℝ)⁻¹ *
          ∑ d ∈ q.support, q.coeff d * (homogeneousMatrix x.val (fun i => d i)).det ∂(poissonTilt ξ) := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => symmetric_eval_eq_sum_homogeneousMatrix_det p hp x
      _ = _ := by
        rw [integral_const_mul, integral_finsetSum q.support]
        · simp_rw [integral_const_mul]
        · intro d hd
          exact (integrable_homogeneousMatrix_det_poissonTilt ξ (fun i => d i)).const_mul (q.coeff d)
  rw [hexpand μ, hexpand ν]
  simp_rw [hgen]

/-- A strictly positive exponential tilt loses no information about a finite measure. -/
theorem poissonTilt_injective {n : ℕ} : Function.Injective (@poissonTilt n) := by
  intro μ ν h
  let w := fun x : CChamber n => ENNReal.ofReal (Real.exp (-∑ i, x.val i))
  have hw : Measurable w := measurable_poissonTiltDensity n
  have hundone (ξ : Measure (CChamber n)) : (poissonTilt ξ).withDensity (fun x => (w x)⁻¹) = ξ := by
    apply withDensity_inv_same hw
    · exact ae_of_all _ fun x => ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
    · exact ae_of_all _ fun x => ENNReal.ofReal_ne_top
  have hh := congrArg (fun ξ : Measure (CChamber n) => ξ.withDensity (fun x => (w x)⁻¹)) h
  rwa [hundone μ, hundone ν] at hh

private theorem poissonLink_singleton_aux {n : ℕ} (x : CChamber n) (y : DChamber n) :
    poissonLink n x {y} = ENNReal.ofReal (poissonLinkMass x y) := by
  rw [poissonLink_apply, withDensity_apply _ (measurableSet_singleton y), lintegral_singleton]
  simp

/-- Equality after the forward link gives equality of every observed mass integral. -/
theorem poissonLinkMass_integrals_eq_of_measure_comp_eq {n : ℕ}
    (μ ν : Measure (CChamber n)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : poissonLink n ∘ₘ μ = poissonLink n ∘ₘ ν) (y : DChamber n) :
    (∫ x, poissonLinkMass x y ∂μ) = ∫ x, poissonLinkMass x y ∂ν := by
  have hh := congrArg (fun ξ : Measure (DChamber n) => ξ {y}) h
  change μ.bind (fun x => poissonLink n x) {y} = ν.bind (fun x => poissonLink n x) {y} at hh
  rw [Measure.bind_apply (measurableSet_singleton y) (poissonLink n).aemeasurable,
    Measure.bind_apply (measurableSet_singleton y) (poissonLink n).aemeasurable] at hh
  simp_rw [poissonLink_singleton_aux] at hh
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_poissonLinkMass_measure μ y)
      (ae_of_all _ fun x => poissonLinkMass_nonneg x y),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_poissonLinkMass_measure ν y)
      (ae_of_all _ fun x => poissonLinkMass_nonneg x y)] at hh
  have ht := congrArg ENNReal.toReal hh
  simpa only [ENNReal.toReal_ofReal (integral_nonneg fun x => poissonLinkMass_nonneg x y)] using ht

/-- The full collection of Poisson-link columns determines every finite starting measure. -/
theorem measure_eq_of_poissonLinkMass_integrals_eq {n : ℕ}
    (μ ν : Measure (CChamber n)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hlink : ∀ y : DChamber n,
      (∫ x, poissonLinkMass x y ∂μ) = ∫ x, poissonLinkMass x y ∂ν) : μ = ν := by
  apply poissonTilt_injective
  let : IsFiniteMeasure (poissonTilt μ) := poissonTilt_isFiniteMeasure μ
  let : IsFiniteMeasure (poissonTilt ν) := poissonTilt_isFiniteMeasure ν
  apply (MeasurableEmbedding.subtype_coe (isClosed_closedChamber n).measurableSet).map_injective
  apply LaguerreGeneral.Internal.map_eq_of_ae_orderedNonnegative_symmetric_moments_exp
    (poissonTilt μ) (poissonTilt ν) n Subtype.val Subtype.val
    measurable_subtype_coe.aemeasurable measurable_subtype_coe.aemeasurable
    (ae_of_all _ fun x => x.property) (ae_of_all _ fun x => x.property)
    1 1 (by norm_num) (by norm_num)
  · simpa only [one_mul] using integrable_exp_trace_poissonTilt μ
  · simpa only [one_mul] using integrable_exp_trace_poissonTilt ν
  · intro p hp
    exact symmetric_moments_poissonTilt_eq μ ν hlink p hp

/-- The forward Poisson link is injective on finite measures, including measures on collision faces. -/
theorem poissonLink_measure_comp_injective {n : ℕ} (μ ν : Measure (CChamber n))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : poissonLink n ∘ₘ μ = poissonLink n ∘ₘ ν) : μ = ν :=
  measure_eq_of_poissonLinkMass_integrals_eq μ ν (poissonLinkMass_integrals_eq_of_measure_comp_eq μ ν h)

end
end LeanGateway
