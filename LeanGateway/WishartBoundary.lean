module

public import LeanGateway.WishartAffine
public import LeanGateway.WishartLaplaceUniqueness
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Topology.Sequences

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ComplexOrder ENNReal NNReal Topology

namespace LeanGateway.WishartBoundary

open WishartLaplaceUniqueness WishartAffine

noncomputable section

variable {n : ℕ}

instance psdMetrizableSpace (n : ℕ) : MetrizableSpace (PSDCone n) :=
  (isClosed_psdCone n).isClosedEmbedding_subtypeVal.isEmbedding.metrizableSpace

/-- The real trace pairing of two positive semidefinite matrices is nonnegative. -/
theorem trace_mul_re_nonneg {X S : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.PosSemidef) (hS : S.PosSemidef) : 0 ≤ (X * S).trace.re := by
  let U : Matrix (Fin n) (Fin n) ℂ := hS.isHermitian.eigenvectorUnitary
  let d (i : Fin n) : ℂ := (hS.isHermitian.eigenvalues i : ℂ)
  let A := Uᴴ * X * U
  have hA : A.PosSemidef := hX.conjTranspose_mul_mul_same U
  have hdiag : S = U * diagonal d * Uᴴ := by
    conv_lhs => rw [hS.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have htrace : (X * S).trace = (A * diagonal d).trace := by
    rw [hdiag, ← Matrix.mul_assoc, Matrix.trace_mul_comm (X * (U * diagonal d)) Uᴴ]
    simp only [A, Matrix.mul_assoc]
  rw [htrace, Matrix.trace, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_diagonal, Complex.mul_re]
  simp only [d, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg (Complex.nonneg_iff.mp (hA.diag_nonneg (i := i))).1 (hS.eigenvalues_nonneg i)

/-- Bounded continuous Laplace test attached to a positive semidefinite matrix. -/
def laplaceTest (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.PosSemidef) :
    BoundedContinuousFunction (PSDCone n) ℝ := by
  let f : C(PSDCone n, ℝ) := ⟨fun Y => Real.exp (-(Y.val * S).trace.re), by fun_prop⟩
  refine BoundedContinuousFunction.mkOfBound f 2 (fun x y => ?_)
  have hb (X : PSDCone n) : ‖f X‖ ≤ 1 := by
    change ‖Real.exp (-(X.val * S).trace.re)‖ ≤ 1
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (trace_mul_re_nonneg X.property hS))
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [hb x, hb y])

/-- A probability measure with the indicated matrix Laplace transform. -/
def HasMatrixLaplace (L : Matrix (Fin n) (Fin n) ℂ → ℝ)
    (μ : ProbabilityMeasure (PSDCone n)) : Prop :=
  ∀ (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.PosSemidef),
    (∫ Y, laplaceTest S hS Y ∂(μ : Measure (PSDCone n))) = L S

/-- The candidate transform for a matrix covariance increment. -/
def covarianceLaplace (a : ℝ) (Q X S : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (covarianceDenominator Q S).det.re ^ (-a) *
    Real.exp (-(X * covarianceRiccati Q S).trace.re)

/-- A probability measure with the scalar-covariance Wishart Laplace transform. -/
abbrev HasAffineLaplace (a u t : ℝ) (X : PSDCone n) (μ : ProbabilityMeasure (PSDCone n)) : Prop :=
  HasMatrixLaplace (laplace a u t X.val) μ

theorem matrixLaplace_unique {L : Matrix (Fin n) (Fin n) ℂ → ℝ}
    {μ ν : ProbabilityMeasure (PSDCone n)}
    (hμ : HasMatrixLaplace L μ) (hν : HasMatrixLaplace L ν) : μ = ν := by
  apply Subtype.ext
  exact measure_eq_of_psd_laplace_eq (μ : Measure (PSDCone n)) (ν : Measure (PSDCone n))
    fun S hS => (hμ S hS).trans (hν S hS).symm

theorem affineLaplace_unique {a u t : ℝ} {X : PSDCone n}
    {μ ν : ProbabilityMeasure (PSDCone n)}
    (hμ : HasAffineLaplace a u t X μ) (hν : HasAffineLaplace a u t X ν) : μ = ν :=
  matrixLaplace_unique hμ hν

theorem continuous_laplace_in_start (a u t : ℝ) (S : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (fun X : PSDCone n => laplace a u t X.val S) := by
  unfold laplace
  fun_prop

private def traceLaplaceLower (a u t M s : ℝ) : ℝ :=
  ((1 + t * s) ^ n) ^ (-a) * Real.exp (-(u * (s / (1 + t * s)) * M))

private theorem continuousAt_traceLaplaceLower (a u t M : ℝ) :
    ContinuousAt (traceLaplaceLower (n := n) a u t M) 0 := by
  unfold traceLaplaceLower
  have hc : ContinuousAt (fun s : ℝ => 1 + t * s) 0 := by fun_prop
  have hc' := hc.pow n
  have hz : (fun s : ℝ => (1 + t * s) ^ n) 0 ≠ 0 := by simp
  apply (hc'.rpow_const (Or.inl hz)).mul
  apply Real.continuous_exp.continuousAt.comp (show ContinuousAt (fun s : ℝ =>
    -(u * (s / (1 + t * s)) * M)) 0 from ?_)
  exact ((continuousAt_const.mul (continuousAt_id.div hc (by simp))).mul continuousAt_const).neg

private theorem traceLaplaceLower_le {a u t M s : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) (hs : 0 ≤ s)
    {X : PSDCone n} (hX : traceReal X ≤ M) (μ : ProbabilityMeasure (PSDCone n))
    (hμ : HasAffineLaplace a u t X μ) :
    traceLaplaceLower (n := n) a u t M s ≤
      ∫ Y, Real.exp (-s * traceReal Y) ∂(μ : Measure (PSDCone n)) := by
  let S : Matrix (Fin n) (Fin n) ℂ := s • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul hs
  have hden : 0 < 1 + t * s := by positivity
  have he (Y : PSDCone n) : laplaceTest S hS Y = Real.exp (-s * traceReal Y) := by
    change Real.exp (-(Y.val * S).trace.re) = _
    simp only [S, mul_smul_comm, mul_one, Matrix.trace_smul, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, traceReal, neg_mul]
  have h := hμ S hS
  simp only [he] at h
  rw [h, laplace_scalar a u t s hden.ne']
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (mul_le_mul_of_nonneg_left hX (mul_nonneg hu (div_nonneg hs hden.le)))

/-- A uniform lower bound on the trace Laplace transforms proves tightness. -/
theorem laws_tight_of_trace_laplace_lower {F : Set (ProbabilityMeasure (PSDCone n))}
    (L : ℝ → ℝ) (hCont : ContinuousAt L 0) (hZero : L 0 = 1)
    (hF : ∀ μ ∈ F, ∀ s : ℝ, 0 ≤ s →
      L s ≤ ∫ Y, Real.exp (-s * traceReal Y) ∂(μ : Measure (PSDCone n))) :
    IsTightMeasureSet {((μ : ProbabilityMeasure (PSDCone n)) : Measure (PSDCone n)) | μ ∈ F} := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
    by_cases htop : ε = ∞
    · exact ⟨1, zero_lt_one, htop ▸ le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, le_of_eq (ENNReal.ofReal_toReal htop)⟩
  let c := 1 - Real.exp (-1)
  have hc : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hseq : Tendsto (fun k : ℕ => L (1 / (k + 1 : ℝ)))
      atTop (𝓝 1) := by
    have h := hCont.tendsto.comp
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [hZero] at h
    exact h
  have hev : ∀ᶠ k : ℕ in atTop, 1 - c * δ < L (1 / (k + 1 : ℝ)) :=
    hseq.eventually_const_lt (sub_lt_self _ (mul_pos hc hδ))
  obtain ⟨k, hk⟩ := hev.exists
  let s := 1 / (k + 1 : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  let R := s⁻¹
  refine ⟨{X : PSDCone n | traceReal X ≤ R}, isCompact_trace_sublevel R, ?_⟩
  rintro _ ⟨μ, hμF, rfl⟩
  have hl := hF μ hμF s hs.le
  have htail := trace_upper_tail_from_laplace (μ : Measure (PSDCone n)) hs R
  have he : 1 - Real.exp (-s * R) = c := by
    dsimp [R, c]
    rw [neg_mul, mul_inv_cancel₀ hs.ne']
  rw [he] at htail
  have hreal : (μ : Measure _).real {Y : PSDCone n | R ≤ traceReal Y} ≤ δ := by
    apply (le_of_mul_le_mul_left · hc)
    linarith
  have hsubset : {Y : PSDCone n | traceReal Y ≤ R}ᶜ ⊆ {Y : PSDCone n | R ≤ traceReal Y} := by
    intro Y hY
    change ¬ traceReal Y ≤ R at hY
    exact (lt_of_not_ge hY).le
  refine (measure_mono hsubset).trans ?_
  have heq : ENNReal.ofReal ((μ : Measure (PSDCone n)).real {Y | R ≤ traceReal Y}) =
      (μ : Measure (PSDCone n)) {Y | R ≤ traceReal Y} :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  exact heq ▸ (ENNReal.ofReal_le_ofReal hreal).trans hδε

/-- A bound on the starting trace makes the affine matrix laws uniformly tight. -/
theorem affine_laws_tight {a u t M : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t)
    {F : Set (ProbabilityMeasure (PSDCone n))}
    (hF : ∀ μ ∈ F, ∃ X : PSDCone n, traceReal X ≤ M ∧ HasAffineLaplace a u t X μ) :
    IsTightMeasureSet {((μ : ProbabilityMeasure (PSDCone n)) : Measure (PSDCone n)) | μ ∈ F} := by
  apply laws_tight_of_trace_laplace_lower (traceLaplaceLower (n := n) a u t M)
    (continuousAt_traceLaplaceLower a u t M) (by simp [traceLaplaceLower])
  intro μ hμ s hs
  obtain ⟨X, hX, hL⟩ := hF μ hμ
  exact traceLaplaceLower_le hu ht hs hX μ hL

/-- A weak cluster point has the pointwise limit of the matrix Laplace transforms. -/
theorem hasMatrixLaplace_of_cluster {ι : Type*} {l : Filter ι}
    {F : ι → ProbabilityMeasure (PSDCone n)} {μ : ProbabilityMeasure (PSDCone n)}
    {L : ι → Matrix (Fin n) (Fin n) ℂ → ℝ} {L₀ : Matrix (Fin n) (Fin n) ℂ → ℝ}
    (hF : ∀ i, HasMatrixLaplace (L i) (F i))
    (hL : ∀ S : Matrix (Fin n) (Fin n) ℂ, S.PosSemidef →
      Tendsto (fun i => L i S) l (𝓝 (L₀ S)))
    (hμ : MapClusterPt μ l F) : HasMatrixLaplace L₀ μ := by
  intro S hS
  let test (ν : ProbabilityMeasure (PSDCone n)) :=
    ∫ Y, laplaceTest S hS Y ∂(ν : Measure (PSDCone n))
  have htest : Continuous test :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction (laplaceTest S hS)
  have hc : MapClusterPt (test μ) l (test ∘ F) := hμ.continuousAt_comp htest.continuousAt
  have ht : Tendsto (test ∘ F) l (𝓝 (L₀ S)) := by
    have he : (fun i => L i S) = test ∘ F := funext fun i => (hF i S hS).symm
    rw [← he]
    exact hL S hS
  exact eq_of_nhds_neBot ((hc.clusterPt).mono ht).neBot

/-- Tightness and continuity of the transforms imply weak continuity of their laws. -/
theorem continuous_of_hasMatrixLaplace {A : Type*} [TopologicalSpace A]
    (F : A → ProbabilityMeasure (PSDCone n)) (L : A → Matrix (Fin n) (Fin n) ℂ → ℝ)
    (hF : ∀ x, HasMatrixLaplace (L x) (F x))
    (hL : ∀ S : Matrix (Fin n) (Fin n) ℂ, S.PosSemidef → Continuous (fun x => L x S))
    (r : A → ℝ) (hCont : Continuous r)
    (hTight : ∀ M : ℝ, IsTightMeasureSet
      {μ : Measure (PSDCone n) | ∃ x : A, r x ≤ M ∧ (F x : Measure (PSDCone n)) = μ}) :
    Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let M := r x + 1
  let C := {ν : ProbabilityMeasure (PSDCone n) | ∃ y, r y ≤ M ∧ F y = ν}
  have hC : IsCompact (closure C) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert hTight M using 1
    ext μ
    constructor
    · rintro ⟨ν, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨F y, ⟨y, hy, rfl⟩, rfl⟩
  apply hC.tendsto_nhds_of_unique_mapClusterPt
  · have hev := hCont.continuousAt.tendsto.eventually_lt_const
        (lt_add_of_pos_right (r x) zero_lt_one)
    filter_upwards [hev] with y hy
    exact subset_closure ⟨y, hy.le, rfl⟩
  · intro ν _ hν
    exact matrixLaplace_unique (hasMatrixLaplace_of_cluster hF
      (fun S hS => (hL S hS).continuousAt.tendsto) hν) (hF x)

theorem hasAffineLaplace_of_cluster {ι : Type*} {l : Filter ι}
    {a u t : ℝ} {X : ι → PSDCone n} {x : PSDCone n}
    {F : ι → ProbabilityMeasure (PSDCone n)} {μ : ProbabilityMeasure (PSDCone n)}
    (hX : Tendsto X l (𝓝 x)) (hF : ∀ i, HasAffineLaplace a u t (X i) (F i))
    (hμ : MapClusterPt μ l F) : HasAffineLaplace a u t x μ :=
  hasMatrixLaplace_of_cluster hF
    (fun S _ => (continuous_laplace_in_start a u t S).continuousAt.tendsto.comp hX) hμ

/-- A bounded-trace family with affine Wishart transforms is weakly continuous
at every starting configuration in its domain when the matrix starts converge. -/
theorem tendsto_of_hasAffineLaplace {ι : Type*} {l : Filter ι} {a u t M : ℝ}
    (hu : 0 ≤ u) (ht : 0 ≤ t) {X : ι → PSDCone n} {x : PSDCone n}
    (hX : Tendsto X l (𝓝 x)) {F : ι → ProbabilityMeasure (PSDCone n)}
    (hF : ∀ i, HasAffineLaplace a u t (X i) (F i))
    (hM : ∀ᶠ i in l, traceReal (X i) ≤ M) {μ : ProbabilityMeasure (PSDCone n)}
    (hμ : HasAffineLaplace a u t x μ) : Tendsto F l (𝓝 μ) := by
  let C : Set (ProbabilityMeasure (PSDCone n)) :=
    {ν | ∃ Y : PSDCone n, traceReal Y ≤ M ∧ HasAffineLaplace a u t Y ν}
  have hC : IsCompact (closure C) := isCompact_closure_of_isTightMeasureSet
    (affine_laws_tight hu ht (fun _ h => h))
  apply hC.tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [hM] with i hi
    exact subset_closure ⟨X i, hi, hF i⟩
  · intro ν hν hCluster
    exact affineLaplace_unique (hasAffineLaplace_of_cluster hX hF hCluster) hμ

theorem continuous_of_hasAffineLaplace {a u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t)
    (F : PSDCone n → ProbabilityMeasure (PSDCone n))
    (hF : ∀ X, HasAffineLaplace a u t X (F X)) : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro X
  have htrace : ∀ᶠ Y in 𝓝 X, traceReal Y ≤ traceReal X + 1 :=
    (continuous_traceReal.continuousAt.tendsto.eventually_lt_const
      (lt_add_of_pos_right _ zero_lt_one)).mono (fun _ h => h.le)
  exact tendsto_of_hasAffineLaplace hu ht tendsto_id hF htrace (hF X)

private def posDefApprox (X : PSDCone n) (k : ℕ) : PSDCone n :=
  ⟨(1 / (k + 1 : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℂ) + X.val,
    ((Matrix.PosDef.one.smul (by positivity : 0 < 1 / (k + 1 : ℝ))).add_posSemidef X.property).posSemidef⟩

private theorem posDef_posDefApprox (X : PSDCone n) (k : ℕ) :
    (posDefApprox X k).val.PosDef :=
  (Matrix.PosDef.one.smul (by positivity : 0 < 1 / (k + 1 : ℝ))).add_posSemidef X.property

private theorem tendsto_posDefApprox (X : PSDCone n) : Tendsto (posDefApprox X) atTop (𝓝 X) := by
  apply tendsto_subtype_rng.mpr
  have hs : Tendsto (fun k : ℕ => 1 / (k + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h := (hs.smul
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : Matrix (Fin n) (Fin n) ℂ)) atTop (𝓝 1))).add
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => X.val) atTop (𝓝 X.val))
  simpa only [Function.comp_apply, posDefApprox, zero_smul, zero_add] using h

/-- Existence on positive definite matrices extends to positive semidefinite
starts whenever transforms are continuous and bounded-trace families are tight. -/
theorem exists_matrixLaplace_on_psd_of_posDef
    (L : PSDCone n → Matrix (Fin n) (Fin n) ℂ → ℝ)
    (hCont : ∀ S : Matrix (Fin n) (Fin n) ℂ, S.PosSemidef → Continuous (fun X => L X S))
    (hTight : ∀ (M : ℝ) (F : Set (ProbabilityMeasure (PSDCone n))),
      (∀ μ ∈ F, ∃ X : PSDCone n, traceReal X ≤ M ∧ HasMatrixLaplace (L X) μ) →
      IsTightMeasureSet {((μ : ProbabilityMeasure (PSDCone n)) : Measure (PSDCone n)) | μ ∈ F})
    (hPD : ∀ X : PSDCone n, X.val.PosDef →
      ∃ μ : ProbabilityMeasure (PSDCone n), HasMatrixLaplace (L X) μ)
    (X : PSDCone n) : ∃ μ : ProbabilityMeasure (PSDCone n), HasMatrixLaplace (L X) μ := by
  choose F hF using fun k => hPD (posDefApprox X k) (posDef_posDefApprox X k)
  have hX := tendsto_posDefApprox X
  have hL (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.PosSemidef) :
      Tendsto (fun k => L (posDefApprox X k) S) atTop (𝓝 (L X S)) :=
    (hCont S hS).continuousAt.tendsto.comp hX
  obtain ⟨M, hM⟩ := ((hX.isCompact_insert_range).image continuous_traceReal).bddAbove
  have hBound (k : ℕ) : traceReal (posDefApprox X k) ≤ M :=
    hM (mem_image_of_mem _ (mem_insert_of_mem _ (mem_range_self k)))
  have hC : IsCompact (closure (range F)) := isCompact_closure_of_isTightMeasureSet
    (hTight M _ (by rintro _ ⟨k, rfl⟩; exact ⟨_, hBound k, hF k⟩))
  have hf : ∃ᶠ k : ℕ in atTop, F k ∈ closure (range F) :=
    Frequently.of_forall fun k => subset_closure (mem_range_self k)
  obtain ⟨μ, _, hμ⟩ := hC.exists_mapClusterPt_of_frequently hf
  exact ⟨μ, hasMatrixLaplace_of_cluster hF hL hμ⟩

theorem exists_affineLaplace_on_psd_of_posDef {a u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hPD : ∀ X : PSDCone n, X.val.PosDef →
      ∃ μ : ProbabilityMeasure (PSDCone n), HasAffineLaplace a u t X μ)
    (X : PSDCone n) : ∃ μ : ProbabilityMeasure (PSDCone n), HasAffineLaplace a u t X μ :=
  exists_matrixLaplace_on_psd_of_posDef (fun X => laplace a u t X.val)
    (fun S _ => continuous_laplace_in_start a u t S)
    (fun _ _ => affine_laws_tight hu ht) hPD X

 


def kernelOfProbabilityMap {A S : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace S] [PseudoMetrizableSpace S] [MeasurableSpace S] [BorelSpace S]
    (F : A → ProbabilityMeasure S) (hF : Continuous F) : Kernel A S where
  toFun x := F x
  measurable' := by
    let : PseudoMetricSpace S := TopologicalSpace.pseudoMetrizableSpacePseudoMetric S
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (S := {C : Set S | IsClosed C})
      (by rw [BorelSpace.measurable_eq (α := S), borel_eq_generateFrom_isClosed])
      isPiSystem_isClosed
    intro C hC
    apply measurable_of_tendsto_metrizable
      (f := fun j x => ∫⁻ y, (thickenedIndicator (Nat.one_div_pos_of_nat (n := j)) C y : ℝ≥0∞)
        ∂((F x : ProbabilityMeasure S) : Measure S))
    · intro j
      exact ((ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction
        (thickenedIndicator (Nat.one_div_pos_of_nat (n := j)) C)).comp hF).measurable
    · exact tendsto_pi_nhds.mpr fun x =>
        tendsto_lintegral_thickenedIndicator_of_isClosed (F x : Measure S) hC
          (fun _ => Nat.one_div_pos_of_nat) tendsto_one_div_add_atTop_nhds_zero_nat

@[simp] theorem kernelOfProbabilityMap_apply {A S : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace S] [PseudoMetrizableSpace S] [MeasurableSpace S] [BorelSpace S]
    (F : A → ProbabilityMeasure S) (hF : Continuous F) (x : A) :
    kernelOfProbabilityMap F hF x = (F x : Measure S) := rfl

instance kernelOfProbabilityMap_markov {A S : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace S] [PseudoMetrizableSpace S] [MeasurableSpace S] [BorelSpace S]
    (F : A → ProbabilityMeasure S) (hF : Continuous F) : IsMarkovKernel (kernelOfProbabilityMap F hF) where
  isProbabilityMeasure x := (F x).property

end

end LeanGateway.WishartBoundary
