module

public import LeanGateway.EnsembleNormalization
public import LeanGateway.SemigroupRelations

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace LeanGateway

noncomputable section
set_option backward.isDefEq.respectTransparency false

def meixnerWeight {n : ℕ} (β σ : ℝ) (x : DChamber n) : ℝ :=
  vandermonde (dReal x) ^ 2 * ∏ i, negativeBinomialMass β σ (x.val i)

theorem meixnerWeight_nonneg {n : ℕ} {β σ : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ)
    (x : DChamber n) : 0 ≤ meixnerWeight β σ x :=
  mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ =>
    negativeBinomialMass_nonneg hβ hσ _)

/-- Scalar detailed balance lifts through the ordered determinant. -/
theorem orderedDiscreteMinor_detailedBalance {n : ℕ} {β σ : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (u d : ℝ≥0)
    (hbal : σ * (1 - (u : ℝ)) = (d : ℝ)) (x y : DChamber n) :
    (∏ i, negativeBinomialMass β σ (x.val i)) * orderedDiscreteMinor (affineDiscreteMass β u d) x y =
      (∏ i, negativeBinomialMass β σ (y.val i)) *
        orderedDiscreteMinor (affineDiscreteMass β u d) y x := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    affineDiscreteMass β u d (x.val i) (y.val j)
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    affineDiscreteMass β u d (y.val i) (x.val j)
  have hm : Matrix.diagonal (fun i => negativeBinomialMass β σ (x.val i)) * A =
      B.transpose * Matrix.diagonal (fun i => negativeBinomialMass β σ (y.val i)) := by
    ext i j
    simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply,
      A, B, Matrix.of_apply, mul_comm] using
      affineDiscreteMass_detailedBalance hβ hσ u d hbal (x.val i) (y.val j)
  have hd := congrArg Matrix.det hm
  simpa only [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose, A, B,
    orderedDiscreteMinor, mul_comm] using hd

theorem meixnerWeight_detailedBalance {n : ℕ} {β σ : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (u d : ℝ≥0)
    (hbal : σ * (1 - (u : ℝ)) = (d : ℝ)) (x y : DChamber n) :
    meixnerWeight β σ x * discreteAffineDensity β u d x y =
      meixnerWeight β σ y * discreteAffineDensity β u d y x := by
  have hd := orderedDiscreteMinor_detailedBalance hβ hσ u d hbal x y
  let c : ℝ := ((u : ℝ) ^ degree n)⁻¹
  have hx := discrete_vandermonde_ne_zero x
  have hy := discrete_vandermonde_ne_zero y
  calc
    _ = c * vandermonde (dReal x) * vandermonde (dReal y) *
        ((∏ i, negativeBinomialMass β σ (x.val i)) *
          orderedDiscreteMinor (affineDiscreteMass β u d) x y) := by
      unfold meixnerWeight discreteAffineDensity orderedDiscreteMinor c
      field_simp [hx, hy]
    _ = c * vandermonde (dReal x) * vandermonde (dReal y) *
        ((∏ i, negativeBinomialMass β σ (y.val i)) *
          orderedDiscreteMinor (affineDiscreteMass β u d) y x) := by rw [hd]
    _ = _ := by
      unfold meixnerWeight discreteAffineDensity orderedDiscreteMinor c
      field_simp [hx, hy]

theorem meixner_singleton {n : ℕ} {β : ℝ} {σ : ℝ≥0}
    (hβ : 0 < β) (hσ : 0 < σ) (x : DChamber n) :
    meixner n β σ {x} = (ENNReal.ofReal (meixnerNormalizer n β σ))⁻¹ *
      ENNReal.ofReal (meixnerWeight β σ x) := by
  rw [meixner, normalize, Measure.smul_apply, smul_eq_mul,
    meixnerUnnormalized_mass n hβ hσ]
  congr 1
  change (Measure.count.withDensity (fun y : DChamber n => ENNReal.ofReal
    (meixnerWeight β σ y))) {x} = _
  rw [withDensity_apply _ (measurableSet_singleton x)]
  simp

theorem meixner_singleton_detailedBalance {n : ℕ} {β : ℝ} {σ : ℝ≥0}
    (hβ : 0 < β) (hσ : 0 < σ) (u d : ℝ≥0)
    (hbal : (σ : ℝ) * (1 - (u : ℝ)) = (d : ℝ)) (x y : DChamber n) :
    meixner n β σ {x} * discreteAffine n β u d x {y} =
      meixner n β σ {y} * discreteAffine n β u d y {x} := by
  rw [meixner_singleton hβ hσ, meixner_singleton hβ hσ,
    discreteAffine_singleton, discreteAffine_singleton]
  have h := congrArg ENNReal.ofReal (meixnerWeight_detailedBalance hβ hσ u d hbal x y)
  have h' : ENNReal.ofReal (meixnerWeight β σ x) * ENNReal.ofReal (discreteAffineDensity β u d x y) =
      ENNReal.ofReal (meixnerWeight β σ y) * ENNReal.ofReal (discreteAffineDensity β u d y x) :=
    (ENNReal.ofReal_mul (q := discreteAffineDensity β u d x y)
      (meixnerWeight_nonneg hβ σ.coe_nonneg x)).symm.trans
        (h.trans (ENNReal.ofReal_mul (q := discreteAffineDensity β u d y x)
          (meixnerWeight_nonneg hβ σ.coe_nonneg y)))
  simpa only [mul_assoc] using congrArg
    (fun z : ℝ≥0∞ => (ENNReal.ofReal (meixnerNormalizer n β σ))⁻¹ * z) h'

/-- Singleton balance suffices for invariance on a countable state space. -/
theorem measure_comp_eq_of_singleton_balance {α : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] (K : Kernel α α) [IsMarkovKernel K]
    (μ : Measure α) (hbal : ∀ x y, μ {x} * K x {y} = μ {y} * K y {x}) :
    K ∘ₘ μ = μ := by
  apply Measure.ext_of_singleton
  intro y
  have hrow : (∑' x, K y {x}) = 1 := by
    simpa using (lintegral_countable' (μ := K y) (fun _ => (1 : ℝ≥0∞))).symm
  change (μ.bind K) {y} = μ {y}
  rw [Measure.bind_apply (measurableSet_singleton y) (Kernel.aemeasurable K),
    lintegral_countable']
  calc
    (∑' x, K x {y} * μ {x}) = ∑' x, μ {y} * K y {x} := by
      congr 1
      funext x
      rw [mul_comm, hbal x y]
    _ = μ {y} * ∑' x, K y {x} := ENNReal.tsum_mul_left
    _ = μ {y} := by rw [hrow, mul_one]

theorem meixner_invariant_discreteAffine {n : ℕ} {β : ℝ} {σ : ℝ≥0}
    (hβ : 0 < β) (hσ : 0 < σ) (u d : ℝ≥0) (hu : 0 < u)
    (hbound : (u : ℝ) ≤ 1 + (d : ℝ))
    (hbal : (σ : ℝ) * (1 - (u : ℝ)) = (d : ℝ)) :
    discreteAffine n β u d ∘ₘ meixner n β σ = meixner n β σ := by
  let := discreteAffine_isMarkovKernel (n := n) hβ u d hu hbound
  exact measure_comp_eq_of_singleton_balance _ _
    (meixner_singleton_detailedBalance hβ hσ u d hbal)

theorem meixner_isInvariant (n : ℕ) {β : ℝ} {σ : ℝ≥0}
    (hβ : 0 < β) (hσ : 0 < σ) : IsInvariant (stationaryD n β σ) (meixner n β σ) := by
  intro t
  by_cases ht : t = 0
  · subst t
    simp [stationaryD]
  · rw [stationaryD, ite_eq_right ht]
    apply meixner_invariant_discreteAffine hβ hσ _ _ (decay_pos t)
    · have hdec : (decay t : ℝ) ≤ 1 := decay_le_one t
      have hd : 0 ≤ ((σ * (1 - decay t) : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
      linarith
    · rw [NNReal.coe_mul, NNReal.coe_sub (decay_le_one t), NNReal.coe_one]

end

end LeanGateway
