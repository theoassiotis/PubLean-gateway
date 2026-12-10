module

public import LeanGateway.ContinuousBalance
public import LeanGateway.DiscreteBalance
public import LeanGateway.ForwardResults
public import LeanGateway.InvariantUniqueness
public import LeanGateway.PoissonSeparation
public import LeanGateway.SemigroupRelations

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace LeanGateway

theorem stationaryD_singleton_pos {n : ℕ} {β : ℝ} {σ t : ℝ≥0}
    (hβ : 0 < β) (hσ : 0 < σ) (ht : 0 < t) (x y : DChamber n) :
    0 < stationaryD n β σ t x {y} := by
  have hu : decay t < 1 := by
    change Real.exp (-(t : ℝ)) < 1
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have hd : 0 < σ * (1 - decay t) := mul_pos hσ (tsub_pos_of_lt hu)
  have hlt : (decay t : ℝ) < 1 + (↑(σ * (1 - decay t)) : ℝ) :=
    (show (decay t : ℝ) < 1 from hu).trans_le (le_add_of_nonneg_right (NNReal.coe_nonneg _))
  rw [stationaryD, ite_eq_right ht.ne', discreteAffine_singleton, ENNReal.ofReal_pos]
  exact discreteAffineDensity_pos hβ _ _ (decay_pos t) hd hlt x y

theorem meixner_uniqueInvariant (n : ℕ) {β : ℝ} {σ : ℝ≥0}
    (hβ : 0 < β) (hσ : 0 < σ) (μ : Measure (DChamber n)) (hμ : IsProbabilityMeasure μ)
    (h : IsInvariant (stationaryD n β σ) μ) : μ = meixner n β σ := by
  have := stationaryD_isMarkovKernel (n := n) hβ σ 1
  have := meixner_isProbabilityMeasure n hβ hσ
  exact invariant_probability_unique_of_strictly_positive_time (stationaryD n β σ) 1
    (stationaryD_singleton_pos hβ hσ (by norm_num)) μ (meixner n β σ) h
    (meixner_isInvariant n hβ hσ)

/-- Proposition 1.10, including uniqueness of the invariant discrete probability measure. -/
theorem proposition110 : Proposition110 := by
  intro n β σ _ hβ hσ
  exact ⟨laguerre_isProbabilityMeasure n hβ, laguerre_isInvariant n hβ,
    meixner_isProbabilityMeasure n hβ hσ, meixner_isInvariant n hβ hσ,
    meixner_uniqueInvariant n hβ hσ⟩

/-- Proposition 1.12, by stationary intertwining and discrete invariant uniqueness. -/
theorem proposition112 : Proposition112 := by
  intro n β σ hn hβ hσ
  have := laguerre_isProbabilityMeasure n hβ
  apply meixner_uniqueInvariant n hβ hσ _ inferInstance
  intro t
  rw [Measure.comp_assoc, ← theorem18 n β σ hn hβ hσ t, ← Measure.comp_assoc,
    laguerre_isInvariant n hβ t]

/-- Remark 1.11: the Laguerre ensemble is the unique invariant probability measure. -/
theorem laguerre_uniqueInvariant (n : ℕ) {β : ℝ} (hn : 0 < n) (hβ : 0 < β)
    (μ : Measure (CChamber n)) (hμ : IsProbabilityMeasure μ)
    (hInv : IsInvariant (stationaryC n β) μ) : μ = laguerre n β := by
  have := laguerre_isProbabilityMeasure n hβ
  have hOne : poissonLinkScaled n 1 = poissonLink n := by simp [poissonLinkScaled]
  have hPush : poissonLinkScaled n 1 ∘ₘ μ = meixner n β 1 := by
    apply meixner_uniqueInvariant n hβ zero_lt_one _ inferInstance
    intro t
    rw [Measure.comp_assoc, ← theorem18 n β 1 hn hβ zero_lt_one t,
      ← Measure.comp_assoc, hInv t]
  apply poissonLink_measure_comp_injective
  rw [← hOne, hPush, proposition112 n β 1 hn hβ zero_lt_one]

end LeanGateway
