module

public import LeanGateway.DiscreteNearestNeighbor
public import LeanGateway.DiscreteFeller

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace LeanGateway

theorem discreteAffineDensity_identity {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (x y : DChamber n) : discreteAffineDensity β 1 0 x y = if y = x then 1 else 0 := by
  classical
  by_cases hy : y = x
  · subst y
    simp [discreteAffineDensity_identity_self hβ]
  · rw [ite_eq_right hy]
    have hOne : (0 : ℝ≥0) < 1 := by norm_num
    have hBound : ((1 : ℝ≥0) : ℝ) ≤ 1 + ((0 : ℝ≥0) : ℝ) := by norm_num
    have hNonneg := discreteAffineDensity_nonneg (n := n) hβ 1 0 hBound
    have hsum := hasSum_discreteAffineDensity hβ 1 0 hOne hBound x
    have hPair := hsum.summable.sum_le_tsum {y, x} (fun z _ => hNonneg x z)
    rw [Finset.sum_insert (by simpa using hy), Finset.sum_singleton,
      discreteAffineDensity_identity_self hβ, hsum.tsum_eq] at hPair
    exact le_antisymm (by linarith) (hNonneg x y)

private theorem discreteAffine_real_singleton {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (u d : ℝ≥0) (hBound : (u : ℝ) ≤ 1 + (d : ℝ)) (x y : DChamber n) :
    (discreteAffine n β u d x).real {y} = discreteAffineDensity β u d x y := by
  rw [measureReal_def, discreteAffine_singleton,
    ENNReal.toReal_ofReal (discreteAffineDensity_nonneg hβ u d hBound x y)]

theorem nonstationaryD_real_singleton {n : ℕ} {β : ℝ} (hβ : 0 < β) (t : ℝ≥0)
    (x y : DChamber n) :
    (nonstationaryD n β t x).real {y} = discreteAffineDensity β 1 t x y := by
  classical
  rcases eq_zero_or_pos t with rfl | ht
  · rw [nonstationaryD_zero, Kernel.id_apply, discreteAffineDensity_identity hβ,
      measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton y)]
    by_cases hy : y = x
    · subst y
      simp
    · simp [hy]
  · rw [nonstationaryD, ite_eq_right ht.ne']
    apply discreteAffine_real_singleton hβ
    simpa only [NNReal.coe_one] using le_add_of_nonneg_right (NNReal.coe_nonneg t)

theorem stationaryD_real_singleton {n : ℕ} {β : ℝ} (hβ : 0 < β) (σ t : ℝ≥0)
    (x y : DChamber n) :
    (stationaryD n β σ t x).real {y} =
      discreteAffineDensity β (decay t) (σ * (1 - decay t)) x y := by
  rcases eq_zero_or_pos t with rfl | ht
  · have hdec : decay 0 = 1 := by
      apply NNReal.eq
      change Real.exp (-0) = 1
      simp
    rw [stationaryD_zero, ← nonstationaryD_zero n β, nonstationaryD_real_singleton hβ,
      hdec, tsub_self, mul_zero]
  · rw [stationaryD, ite_eq_right ht.ne']
    apply discreteAffine_real_singleton hβ
    exact (show (decay t : ℝ) ≤ 1 from decay_le_one t).trans
      (le_add_of_nonneg_right (NNReal.coe_nonneg _))

/-- Right derivative of the actual critical transition probability between ordered states. -/
theorem hasDerivWithinAt_nonstationaryD_singleton {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (x y : DChamber n) :
    HasDerivWithinAt (fun t : ℝ => (nonstationaryD n β t.toNNReal x).real {y})
      (vandermonde (dReal y) / vandermonde (dReal x) *
        ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, if y.val j = x.val j then (1 : ℝ) else 0) *
          criticalScalarEntryRate β (x.val i) (y.val i)) (Ici 0) 0 := by
  simpa only [nonstationaryD_real_singleton hβ] using
    hasDerivWithinAt_criticalNearestNeighborDensity hβ x y

/-- Right derivative of the actual stationary transition probability between ordered states. -/
theorem hasDerivWithinAt_stationaryD_singleton {n : ℕ} {β : ℝ} (hβ : 0 < β) (σ : ℝ≥0)
    (x y : DChamber n) :
    HasDerivWithinAt (fun t : ℝ => (stationaryD n β σ t.toNNReal x).real {y})
      (vandermonde (dReal y) / vandermonde (dReal x) *
        ((if x = y then (degree n : ℝ) else 0) +
          ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, if y.val j = x.val j then (1 : ℝ) else 0) *
            stationaryScalarEntryRate β σ (x.val i) (y.val i))) (Ici 0) 0 := by
  simpa only [stationaryD_real_singleton hβ] using
    hasDerivWithinAt_stationaryNearestNeighborDensity hβ σ x y

end LeanGateway
