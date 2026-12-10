module

public import LeanGateway.DiscreteFeller
public import LeanGateway.GatewayForward

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace LeanGateway

/-- The first intertwining in Theorem 1.4, equation (10). -/
theorem nonstationary_forward_gateway (n : ℕ) {β : ℝ} (hβ : 0 < β) (t : ℝ≥0) :
    poissonLink n ∘ₖ nonstationaryC n β t = nonstationaryD n β t ∘ₖ poissonLink n := by
  rcases eq_zero_or_pos t with rfl | ht
  · simp [nonstationaryC, nonstationaryD]
  · have ht' : (1 : ℝ) ≤ 1 + (t : ℝ) := le_add_of_nonneg_right (NNReal.coe_nonneg t)
    have hu : (1 : ℝ) ≤ 1 + (1 : ℝ) * (t : ℝ) := by simpa only [one_mul] using ht'
    have hF := discreteAffine_isFellerMarkov (n := n) hβ 1 t
      (by norm_num : (0 : ℝ≥0) < 1) (by simpa only [NNReal.coe_one] using ht')
    have h := forward_gateway hβ (u := 1) (σ := 1) (by norm_num) ht (by norm_num) hu
      (by simpa only [one_mul] using hF)
    simpa [nonstationaryC, nonstationaryD, ht.ne', poissonLinkScaled] using h

/-- Theorem 1.8, equation (20), on the full closed continuous chamber. -/
theorem theorem18 : Theorem18 := by
  intro n β σ _ hβ hσ t
  rcases eq_zero_or_pos t with rfl | ht
  · simp [stationaryC, stationaryD]
  · have hdecay : decay t < 1 := by
      change Real.exp (-(t : ℝ)) < 1
      exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
    have hv : 0 < 1 - decay t := tsub_pos_of_lt hdecay
    have hu : (decay t : ℝ) ≤ 1 + (σ : ℝ) * ((1 - decay t : ℝ≥0) : ℝ) := by
      exact (show (decay t : ℝ) ≤ 1 from decay_le_one t).trans
        (le_add_of_nonneg_right (mul_nonneg σ.property (1 - decay t).property))
    have hF := discreteAffine_isFellerMarkov (n := n) hβ (decay t) (σ * (1 - decay t))
      (decay_pos t) (by simpa only [NNReal.coe_mul] using hu)
    simpa only [stationaryC, stationaryD, ite_eq_right ht.ne'] using
      (forward_gateway hβ (decay_pos t) hv hσ hu hF)

end LeanGateway
