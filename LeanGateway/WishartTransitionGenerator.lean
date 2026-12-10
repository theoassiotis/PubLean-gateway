module

public import LeanGateway.WishartGenerator
public import LeanGateway.WishartMatrix

@[expose] public section

open Matrix MeasureTheory Set
open scoped ComplexOrder NNReal

namespace LeanGateway.WishartGenerator

open WishartAffine WishartBoundary WishartLaplaceUniqueness

variable {n : ℕ} {β : ℝ}

/-- Generator of the actual critical Wishart kernel on matrix Laplace tests. -/
theorem hasDerivWithinAt_criticalMatrix_laplaceTest (hn : 0 < n) (hβ : 0 < β)
    (X : PSDCone n) (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.PosSemidef) :
    HasDerivWithinAt
      (fun t : ℝ => ∫ Y, laplaceTest S hS Y ∂criticalMatrixKernel hn hβ t.toNNReal X)
      (((X.val * S * S).trace.re - shape β n * S.trace.re) *
        Real.exp (-(X.val * S).trace.re)) (Ici 0) 0 := by
  apply (hasDerivAt_laplace_time_zero (shape β n) X.val S).hasDerivWithinAt.congr_of_mem _ (by simp)
  intro t ht
  have ht0 : 0 ≤ t := ht
  rw [criticalMatrixKernel_has_laplace hn hβ t.toNNReal X S hS, Real.coe_toNNReal _ ht0]

/-- Generator of the actual stationary Wishart kernel on matrix Laplace tests. -/
theorem hasDerivWithinAt_stationaryMatrix_laplaceTest (hn : 0 < n) (hβ : 0 < β)
    (X : PSDCone n) (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.PosSemidef) :
    HasDerivWithinAt
      (fun t : ℝ => ∫ Y, laplaceTest S hS Y ∂stationaryMatrixKernel hn hβ t.toNNReal X)
      (((X.val * S * S).trace.re + (X.val * S).trace.re - shape β n * S.trace.re) *
        Real.exp (-(X.val * S).trace.re)) (Ici 0) 0 := by
  apply (hasDerivAt_laplace_stationary_zero (shape β n) X.val S).hasDerivWithinAt.congr_of_mem _ (by simp)
  intro t ht
  have ht0 : 0 ≤ t := ht
  have hd : (decay t.toNNReal : ℝ) = Real.exp (-t) := by
    change Real.exp (-(t.toNNReal : ℝ)) = Real.exp (-t)
    rw [Real.coe_toNNReal _ ht0]
  rw [stationaryMatrixKernel_has_laplace hn hβ t.toNNReal X S hS,
    NNReal.coe_sub (decay_le_one _), NNReal.coe_one, hd]

end LeanGateway.WishartGenerator
