module

public import LeanGateway.WishartCoordinateLaws

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ComplexOrder BigOperators

namespace LeanGateway.WishartCoordinateLaws

open WishartRankOne WishartLaplaceUniqueness WishartAffine WishartBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {n : ℕ}

theorem residualProbability_ae_pos {β c : ℝ} (hβ : 0 < β) {t : ℝ≥0}
    (ht : 0 < t) (hc : 0 ≤ c) :
    ∀ᵐ y : ℝ≥0 ∂(residualProbability hβ ht hc).toMeasure, 0 < y := by
  change ∀ᵐ y : ℝ≥0 ∂(residualMeasure β t c).map Real.toNNReal, 0 < y
  apply (ae_map_iff (by fun_prop) measurableSet_Ioi).mpr
  filter_upwards [residualMeasure_ae_pos β c t] with y hy
  exact Real.toNNReal_pos.mpr hy

theorem measurableSet_posDef : MeasurableSet {Y : PSDCone n | Y.val.PosDef} := by
  have heq : {Y : PSDCone n | Y.val.PosDef} = {Y | Y.val.det ≠ 0} := by
    ext Y
    exact Y.property.posDef_iff_isUnit.trans
      ((Matrix.isUnit_iff_isUnit_det _).trans isUnit_iff_ne_zero)
  rw [heq]
  exact (isClosed_eq
    (show Continuous (fun Y : PSDCone n => Y.val.det) by fun_prop) continuous_const).measurableSet.compl

/-- With invertible complementary factor, the actual full-shape coordinate
law is strictly positive definite almost surely, even from zero residual. -/
theorem schurCompletionProbability_ae_posDef {β c : ℝ} (hβ : 0 < β) {t : ℝ≥0}
    (ht : 0 < t) (hc : 0 ≤ c) (L : Matrix (Fin n) (Fin n) ℂ) (hL : IsUnit L)
    (ν : ProbabilityMeasure (Fin n → ℂ)) :
    ∀ᵐ Y : PSDCone (n + 1) ∂(schurCompletionProbability hβ ht hc L ν).toMeasure, Y.val.PosDef := by
  unfold schurCompletionProbability
  apply (ae_map_iff (continuous_schurCompletion L).measurable.aemeasurable
    (measurableSet_posDef (n := n + 1))).mpr
  have hp : ∀ᵐ p : ℝ≥0 × (Fin n → ℂ)
      ∂(residualProbability hβ ht hc).toMeasure.prod ν.toMeasure, 0 < p.1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)).mpr
    filter_upwards [residualProbability_ae_pos hβ ht hc] with c hc
    exact ae_of_all ν.toMeasure fun _ => hc
  filter_upwards [hp] with p hp
  exact schurCompletion_posDef hL p.2 hp

theorem coordinateStepProbability_ae_posDef {β c : ℝ} (hβ : 0 < β) {t : ℝ≥0}
    (ht : 0 < t) (hc : 0 ≤ c) (L : Matrix (Fin n) (Fin n) ℂ) (hL : IsUnit L)
    (w : Fin n → ℂ) :
    ∀ᵐ Y : PSDCone (n + 1) ∂(coordinateStepProbability hβ ht hc L w).toMeasure, Y.val.PosDef :=
  schurCompletionProbability_ae_posDef hβ ht hc L hL (vectorGaussian t w)


end

end LeanGateway.WishartCoordinateLaws
