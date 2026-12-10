import LeanGateway.Statements
import ISDE.Intertwiners.FellerNormContinuity

/-! Compatibility bridge for the checked legacy ISDE norm-continuity theorem. -/

namespace LeanGateway

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology ZeroAtInfty

 
theorem isFellerMarkovSemigroup_of_pointwise {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [T2Space E] [SecondCountableTopology E] [LocallyCompactSpace E]
    (P : ℝ≥0 → Kernel E E)
    (hzero : P 0 = Kernel.id) (hcomp : ∀ s t, P (s + t) = P t ∘ₖ P s)
    (hfeller : ∀ t, IsFellerMarkov (P t))
    (hpoint : ∀ (f : C₀(E, ℝ)) x,
      Tendsto (fun t => ∫ y, f y ∂(P t x)) (𝓝 0) (𝓝 (f x))) :
    IsFellerMarkovSemigroup P := by
  let S : ISDE.MarkovSemigroup E :=
    ⟨P, fun t => (hfeller t).1, hzero, hcomp⟩
  have hS : ISDE.IsFeller S := ⟨fun t f => (hfeller t).2 f, hpoint⟩
  refine ⟨hzero, hcomp, hfeller, ?_⟩
  intro f ε hε
  have ht := Metric.tendsto_nhds.mp (hS.tendsto_operator_zero_norm f) ε hε
  filter_upwards [ht] with t ht
  intro x
  rw [dist_eq_norm] at ht
  have hb := (hS.operator t f - f).toBCF.norm_coe_le_norm x
  change ‖hS.operator t f x - f x‖ ≤ ‖hS.operator t f - f‖ at hb
  simpa only [ISDE.IsFeller.operator_apply] using hb.trans_lt ht

/-- The discrete specialization keeps the chamber's inferred topology instances. -/
theorem discreteFellerSemigroup_of_pointwise {n : ℕ}
    (P : ℝ≥0 → Kernel (DChamber n) (DChamber n))
    (hzero : P 0 = Kernel.id) (hcomp : ∀ s t, P (s + t) = P t ∘ₖ P s)
    (hfeller : ∀ t, IsFellerMarkov (P t))
    (hpoint : ∀ (f : C₀(DChamber n, ℝ)) x,
      Tendsto (fun t => ∫ y, f y ∂(P t x)) (𝓝 0) (𝓝 (f x))) :
    IsFellerMarkovSemigroup P :=
  isFellerMarkovSemigroup_of_pointwise P hzero hcomp hfeller hpoint

end LeanGateway
