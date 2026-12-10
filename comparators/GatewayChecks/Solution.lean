import LeanGateway

/-! Solutions to the Laguerre gateway challenges, using the checked library. -/

open Filter MeasureTheory ProbabilityTheory LeanGateway
open scoped NNReal ProbabilityTheory Topology

namespace GatewayChecks

theorem partition_coordinates :
  ∀ n : ℕ, ∃ e : PaddedPartition n ≃ DChamber n,
    ∀ (p : PaddedPartition n) (i : Fin n), (e p).val i = p.val i.rev + i.val :=
  LeanGateway.partition_coordinates

theorem poissonLink_determinant :
  ∀ (n : ℕ) (x : CChamber n) (y : DChamber n), CollisionFree x →
    poissonLinkMass x y = vandermonde (dReal y) / vandermonde x.val *
      (Matrix.of fun i j : Fin n => poissonMass (x.val i) (y.val j)).det :=
  LeanGateway.poissonLink_determinant

theorem poissonLinkScaled_determinant :
  ∀ (n : ℕ) (σ : ℝ≥0), 0 < σ → ∀ (x : CChamber n) (y : DChamber n), CollisionFree x →
    poissonLinkMass (dilate σ x) y =
      ((σ : ℝ) ^ degree n)⁻¹ * vandermonde (dReal y) / vandermonde x.val *
        (Matrix.of fun i j : Fin n => poissonMass ((σ : ℝ) * x.val i) (y.val j)).det :=
  LeanGateway.poissonLinkScaled_determinant

theorem proposition12 :
  (∀ n : ℕ, 0 < n → IsFellerMarkov (poissonLink n)) ∧
  ∀ (n : ℕ) (β : ℝ), 0 < n → 0 < β → IsFellerMarkov (gammaLink n β) :=
  LeanGateway.proposition12

theorem proposition13 :
  ∀ (n : ℕ) (β : ℝ), 0 < n → 0 < β →
    IsFellerMarkovSemigroup (nonstationaryC n β) ∧
    IsFellerMarkovSemigroup (nonstationaryD n β) ∧
    ∀ t : ℝ≥0, 0 < t → HasContinuousDetDensity (nonstationaryC n β t) β 1 t :=
  LeanGateway.proposition13

theorem theorem14 :
  ∀ (n : ℕ) (β : ℝ), 0 < n → 0 < β → ∀ t : ℝ≥0,
    poissonLink n ∘ₖ nonstationaryC n β t = nonstationaryD n β t ∘ₖ poissonLink n ∧
    gammaLink n β ∘ₖ nonstationaryD n β t = nonstationaryC n β t ∘ₖ gammaLink n β :=
  LeanGateway.theorem14

theorem remark16 :
  ∀ (n : ℕ) (β : ℝ), 0 < n → 0 < β →
    gammaLink n β ∘ₖ poissonLink n = nonstationaryC n β 1 ∧
    poissonLink n ∘ₖ gammaLink n β = nonstationaryD n β 1 :=
  LeanGateway.remark16

theorem proposition17 :
  ∀ (n : ℕ) (β : ℝ) (σ : ℝ≥0), 0 < n → 0 < β → 0 < σ →
    IsFellerMarkov (poissonLinkScaled n σ) ∧
    IsFellerMarkovSemigroup (stationaryC n β) ∧
    IsFellerMarkovSemigroup (stationaryD n β σ) ∧
    ∀ t : ℝ≥0, 0 < t →
      HasContinuousDetDensity (stationaryC n β t) β (decay t) (1 - decay t) :=
  LeanGateway.proposition17

theorem theorem18 :
  ∀ (n : ℕ) (β : ℝ) (σ : ℝ≥0), 0 < n → 0 < β → 0 < σ → ∀ t : ℝ≥0,
    poissonLinkScaled n σ ∘ₖ stationaryC n β t = stationaryD n β σ t ∘ₖ poissonLinkScaled n σ :=
  LeanGateway.theorem18

theorem proposition110 :
  ∀ (n : ℕ) (β : ℝ) (σ : ℝ≥0), 0 < n → 0 < β → 0 < σ →
    IsProbabilityMeasure (laguerre n β) ∧
    IsInvariant (stationaryC n β) (laguerre n β) ∧
    IsProbabilityMeasure (meixner n β σ) ∧
    IsInvariant (stationaryD n β σ) (meixner n β σ) ∧
    ∀ μ : Measure (DChamber n), IsProbabilityMeasure μ →
      IsInvariant (stationaryD n β σ) μ → μ = meixner n β σ :=
  LeanGateway.proposition110

theorem proposition112 :
  ∀ (n : ℕ) (β : ℝ) (σ : ℝ≥0), 0 < n → 0 < β → 0 < σ →
    poissonLinkScaled n σ ∘ₘ laguerre n β = meixner n β σ :=
  LeanGateway.proposition112

/-- The commutation claim in Remark 1.6. -/
theorem remark16_commutes (n : ℕ) (β : ℝ) (hn : 0 < n) (hβ : 0 < β) (t : ℝ≥0) :
    nonstationaryC n β t ∘ₖ (gammaLink n β ∘ₖ poissonLink n) =
      (gammaLink n β ∘ₖ poissonLink n) ∘ₖ nonstationaryC n β t := by
  have hcomp := (LeanGateway.proposition13 n β hn hβ).1.2.1
  rw [LeanGateway.remark16_forward, ← hcomp 1 t, ← hcomp t 1, add_comm (1 : ℝ≥0) t]

/-- Remark 1.11, with uniqueness among invariant probability measures. -/
theorem laguerre_uniqueInvariant (n : ℕ) {β : ℝ} (hn : 0 < n) (hβ : 0 < β)
    (μ : Measure (CChamber n)) (hμ : IsProbabilityMeasure μ)
    (hInv : ∀ t : ℝ≥0, stationaryC n β t ∘ₘ μ = μ) : μ = laguerre n β :=
  LeanGateway.laguerre_uniqueInvariant n hn hβ μ hμ hInv

end GatewayChecks
