import LeanGateway.Statements

 







open Filter MeasureTheory ProbabilityTheory LeanGateway
open scoped NNReal ProbabilityTheory Topology

namespace GatewayChecks

theorem partition_coordinates :
  ∀ n : ℕ, ∃ e : PaddedPartition n ≃ DChamber n,
    ∀ (p : PaddedPartition n) (i : Fin n), (e p).val i = p.val i.rev + i.val :=
  by sorry

theorem poissonLink_determinant :
  ∀ (n : ℕ) (x : CChamber n) (y : DChamber n), CollisionFree x →
    poissonLinkMass x y = vandermonde (dReal y) / vandermonde x.val *
      (Matrix.of fun i j : Fin n => poissonMass (x.val i) (y.val j)).det :=
  by sorry

theorem poissonLinkScaled_determinant :
  ∀ (n : ℕ) (σ : ℝ≥0), 0 < σ → ∀ (x : CChamber n) (y : DChamber n), CollisionFree x →
    poissonLinkMass (dilate σ x) y =
      ((σ : ℝ) ^ degree n)⁻¹ * vandermonde (dReal y) / vandermonde x.val *
        (Matrix.of fun i j : Fin n => poissonMass ((σ : ℝ) * x.val i) (y.val j)).det :=
  by sorry

theorem proposition12 :
  (∀ n : ℕ, 0 < n → IsFellerMarkov (poissonLink n)) ∧
  ∀ (n : ℕ) (β : ℝ), 0 < n → 0 < β → IsFellerMarkov (gammaLink n β) :=
  by sorry

theorem proposition13 :
  ∀ (n : ℕ) (β : ℝ), 0 < n → 0 < β →
    IsFellerMarkovSemigroup (nonstationaryC n β) ∧
    IsFellerMarkovSemigroup (nonstationaryD n β) ∧
    ∀ t : ℝ≥0, 0 < t → HasContinuousDetDensity (nonstationaryC n β t) β 1 t :=
  by sorry

theorem theorem14 :
  ∀ (n : ℕ) (β : ℝ), 0 < n → 0 < β → ∀ t : ℝ≥0,
    poissonLink n ∘ₖ nonstationaryC n β t = nonstationaryD n β t ∘ₖ poissonLink n ∧
    gammaLink n β ∘ₖ nonstationaryD n β t = nonstationaryC n β t ∘ₖ gammaLink n β :=
  by sorry

theorem remark16 :
  ∀ (n : ℕ) (β : ℝ), 0 < n → 0 < β →
    gammaLink n β ∘ₖ poissonLink n = nonstationaryC n β 1 ∧
    poissonLink n ∘ₖ gammaLink n β = nonstationaryD n β 1 :=
  by sorry

theorem proposition17 :
  ∀ (n : ℕ) (β : ℝ) (σ : ℝ≥0), 0 < n → 0 < β → 0 < σ →
    IsFellerMarkov (poissonLinkScaled n σ) ∧
    IsFellerMarkovSemigroup (stationaryC n β) ∧
    IsFellerMarkovSemigroup (stationaryD n β σ) ∧
    ∀ t : ℝ≥0, 0 < t →
      HasContinuousDetDensity (stationaryC n β t) β (decay t) (1 - decay t) :=
  by sorry

theorem theorem18 :
  ∀ (n : ℕ) (β : ℝ) (σ : ℝ≥0), 0 < n → 0 < β → 0 < σ → ∀ t : ℝ≥0,
    poissonLinkScaled n σ ∘ₖ stationaryC n β t = stationaryD n β σ t ∘ₖ poissonLinkScaled n σ :=
  by sorry

theorem proposition110 :
  ∀ (n : ℕ) (β : ℝ) (σ : ℝ≥0), 0 < n → 0 < β → 0 < σ →
    IsProbabilityMeasure (laguerre n β) ∧
    IsInvariant (stationaryC n β) (laguerre n β) ∧
    IsProbabilityMeasure (meixner n β σ) ∧
    IsInvariant (stationaryD n β σ) (meixner n β σ) ∧
    ∀ μ : Measure (DChamber n), IsProbabilityMeasure μ →
      IsInvariant (stationaryD n β σ) μ → μ = meixner n β σ :=
  by sorry

theorem proposition112 :
  ∀ (n : ℕ) (β : ℝ) (σ : ℝ≥0), 0 < n → 0 < β → 0 < σ →
    poissonLinkScaled n σ ∘ₘ laguerre n β = meixner n β σ :=
  by sorry

/-- The commutation claim in Remark 1.6. -/
theorem remark16_commutes (n : ℕ) (β : ℝ) (hn : 0 < n) (hβ : 0 < β) (t : ℝ≥0) :
    nonstationaryC n β t ∘ₖ (gammaLink n β ∘ₖ poissonLink n) =
      (gammaLink n β ∘ₖ poissonLink n) ∘ₖ nonstationaryC n β t := by
  sorry

/-- Remark 1.11, with uniqueness among invariant probability measures. -/
theorem laguerre_uniqueInvariant (n : ℕ) {β : ℝ} (hn : 0 < n) (hβ : 0 < β)
    (μ : Measure (CChamber n)) (hμ : IsProbabilityMeasure μ)
    (hInv : ∀ t : ℝ≥0, stationaryC n β t ∘ₘ μ = μ) : μ = laguerre n β :=
  by sorry

end GatewayChecks
