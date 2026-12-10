module

public import LeanGateway.Kernels
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology ZeroAtInfty

namespace LeanGateway

noncomputable section

def IsFellerMarkov {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [MeasurableSpace α] [MeasurableSpace β] (P : Kernel α β) : Prop :=
  IsMarkovKernel P ∧ ∀ f : C₀(β, ℝ), ∃ g : C₀(α, ℝ),
    ∀ x : α, g x = ∫ y, f y ∂(P x)

def IsFellerMarkovSemigroup {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (P : ℝ≥0 → Kernel α α) : Prop :=
  P 0 = Kernel.id ∧
  (∀ s t, P (s + t) = P t ∘ₖ P s) ∧
  (∀ t, IsFellerMarkov (P t)) ∧
  ∀ (f : C₀(α, ℝ)) (ε : ℝ), 0 < ε →
    ∀ᶠ t in 𝓝 (0 : ℝ≥0), ∀ x : α, ‖(∫ y, f y ∂(P t x)) - f x‖ < ε

def IsInvariant {α : Type*} [MeasurableSpace α]
    (P : ℝ≥0 → Kernel α α) (μ : Measure α) : Prop :=
  ∀ t, P t ∘ₘ μ = μ

/-- Increasing sites are the reversed padded partition coordinates plus their indices. -/
def PartitionCoordinates : Prop :=
  ∀ n : ℕ, ∃ e : PaddedPartition n ≃ DChamber n,
    ∀ (p : PaddedPartition n) (i : Fin n), (e p).val i = p.val i.rev + i.val

def continuousDetDensity {n : ℕ} (β : ℝ) (u v : ℝ≥0) (x y : CChamber n) : ℝ :=
  ((u : ℝ) ^ degree n)⁻¹ * vandermonde y.val / vandermonde x.val *
    (Matrix.of fun i j : Fin n => affineGammaDensity β u v (x.val i) (y.val j)).det

/-- Identification with the continuous density on collision-free starts, in measure form. -/
def HasContinuousDetDensity {n : ℕ} (P : Kernel (CChamber n) (CChamber n))
    (β : ℝ) (u v : ℝ≥0) : Prop :=
  ∀ x : CChamber n, CollisionFree x →
    P x = (chamberVolume n).withDensity
      (fun y => ENNReal.ofReal (continuousDetDensity β u v x y))

/-- Agreement of the boundary-safe Schur representative with (8). -/
def PoissonLinkDeterminant : Prop :=
  ∀ (n : ℕ) (x : CChamber n) (y : DChamber n), CollisionFree x →
    poissonLinkMass x y = vandermonde (dReal y) / vandermonde x.val *
      (Matrix.of fun i j : Fin n => poissonMass (x.val i) (y.val j)).det

/-- The scaled representative agrees with (19), including its Vandermonde factor. -/
def PoissonLinkScaledDeterminant : Prop :=
  ∀ (n : ℕ) (σ : ℝ≥0), 0 < σ → ∀ (x : CChamber n) (y : DChamber n), CollisionFree x →
    poissonLinkMass (dilate σ x) y =
      ((σ : ℝ) ^ degree n)⁻¹ * vandermonde (dReal y) / vandermonde x.val *
        (Matrix.of fun i j : Fin n => poissonMass ((σ : ℝ) * x.val i) (y.val j)).det

/-- Proposition 1.2, with the positive-shape range for the reverse density (9). -/
def Proposition12 : Prop :=
  (∀ n : ℕ, 0 < n → IsFellerMarkov (poissonLink n)) ∧
  ∀ (n : ℕ) (β : ℝ), 0 < n → 0 < β → IsFellerMarkov (gammaLink n β)

/-- Proposition 1.3 and identification (5) with the determinantal transition. -/
def Proposition13 : Prop :=
  ∀ (n : ℕ) (β : ℝ), 0 < n → 0 < β →
    IsFellerMarkovSemigroup (nonstationaryC n β) ∧
    IsFellerMarkovSemigroup (nonstationaryD n β) ∧
    ∀ t : ℝ≥0, 0 < t → HasContinuousDetDensity (nonstationaryC n β t) β 1 t

/-- Theorem 1.4, equations (10) and (11). Composition acts right to left. -/
def Theorem14 : Prop :=
  ∀ (n : ℕ) (β : ℝ), 0 < n → 0 < β → ∀ t : ℝ≥0,
    poissonLink n ∘ₖ nonstationaryC n β t = nonstationaryD n β t ∘ₖ poissonLink n ∧
    gammaLink n β ∘ₖ nonstationaryD n β t = nonstationaryC n β t ∘ₖ gammaLink n β

/-- Remark 1.6, equations (12) and (13). -/
def Remark16 : Prop :=
  ∀ (n : ℕ) (β : ℝ), 0 < n → 0 < β →
    gammaLink n β ∘ₖ poissonLink n = nonstationaryC n β 1 ∧
    poissonLink n ∘ₖ gammaLink n β = nonstationaryD n β 1

/-- Proposition 1.7 and identification (16) with the stationary determinant. -/
def Proposition17 : Prop :=
  ∀ (n : ℕ) (β : ℝ) (σ : ℝ≥0), 0 < n → 0 < β → 0 < σ →
    IsFellerMarkov (poissonLinkScaled n σ) ∧
    IsFellerMarkovSemigroup (stationaryC n β) ∧
    IsFellerMarkovSemigroup (stationaryD n β σ) ∧
    ∀ t : ℝ≥0, 0 < t →
      HasContinuousDetDensity (stationaryC n β t) β (decay t) (1 - decay t)

/-- Theorem 1.8, equation (20). -/
def Theorem18 : Prop :=
  ∀ (n : ℕ) (β : ℝ) (σ : ℝ≥0), 0 < n → 0 < β → 0 < σ → ∀ t : ℝ≥0,
    poissonLinkScaled n σ ∘ₖ stationaryC n β t = stationaryD n β σ t ∘ₖ poissonLinkScaled n σ

/-- Proposition 1.10, with uniqueness among invariant probability measures. -/
def Proposition110 : Prop :=
  ∀ (n : ℕ) (β : ℝ) (σ : ℝ≥0), 0 < n → 0 < β → 0 < σ →
    IsProbabilityMeasure (laguerre n β) ∧
    IsInvariant (stationaryC n β) (laguerre n β) ∧
    IsProbabilityMeasure (meixner n β σ) ∧
    IsInvariant (stationaryD n β σ) (meixner n β σ) ∧
    ∀ μ : Measure (DChamber n), IsProbabilityMeasure μ →
      IsInvariant (stationaryD n β σ) μ → μ = meixner n β σ

/-- Proposition 1.12, equation (23), as equality of measures on the countable chamber. -/
def Proposition112 : Prop :=
  ∀ (n : ℕ) (β : ℝ) (σ : ℝ≥0), 0 < n → 0 < β → 0 < σ →
    poissonLinkScaled n σ ∘ₘ laguerre n β = meixner n β σ

end

end LeanGateway
