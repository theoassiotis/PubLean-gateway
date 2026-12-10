import GatewayChecks.Solution
import Lean

set_option autoImplicit false
open LeanGateway Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology

#check (GatewayChecks.partition_coordinates : 
  ∀ n : ℕ, ∃ e : PaddedPartition n ≃ DChamber n,
    ∀ (p : PaddedPartition n) (i : Fin n), (e p).val i = p.val i.rev + i.val)
#print axioms GatewayChecks.partition_coordinates
#check (GatewayChecks.poissonLink_determinant : 
  ∀ (n : ℕ) (x : CChamber n) (y : DChamber n), CollisionFree x →
    poissonLinkMass x y = vandermonde (dReal y) / vandermonde x.val *
      (Matrix.of fun i j : Fin n => poissonMass (x.val i) (y.val j)).det)
#print axioms GatewayChecks.poissonLink_determinant
#check (GatewayChecks.poissonLinkScaled_determinant : 
  ∀ (n : ℕ) (σ : ℝ≥0), 0 < σ → ∀ (x : CChamber n) (y : DChamber n), CollisionFree x →
    poissonLinkMass (dilate σ x) y =
      ((σ : ℝ) ^ degree n)⁻¹ * vandermonde (dReal y) / vandermonde x.val *
        (Matrix.of fun i j : Fin n => poissonMass ((σ : ℝ) * x.val i) (y.val j)).det)
#print axioms GatewayChecks.poissonLinkScaled_determinant
#check (GatewayChecks.proposition12 : 
  (∀ n : ℕ, 0 < n → IsFellerMarkov (poissonLink n)) ∧
  ∀ (n : ℕ) (β : ℝ), 0 < n → 0 < β → IsFellerMarkov (gammaLink n β))
#print axioms GatewayChecks.proposition12
#check (GatewayChecks.proposition13 : 
  ∀ (n : ℕ) (β : ℝ), 0 < n → 0 < β →
    IsFellerMarkovSemigroup (nonstationaryC n β) ∧
    IsFellerMarkovSemigroup (nonstationaryD n β) ∧
    ∀ t : ℝ≥0, 0 < t → HasContinuousDetDensity (nonstationaryC n β t) β 1 t)
#print axioms GatewayChecks.proposition13
#check (GatewayChecks.theorem14 : 
  ∀ (n : ℕ) (β : ℝ), 0 < n → 0 < β → ∀ t : ℝ≥0,
    poissonLink n ∘ₖ nonstationaryC n β t = nonstationaryD n β t ∘ₖ poissonLink n ∧
    gammaLink n β ∘ₖ nonstationaryD n β t = nonstationaryC n β t ∘ₖ gammaLink n β)
#print axioms GatewayChecks.theorem14
#check (GatewayChecks.remark16 : 
  ∀ (n : ℕ) (β : ℝ), 0 < n → 0 < β →
    gammaLink n β ∘ₖ poissonLink n = nonstationaryC n β 1 ∧
    poissonLink n ∘ₖ gammaLink n β = nonstationaryD n β 1)
#print axioms GatewayChecks.remark16
#check (GatewayChecks.proposition17 : 
  ∀ (n : ℕ) (β : ℝ) (σ : ℝ≥0), 0 < n → 0 < β → 0 < σ →
    IsFellerMarkov (poissonLinkScaled n σ) ∧
    IsFellerMarkovSemigroup (stationaryC n β) ∧
    IsFellerMarkovSemigroup (stationaryD n β σ) ∧
    ∀ t : ℝ≥0, 0 < t →
      HasContinuousDetDensity (stationaryC n β t) β (decay t) (1 - decay t))
#print axioms GatewayChecks.proposition17
#check (GatewayChecks.theorem18 : 
  ∀ (n : ℕ) (β : ℝ) (σ : ℝ≥0), 0 < n → 0 < β → 0 < σ → ∀ t : ℝ≥0,
    poissonLinkScaled n σ ∘ₖ stationaryC n β t = stationaryD n β σ t ∘ₖ poissonLinkScaled n σ)
#print axioms GatewayChecks.theorem18
#check (GatewayChecks.proposition110 : 
  ∀ (n : ℕ) (β : ℝ) (σ : ℝ≥0), 0 < n → 0 < β → 0 < σ →
    IsProbabilityMeasure (laguerre n β) ∧
    IsInvariant (stationaryC n β) (laguerre n β) ∧
    IsProbabilityMeasure (meixner n β σ) ∧
    IsInvariant (stationaryD n β σ) (meixner n β σ) ∧
    ∀ μ : Measure (DChamber n), IsProbabilityMeasure μ →
      IsInvariant (stationaryD n β σ) μ → μ = meixner n β σ)
#print axioms GatewayChecks.proposition110
#check (GatewayChecks.proposition112 : 
  ∀ (n : ℕ) (β : ℝ) (σ : ℝ≥0), 0 < n → 0 < β → 0 < σ →
    poissonLinkScaled n σ ∘ₘ laguerre n β = meixner n β σ)
#print axioms GatewayChecks.proposition112
#check (GatewayChecks.remark16_commutes :
  ∀ (n : ℕ) (β : ℝ), 0 < n → 0 < β → ∀ t : ℝ≥0,
    nonstationaryC n β t ∘ₖ (gammaLink n β ∘ₖ poissonLink n) =
      (gammaLink n β ∘ₖ poissonLink n) ∘ₖ nonstationaryC n β t)
#print axioms GatewayChecks.remark16_commutes
#check (GatewayChecks.laguerre_uniqueInvariant :
  ∀ (n : ℕ) {β : ℝ}, 0 < n → 0 < β →
    ∀ μ : Measure (CChamber n), IsProbabilityMeasure μ →
      (∀ t : ℝ≥0, stationaryC n β t ∘ₘ μ = μ) → μ = laguerre n β)
#print axioms GatewayChecks.laguerre_uniqueInvariant

open Lean Elab Command

set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let modules := env.header.modules.map (·.module)
  if modules.contains `GatewayChecks.Challenge then
    throwError "Challenge imported into the solution audit"
  let declarations : Array Name := env.constants.fold (fun acc name _ =>
    match env.getModuleIdxFor? name with
    | some idx =>
      let mod := modules[idx.toNat]!
      if (`LeanGateway).isPrefixOf mod || mod == `GatewayChecks.Solution then
        acc.push name
      else acc
    | none => acc) #[]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : NameSet := {}
  let mut solutions : Nat := 0
  for name in declarations do
    if (`GatewayChecks).isPrefixOf name then
      solutions := solutions + 1
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "Unexpected axiom {axiomName} in {name}"
      used := used.insert axiomName
  unless solutions > 0 do
    throwError "No solution declarations found"
  logInfo m!"Audited {declarations.size} declarations ({solutions} solutions). Axioms {used.toList}."
