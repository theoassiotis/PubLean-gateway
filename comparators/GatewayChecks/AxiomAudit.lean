import GatewayChecks.Solution
import Lean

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
