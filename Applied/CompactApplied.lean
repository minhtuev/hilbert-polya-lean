import Applied.PrimeEstimateFromRH
import HilbertPolya.DirectSpectrum.CompactTheorem
import Audit.LegacyCompactControl

/-!
# `Applied.CompactApplied`

Unconditional applied compact spectral theorem (`compact_from_projected`, `witness_from_projected`) and route-separation audit.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace HilbertPolya.DirectSpectrum.Direct
open PrimeJacobi

theorem compact_from_projected : IsHilbertPolyaCompact primeJacobiCompact :=
  HilbertPolya.DirectSpectrum.Direct.compact_statement PrimeEstimate.projected_estimate

theorem witness_from_projected : type_of% HilbertPolya.exists_hilbertPolyaCompact :=
  HilbertPolya.DirectSpectrum.Direct.witnessed PrimeEstimate.projected_estimate

#hp_natural HilbertPolya.PrimeJacobi.primeJacobiCompact
#print axioms HilbertPolya.DirectSpectrum.Direct.compact_from_projected
#print axioms HilbertPolya.DirectSpectrum.Direct.witness_from_projected

open Lean Elab Command

elab "#hp_check_compact_applied_inputs" : command => do
  let env ← getEnv
  let some (.thmInfo target) := env.find? ``HilbertPolya.exists_hilbertPolyaCompact
    | throwError "missing target statement"
  let some (.thmInfo fresh) := env.find? ``HilbertPolya.DirectSpectrum.Direct.witness_from_projected
    | throwError "missing direct witness"
  unless target.type == fresh.type && target.levelParams == fresh.levelParams do
    throwError "target expression mismatch"
  logInfo "Applied exact target type check passed"
  let pairs : List (Name × Name) :=
    [(``HilbertPolya.PrimeEstimate.compact_from_arithmetic,
      ``HilbertPolya.PrimeEstimate.exists_hilbertPolyaCompact_of_primeSumEstimate),
     (``HilbertPolya.DirectSpectrum.Direct.compact_from_projected,
      ``HilbertPolya.DirectSpectrum.Direct.compact_statement),
     (``HilbertPolya.DirectSpectrum.Direct.witness_from_projected,
      ``HilbertPolya.DirectSpectrum.Direct.witnessed)]
  for (root, head) in pairs do
    let some (.thmInfo thm) := env.find? root
      | throwError m!"missing root {root}"
    let .app fn arg := thm.value.consumeMData
      | throwError m!"unexpected proof form at {root}"
    unless fn.consumeMData == mkConst head &&
        arg.consumeMData == mkConst ``HilbertPolya.PrimeEstimate.projected_estimate do
      throwError m!"unexpected proof inputs at {root}"
    logInfo m!"Applied {root} exact application of {head} to PrimeEstimate.projected_estimate passed"

#hp_check_compact_applied_inputs

private theorem applied_pair_probe :
    IsHilbertPolyaCompact primeJacobiCompact ∧ (type_of% HilbertPolya.exists_hilbertPolyaCompact) :=
  ⟨compact_from_projected, witness_from_projected⟩

elab "#hp_check_compact_applied_routes" : command => do
  let env ← getEnv
  let fragments : List String :=
    ["weilCDResolvent", "weilCDHamiltonian", "CDIndex", "CDHilbert",
     "primeJacobiToCDUnitary", "cdMass", "cdResolvent", "cdHamiltonian"]
  let transfer : List Name :=
    [``HilbertPolya.DirectSpectrum.witnessed,
     ``HilbertPolya.DirectSpectrum.compact_statement,
     ``HilbertPolya.PrimeJacobi.primeJacobiToCDUnitary,
     ``HilbertPolya.weilCDResolvent]
  let applied : List Name :=
    [``HilbertPolya.DirectSpectrum.Direct.compact_from_projected,
     ``HilbertPolya.DirectSpectrum.Direct.witness_from_projected,
     ``HilbertPolya.DirectSpectrum.Direct.compact_statement,
     ``HilbertPolya.DirectSpectrum.Direct.witnessed,
     ``HilbertPolya.DirectSpectrum.Direct.action,
     ``HilbertPolya.DirectSpectrum.Direct.orders,
     ``HilbertPolya.DirectSpectrum.Coordinates.dimension,
     ``HilbertPolya.PrimeEstimate.projected_estimate,
     ``HilbertPolya.PrimeEstimate.estimate_of_comparison,
     ``UpperTheory.Comparison₂.Gz_eq,
     ``RHBridge.window]
  let common : List Name :=
    [``HilbertPolya.PrimeJacobi.primeJacobiCompact, ``HilbertPolya.PrimeEstimate.PrimeSumEstimate,
     ``HilbertPolya.IsHilbertPolyaCompact]
  let roots : List (Name × Bool) :=
    [(``HilbertPolya.DirectSpectrum.witnessed, true), (``applied_pair_probe, false)]
  for (root, old) in roots do
    let (seen, _, bad) := HilbertPolya.reachable env root
    let mut hits : Array Name := #[]
    let mut missing : Array Name := #[]
    for c in seen do
      if (env.find? c).isNone then missing := missing.push c
      let s := c.toString
      if fragments.any (fun f => (s.splitOn f).length > 1) then
        hits := hits.push c
    logInfo m!"AppliedCompact old={old} visited={seen.size} unresolved={missing.size} nonstandard={bad.size} CD={hits.size} sample={hits.toList.take 12}"
    unless missing.isEmpty do
      throwError m!"{root} unresolved names {missing.toList.take 10}"
    unless bad.isEmpty do
      throwError m!"{root} nonstandard dependencies {bad.toList.take 10}"
    if seen.contains ``HilbertPolya.exists_hilbertPolyaCompact then
      throwError m!"{root} reached the open declaration"
    let required := common ++ (if old then transfer else applied)
    for marker in required do
      unless seen.contains marker do
        throwError m!"{root} missing required marker {marker}"
    if old then
      if hits.isEmpty then throwError m!"{root} failed detection control"
      logInfo "Applied compact legacy control passed"
    else
      for marker in transfer do
        if seen.contains marker then
          throwError m!"{root} reached excluded marker {marker}"
      unless hits.isEmpty do
        throwError m!"{root} reached excluded route {hits.toList.take 12}"
      logInfo "Applied compact direct route check passed"

set_option maxHeartbeats 20000000 in
#hp_check_compact_applied_routes

end HilbertPolya.DirectSpectrum.Direct
