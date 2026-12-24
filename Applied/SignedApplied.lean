import Applied.PrimeEstimateFromRH
import Audit.SignedAudit

/-!
# `Applied.SignedApplied`

Unconditional applied signed Hamiltonian theorem (`both_from_projected`, with `type_of%` conclusion match) and route-separation audit.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Classical InnerProductSpace
namespace HilbertPolya.DirectSpectrum.Direct
open PrimeJacobi PrimeEstimateResolvent

theorem both_from_projected :
    type_of% (HilbertPolya.DirectSpectrum.both_forms PrimeEstimate.projected_estimate) :=
  HilbertPolya.DirectSpectrum.Direct.both_forms PrimeEstimate.projected_estimate

#hp_natural HilbertPolya.PrimeJacobi.primeJacobiCompact
#hp_natural HilbertPolya.PrimeJacobi.primeJacobiHamiltonian
#hp_natural HilbertPolya.DirectSpectrum.Raw.raw_spectrum
#hp_natural HilbertPolya.DirectSpectrum.Direct.resolvent_pair
#print axioms HilbertPolya.DirectSpectrum.Direct.both_from_projected

open Lean Elab Command

elab "#hp_check_signed_applied_inputs" : command => do
  let env ← getEnv
  let some (.thmInfo earlier) := env.find? ``HilbertPolya.DirectSpectrum.both_forms
    | throwError "missing earlier signed conclusion"
  let some (.thmInfo applied) := env.find? ``HilbertPolya.DirectSpectrum.Direct.both_from_projected
    | throwError "missing applied signed result"
  let .forallE _ domain conclusion _ := earlier.type.consumeMData
    | throwError "expected one arithmetic premise"
  unless domain.consumeMData == mkConst ``HilbertPolya.PrimeEstimate.PrimeSumEstimate &&
      earlier.levelParams == applied.levelParams &&
      conclusion.consumeMData == applied.type.consumeMData do
    throwError "signed conclusion mismatch after removal of the estimate binder"
  logInfo "Applied exact signed conclusion check passed"
  let .app fn arg := applied.value.consumeMData
    | throwError "signed proof is not a single application"
  unless fn.consumeMData == mkConst ``HilbertPolya.DirectSpectrum.Direct.both_forms &&
      arg.consumeMData == mkConst ``HilbertPolya.PrimeEstimate.projected_estimate do
    throwError "unexpected signed proof inputs"
  logInfo "Applied exact application Direct.both_forms to PrimeEstimate.projected_estimate passed"

#hp_check_signed_applied_inputs

elab "#hp_check_signed_applied_routes" : command => do
  let env ← getEnv
  let oldNames : List Name :=
    [``HilbertPolya.DirectSpectrum.graph_signed,
     ``HilbertPolya.DirectSpectrum.unbounded_transfer,
     ``HilbertPolya.PrimeJacobi.primeJacobiToCDUnitary,
     ``HilbertPolya.weilCDResolvent,
     ``HilbertPolya.weilCDHamiltonian]
  let directNames : List Name :=
    [``HilbertPolya.DirectSpectrum.Direct.both_forms,
     ``HilbertPolya.DirectSpectrum.Direct.compact_with_raw_proof,
     ``HilbertPolya.DirectSpectrum.Direct.signed_hit,
     ``HilbertPolya.DirectSpectrum.Direct.signed_orders,
     ``HilbertPolya.DirectSpectrum.Direct.signed_inverse,
     ``HilbertPolya.DirectSpectrum.Direct.signed_fibre,
     ``HilbertPolya.DirectSpectrum.Direct.orders,
     ``HilbertPolya.DirectSpectrum.Coordinates.dimension,
     ``HilbertPolya.DirectSpectrum.Raw.InverseGraph.fibreEquiv,
     ``HilbertPolya.DirectSpectrum.Raw.raw_spectrum,
     ``HilbertPolya.DirectSpectrum.Raw.compact_properties,
     ``HilbertPolya.DirectSpectrum.Raw.inverse_identities]
  let arithmetic : List Name :=
    [``HilbertPolya.PrimeEstimate.projected_estimate,
     ``HilbertPolya.PrimeEstimate.estimate_of_comparison,
     ``UpperTheory.Comparison₂.Gz_eq,
     ``RHBridge.window]
  let fragments : List String :=
    ["weilCDResolvent", "weilCDHamiltonian", "CDIndex", "CDHilbert",
     "primeJacobiToCDUnitary", "cdMass", "cdResolvent", "cdHamiltonian"]
  let roots : List (Name × Bool) :=
    [(``HilbertPolya.DirectSpectrum.both_forms,true),
     (``HilbertPolya.DirectSpectrum.Direct.both_from_projected,false)]
  for (root, old) in roots do
    let (seen, _, bad) := HilbertPolya.reachable env root
    let mut hits : Array Name := #[]
    let mut missing : Array Name := #[]
    for c in seen do
      if (env.find? c).isNone then missing := missing.push c
      let s := c.toString
      if fragments.any (fun f => (s.splitOn f).length > 1) then
        hits := hits.push c
    logInfo m!"AppliedSigned {root} old={old} visited={seen.size} unresolved={missing.size} nonstandard={bad.size} CD={hits.size} sample={hits.toList.take 12}"
    unless missing.isEmpty do
      throwError m!"{root} unresolved names {missing.toList.take 10}"
    unless bad.isEmpty do
      throwError m!"{root} nonstandard dependencies {bad.toList.take 10}"
    if seen.contains ``HilbertPolya.exists_hilbertPolyaCompact then
      throwError m!"{root} reached the open declaration"
    let common : List Name :=
      [``HilbertPolya.PrimeJacobi.primeJacobiCompact, ``HilbertPolya.PrimeJacobi.primeJacobiHamiltonian,
       ``HilbertPolya.PrimeEstimate.PrimeSumEstimate, ``HilbertPolya.IsHilbertPolyaCompact,
       ``HilbertPolya.IsHilbertPolyaUnboundedStrip,
       ``HilbertPolya.PrimeEstimateResolvent.fullSpectrum, ``HilbertPolya.DirectSpectrum.ResolventPair]
    let required := common ++ (if old then oldNames else directNames ++ arithmetic)
    for marker in required do
      unless seen.contains marker do
        throwError m!"{root} missing required marker {marker}"
    let forbidden := if old then directNames else oldNames ++
      [``HilbertPolya.DirectSpectrum.both_forms, ``HilbertPolya.DirectSpectrum.same_signature]
    for marker in forbidden do
      if seen.contains marker then
        throwError m!"{root} reached excluded marker {marker}"
    if old then
      if seen.contains ``HilbertPolya.PrimeEstimate.projected_estimate then
        throwError m!"{root} control unexpectedly reached the applied estimate"
      if hits.isEmpty then throwError m!"{root} failed detection control"
    else
      unless hits.isEmpty do
        throwError m!"{root} reached excluded route {hits.toList.take 12}"
    logInfo m!"AppliedSigned {root} signed route check passed"

set_option maxHeartbeats 20000000 in
#hp_check_signed_applied_routes

end HilbertPolya.DirectSpectrum.Direct
