import HilbertPolya.DirectSpectrum.CompactTheorem
import Audit.LegacyCompactControl

/-!
# `Audit.CompactAudit`

Route-separation audit (`#hp_check_compact_routes`) verifying that the direct compact proof has zero dependency on legacy Weil--CD transfer fragments.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Lean Elab Command

namespace HilbertPolya.DirectSpectrum

elab "#hp_check_compact_routes" : command => do
  let env ← getEnv
  let fragments : List String :=
    ["weilCDResolvent", "weilCDHamiltonian", "CDIndex", "CDHilbert",
     "primeJacobiToCDUnitary", "cdMass", "cdResolvent", "cdHamiltonian"]
  let viaBridge : List Name :=
    [``HilbertPolya.PrimeJacobi.primeJacobiToCDUnitary, ``HilbertPolya.weilCDResolvent]
  let viaCoordinates : List Name :=
    [``HilbertPolya.DirectSpectrum.Coordinates.compact,
     ``HilbertPolya.DirectSpectrum.Coordinates.selfAdjoint,
     ``HilbertPolya.DirectSpectrum.Coordinates.kernel,
     ``HilbertPolya.DirectSpectrum.Coordinates.eigen,
     ``HilbertPolya.DirectSpectrum.Coordinates.dimension,
     ``HilbertPolya.DirectSpectrum.Direct.action,
     ``HilbertPolya.DirectSpectrum.Direct.rank_node,
     ``HilbertPolya.DirectSpectrum.Direct.orders]
  let roots : List (Name × Bool) :=
    [(``HilbertPolya.DirectSpectrum.compact_statement, true),
     (``HilbertPolya.DirectSpectrum.witnessed, true),
     (``HilbertPolya.DirectSpectrum.Direct.compact_statement, false),
     (``HilbertPolya.DirectSpectrum.Direct.witnessed, false)]
  for (root, old) in roots do
    let (seen, _, bad) := HilbertPolya.reachable env root
    let mut hits : Array Name := #[]
    let mut missing : Array Name := #[]
    for c in seen do
      if (env.find? c).isNone then missing := missing.push c
      let s := c.toString
      if fragments.any (fun f => (s.splitOn f).length > 1) then
        hits := hits.push c
    logInfo m!"{root} old={old} visited={seen.size} unresolved={missing.size} nonstandard={bad.size} CD={hits.size} sample={hits.toList.take 20}"
    unless missing.isEmpty do
      throwError m!"{root} unresolved names {missing.toList.take 10}"
    unless bad.isEmpty do
      throwError m!"{root} nonstandard dependencies {bad.toList.take 10}"
    unless seen.contains ``HilbertPolya.PrimeJacobi.primeJacobiCompact do
      throwError m!"{root} missing primeJacobiCompact operator"
    let required := if old then viaBridge else viaCoordinates
    for marker in required do
      unless seen.contains marker do
        throwError m!"{root} missing expected marker {marker}"
    if old then
      if hits.isEmpty then throwError m!"{root} failed detection control"
    else
      unless hits.isEmpty do
        throwError m!"{root} reached excluded route {hits.toList.take 20}"
    logInfo m!"{root} route check passed"

#hp_check_compact_routes

#hp_natural HilbertPolya.PrimeJacobi.primeJacobiCompact
#print axioms HilbertPolya.DirectSpectrum.Direct.compact_statement
#print axioms HilbertPolya.DirectSpectrum.Direct.witnessed

end HilbertPolya.DirectSpectrum
