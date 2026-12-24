import Audit.LegacySignedControl
import HilbertPolya.DirectSpectrum.SignedTheorem

/-!
# `Audit.SignedAudit`

Route-separation and raw unconditional audit (`#hp_check_signed_routes`) for the direct signed Hamiltonian proof.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Lean Elab Command

namespace HilbertPolya.DirectSpectrum
open PrimeJacobi PrimeEstimateResolvent

theorem same_signature (h : PrimeEstimate.PrimeSumEstimate) :
    IsHilbertPolyaCompact primeJacobiCompact ∧
    ResolventPair primeJacobiHamiltonian primeJacobiCompact ∧
    IsHilbertPolyaUnboundedStrip primeJacobiHamiltonian ∧
    (∀ z, z ∈ fullSpectrum primeJacobiHamiltonian ↔ IsNontrivialZero (1/2 + z * Complex.I)) ∧
    (∀ z, z ∉ fullSpectrum primeJacobiHamiltonian →
      ∃ R : primeJacobiSpace →L[ℂ] primeJacobiSpace,
        ShiftInverse primeJacobiHamiltonian z R ∧ IsCompactOperator R) ∧
    (∃ R : primeJacobiSpace →L[ℂ] primeJacobiSpace,
      ShiftInverse primeJacobiHamiltonian Complex.I R ∧ IsCompactOperator R) :=
  Direct.both_forms h

elab "#hp_check_signed_routes" : command => do
  let env ← getEnv
  let some (.thmInfo original) := env.find? ``HilbertPolya.DirectSpectrum.both_forms
    | throwError "earlier signed theorem missing"
  let some (.thmInfo fresh) := env.find? ``HilbertPolya.DirectSpectrum.same_signature
    | throwError "direct signed theorem missing"
  unless original.type == fresh.type do
    throwError "signed conclusions disagree at the expression level"
  logInfo "exact signed type comparison passed"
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
  let fragments : List String :=
    ["weilCDResolvent", "weilCDHamiltonian", "CDIndex", "CDHilbert",
     "primeJacobiToCDUnitary", "cdMass", "cdResolvent", "cdHamiltonian"]
  let roots : List (Name × Bool) :=
    [(``HilbertPolya.DirectSpectrum.both_forms,true),
     (``HilbertPolya.DirectSpectrum.same_signature,false)]
  for (root, old) in roots do
    let (seen, _, bad) := HilbertPolya.reachable env root
    let mut hits : Array Name := #[]
    let mut missing : Array Name := #[]
    for c in seen do
      if (env.find? c).isNone then missing := missing.push c
      let s := c.toString
      if fragments.any (fun f => (s.splitOn f).length > 1) then
        hits := hits.push c
    logInfo m!"{root} old={old} visited={seen.size} unresolved={missing.size} nonstandard={bad.size} CD={hits.size} sample={hits.toList.take 12}"
    unless missing.isEmpty do
      throwError m!"{root} unresolved names {missing.toList.take 10}"
    unless bad.isEmpty do
      throwError m!"{root} nonstandard dependencies {bad.toList.take 10}"
    let common : List Name :=
      [``HilbertPolya.PrimeJacobi.primeJacobiCompact, ``HilbertPolya.PrimeJacobi.primeJacobiHamiltonian,
       ``HilbertPolya.PrimeEstimate.PrimeSumEstimate, ``HilbertPolya.IsHilbertPolyaCompact,
       ``HilbertPolya.IsHilbertPolyaUnboundedStrip,
       ``HilbertPolya.PrimeEstimateResolvent.fullSpectrum, ``HilbertPolya.DirectSpectrum.ResolventPair]
    let required := common ++ (if old then oldNames else directNames)
    for marker in required do
      unless seen.contains marker do
        throwError m!"{root} missing required marker {marker}"
    let forbidden := if old then directNames else oldNames
    for marker in forbidden do
      if seen.contains marker then
        throwError m!"{root} reached excluded marker {marker}"
    if old then
      if hits.isEmpty then throwError m!"{root} failed detection control"
    else
      unless hits.isEmpty do
        throwError m!"{root} reached excluded route {hits.toList.take 12}"
    logInfo m!"{root} signed route check passed"
  let rawRoots : List Name :=
    [``HilbertPolya.DirectSpectrum.Raw.raw_spectrum,
     ``HilbertPolya.DirectSpectrum.Raw.prime_pair,
     ``HilbertPolya.DirectSpectrum.Direct.resolvent_pair]
  for root in rawRoots do
    let (seen, taint, bad) := HilbertPolya.reachable env root
    unless taint.isEmpty && bad.isEmpty do
      throwError m!"{root} raw taint {taint.toList.take 8} nonstandard {bad.toList.take 8}"
    for c in seen do
      if (env.find? c).isNone then throwError m!"{root} unresolved {c}"
      let s := c.toString
      if (fragments ++ ["PrimeSumEstimate", "dataOfEstimate"]).any
          (fun f => (s.splitOn f).length > 1) then
        throwError m!"{root} unexpected comparison dependency {c}"
    logInfo m!"{root} raw check passed on {seen.size} names"

#hp_check_signed_routes
#hp_natural HilbertPolya.PrimeJacobi.primeJacobiCompact
#hp_natural HilbertPolya.PrimeJacobi.primeJacobiHamiltonian
#hp_natural HilbertPolya.DirectSpectrum.Raw.raw_spectrum
#hp_natural HilbertPolya.DirectSpectrum.Raw.prime_pair
#print axioms HilbertPolya.DirectSpectrum.both_forms
#print axioms HilbertPolya.DirectSpectrum.same_signature

end HilbertPolya.DirectSpectrum
