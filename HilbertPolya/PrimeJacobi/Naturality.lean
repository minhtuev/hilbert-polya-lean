import Lean

/-!
# `HilbertPolya.PrimeJacobi.Naturality`

Transitive dependency linter (`#hp_natural`, `#hp_natural_data`) verifying that operator definitions depend neither on zeta/L-function symbols nor on nonstandard axioms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Lean Elab Command

namespace HilbertPolya

/-- Forbidden constant name fragments rejected by `#hp_natural` (note `xiEntire` transitively references `completedRiemannZeta`). -/
def forbiddenFragments : List String :=
  ["riemannZeta", "RiemannZeta", "completedRiemannZeta", "riemannXi", "RiemannXi",
   "completedZeta", "CompletedZeta", "hardyZ", "hurwitzZeta", "HurwitzZeta",
   "LFunction", "LSeries", "riemannHypothesis", "RiemannHypothesis", "IsNontrivialZero", "zeroOrder"]

def isForbidden (n : Name) : Bool :=
  let s := n.toString
  forbiddenFragments.any fun f => (s.splitOn f).length > 1

/-- Lean's three standard foundational axioms; any other `.axiomInfo _` (or `sorryAx`) is rejected. -/
def standardAxioms : List Name :=
  [``propext, ``Quot.sound, ``Classical.choice]

/-- Return `true` if `n` is `sorryAx` or a non-standard axiom declaration. -/
def isBadAxiom (env : Environment) (n : Name) : Bool :=
  if n == ``sorryAx then
    true
  else
    match env.find? n with
    | some (.axiomInfo _) => !standardAxioms.contains n
    | _ => false

/-- Extra inductive/constructor/recursor constants linked to `ci` so constructor field types
(`structure` specifications) cannot be laundered past type-only traversals. -/
def extraInductiveNames (ci : ConstantInfo) : List Name :=
  match ci with
  | .inductInfo v => v.ctors ++ v.all
  | .ctorInfo v => [v.induct]
  | .recInfo v => v.all ++ v.rules.map (·.ctor)
  | _ => []

/-- Collect all constants reachable from `root` through types, values, constructors, and recursors,
recording both forbidden name hits and `sorryAx` / non-standard axiom hits. -/
def reachable (env : Environment) (root : Name) : NameSet × Array Name × Array Name := Id.run do
  let mut todo : Array Name := #[root]
  let mut seen : NameSet := {}
  let mut hits : Array Name := #[]
  let mut badAxioms : Array Name := #[]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if isForbidden c then hits := hits.push c
    if isBadAxiom env c then badAxioms := badAxioms.push c
    if let some ci := env.find? c then
      for d in ci.getUsedConstantsAsSet do
        unless seen.contains d do todo := todo.push d
      for d in extraInductiveNames ci do
        unless seen.contains d do todo := todo.push d
      if let .recInfo v := ci then
        for r in v.rules do
          for d in r.rhs.getUsedConstantsAsSet do
            unless seen.contains d do todo := todo.push d
  return (seen, hits, badAxioms)

elab "#hp_natural " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let (seen, hits, badAxioms) := reachable (← getEnv) n
  if hits.isEmpty && badAxioms.isEmpty then
    logInfo m!"{n}: no forbidden dependencies ({seen.size} constants checked)"
  else if !hits.isEmpty && !badAxioms.isEmpty then
    throwError m!"{n} is NOT natural: depends on forbidden constants {hits.toList.take 10} and non-standard axioms {badAxioms.toList.take 10}"
  else if !hits.isEmpty then
    throwError m!"{n} is NOT natural: depends on {hits.toList.take 10}"
  else
    throwError m!"{n} is NOT natural: depends on non-standard axioms {badAxioms.toList.take 10}"

/-- Collect all constants reachable from `root` through types (`ci.type`), inductive constructors
(`.inductInfo` / `.ctorInfo` / `.recInfo`), and non-`Prop` definition/opaque bodies
(`ci.value? (allowOpaque := true)`), skipping proof bodies whenever `ci` is `.thmInfo _` or
`← Meta.isProp ci.type`. Factor positivity proofs into `theorem`s so data and type definitions
remain cleanly separated from proof obligations. -/
def reachableData (root : Name) : MetaM (NameSet × Array Name × Array Name) := do
  let env ← getEnv
  let mut todo : Array Name := #[root]
  let mut seen : NameSet := {}
  let mut hits : Array Name := #[]
  let mut badAxioms : Array Name := #[]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if isForbidden c then hits := hits.push c
    if isBadAxiom env c then badAxioms := badAxioms.push c
    if let some ci := env.find? c then
      for d in ci.type.getUsedConstantsAsSet do
        unless seen.contains d do todo := todo.push d
      for d in extraInductiveNames ci do
        unless seen.contains d do todo := todo.push d
      if let .recInfo v := ci then
        for r in v.rules do
          for d in r.rhs.getUsedConstantsAsSet do
            unless seen.contains d do todo := todo.push d
      let isPropConst ← match ci with
        | .thmInfo _ => pure true
        | _ => Meta.isProp ci.type
      if !isPropConst then
        if let some v := ci.value? (allowOpaque := true) then
          for d in v.getUsedConstantsAsSet do
            unless seen.contains d do todo := todo.push d
  return (seen, hits, badAxioms)

elab "#hp_natural_data " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let (seen, hits, badAxioms) ← liftTermElabM (reachableData n)
  if hits.isEmpty && badAxioms.isEmpty then
    logInfo m!"{n}: no forbidden data/type dependencies ({seen.size} constants checked)"
  else if !hits.isEmpty && !badAxioms.isEmpty then
    throwError m!"{n} is NOT data-natural: depends on forbidden constants {hits.toList.take 10} and non-standard axioms {badAxioms.toList.take 10}"
  else if !hits.isEmpty then
    throwError m!"{n} is NOT data-natural: depends on {hits.toList.take 10}"
  else
    throwError m!"{n} is NOT data-natural: depends on non-standard axioms {badAxioms.toList.take 10}"

end HilbertPolya
