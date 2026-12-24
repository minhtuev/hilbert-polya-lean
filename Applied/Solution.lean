import Challenge
import Applied.CompactApplied

/-!
# `Applied.Solution`

Top-level applied solution proving the exact specification type of `Challenge.lean:77` via the direct coordinate route.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Solution

/-- Challenge.lean:77, proved by the direct coordinate route. `type_of%` makes
Lean check that this statement is literally the type of `HilbertPolya.exists_hilbertPolyaCompact`. -/
theorem exists_hilbertPolyaCompact : type_of% @HilbertPolya.exists_hilbertPolyaCompact :=
  HilbertPolya.DirectSpectrum.Direct.witness_from_projected

#hp_natural HilbertPolya.PrimeJacobi.primeJacobiCompact
#print axioms exists_hilbertPolyaCompact

end Solution
