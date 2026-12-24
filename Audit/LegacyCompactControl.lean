import HilbertPolya.DirectSpectrum.Data
import Audit.LegacyBridge

/-!
# `Audit.LegacyCompactControl`

Legacy transfer-route compact spectral proof (retained solely as a positive detection control for route-separation audits).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace HilbertPolya.DirectSpectrum
open PrimeJacobi

variable (h : PrimeEstimate.PrimeSumEstimate)

include h in
theorem compact_statement : IsHilbertPolyaCompact primeJacobiCompact :=
  isHilbertPolyaCompact_primeJacobiCompact_of_primeSumEstimate h (fun _ => exists_spectralDiagData h)

include h in
theorem witnessed :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (K : E →L[ℂ] E), IsHilbertPolyaCompact K :=
  ⟨primeJacobiSpace,inferInstance,inferInstance,inferInstance,primeJacobiCompact,compact_statement h⟩

#hp_natural HilbertPolya.PrimeJacobi.primeJacobiCompact
#print axioms compact_statement
#print axioms witnessed

end HilbertPolya.DirectSpectrum
