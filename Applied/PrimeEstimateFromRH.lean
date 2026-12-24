import Applied.RHBridge
import HilbertPolya.PrimeEstimate.Assembly

/-!
# `Applied.PrimeEstimateFromRH`

Deduction of `PrimeEstimate.projected_estimate : PrimeSumEstimate` from `Applied.RHBridge`.

`projected_estimate` is the sole arithmetic input consumed by the CD-free direct applied modules
(`Applied.CompactApplied`, `Applied.SignedApplied`, `Applied.Solution`). The legacy Weil–CD
corollaries `joint_from_arithmetic` and `compact_from_arithmetic` are retained for comparison
and input verification in `Applied.CompactApplied`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace HilbertPolya.PrimeEstimate

theorem projected_estimate : PrimeSumEstimate :=
  estimate_of_comparison UpperTheory.Comparison₂.Gz_eq RHBridge.window

theorem joint_from_arithmetic :
    IsHilbertPolyaCompact weilCDResolvent ∧
    IsHilbertPolyaUnboundedStrip weilCDHamiltonian ∧
    (∀ x : CDHilbert weilFormZetaFull,
      weilCDHamiltonian
        ⟨weilCDHamiltonian ⟨weilCDResolvent x, cdResolvent_mem_cdHamiltonianDomain _ x⟩,
          cdHamiltonian_cdResolvent_mem_cdHamiltonianDomain _ x⟩ +
        ((1 / 4 : ℝ) : ℂ) • weilCDResolvent x = x) ∧
    (∀ f : ℝ → ℂ, IsCc2Test f → 0 ≤ (weilFormZetaFull f).re) :=
  joint_of_window (window_of_estimate projected_estimate)

theorem compact_from_arithmetic :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (K : E →L[ℂ] E), IsHilbertPolyaCompact K :=
  exists_hilbertPolyaCompact_of_primeSumEstimate projected_estimate

#hp_natural HilbertPolya.weilCDResolvent
#hp_natural HilbertPolya.weilCDHamiltonian
#print axioms projected_estimate
#print axioms joint_from_arithmetic
#print axioms compact_from_arithmetic

end HilbertPolya.PrimeEstimate
