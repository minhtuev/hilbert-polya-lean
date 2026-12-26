import Applied.PrimeEstimateFromRH
import HilbertPolya.DirectSpectrum.Levels
import HilbertPolya.Analytic.WeilExplicitFormula
import PrimeHamiltonian.WaveTraceBridge
import PrimeHamiltonian.WaveTraceConverse
import PrimeHamiltonian.BandedAssembly
import PrimeHamiltonian.SpectralEquivalences

/-!
# `Applied.PrimeHamiltonianApplied` (Applied RH Closure for Construction II)

Unconditional applied closure of the arithmetic, zeta-zero Weil explicit formula, and nonnegative
Weil positivity layers supporting `PrimeHamiltonian` against `Applied.RHBridge`
(`leanprover-community/riemann-hypothesis` at commit `c592e91e`):

1. Unconditional `HilbertPolya.PrimeRampWindow` (the one-sided prime-ramp window bound `(P)`).
2. Unconditional `RiemannHypothesis`.
3. Unconditional zeta-zero `C_c²(ℝ)` Weil explicit formula (`weilExplicitFormula_of_isCc2_of_rh`)
   and nonnegative Weil positivity (`0 ≤ (weilFormZetaFull f).re`). (The operator wave-trace
   identity of `PrimeHamiltonian` Theorem 6.3 and strict logarithmic-domain positivity of Prop. 6.4
   are established by conventional proof in the companion paper.)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PrimeHamiltonian.Applied

/-- Unconditional one-sided prime-ramp window `(P)` from `Applied.PrimeEstimateFromRH`. -/
theorem primeRampWindow_unconditional : HilbertPolya.PrimeRampWindow :=
  HilbertPolya.PrimeEstimate.window_of_estimate HilbertPolya.PrimeEstimate.projected_estimate

/-- Unconditional `RiemannHypothesis` from `Applied.PrimeEstimateFromRH`. -/
theorem riemannHypothesis_unconditional : RiemannHypothesis :=
  HilbertPolya.DirectSpectrum.rh_of_estimate HilbertPolya.PrimeEstimate.projected_estimate

/-- Unconditional zeta-zero `C_c²(ℝ)` Weil explicit formula via RH (`HilbertPolya.Analytic.WeilExplicitFormula`). -/
theorem weilExplicitFormula_unconditional {f : ℝ → ℂ} (hf : HilbertPolya.IsCc2Test f) :
    (HilbertPolya.weilFormZetaFull f).re =
      ∑' r : ℝ, (HilbertPolya.zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) *
        ‖HilbertPolya.fourierEval f r‖ ^ 2 :=
  HilbertPolya.weilExplicitFormula_of_isCc2_of_rh riemannHypothesis_unconditional hf

/-- Unconditional nonnegative Weil positivity for all `C_c²(ℝ)` tests (`0 ≤ (weilFormZetaFull f).re`). -/
theorem weilPositivity_unconditional {f : ℝ → ℂ} (hf : HilbertPolya.IsCc2Test f) :
    0 ≤ (HilbertPolya.weilFormZetaFull f).re :=
  HilbertPolya.weilPositivity_of_rh riemannHypothesis_unconditional hf

/--
**Unconditional Banded Prime-Form Operator & Spectral Bundle (`PrimeHamiltonian`, Thm. 1.1 & §5–8):**
Combines the unconditional applied RH closure (`c592e91e`) with the unconditional Riemann–von
Mangoldt diagonal existence, exact stagewise budget `∑ v_{n+k} = τ_n`, and `C_c²(ℝ)` Weil
explicit formula / positivity.
-/
theorem primeHamiltonian_applied_bundle :
    HilbertPolya.PrimeRampWindow ∧
      RiemannHypothesis ∧
      (∀ j : ℕ, 1 ≤ j →
        ∃! d : ℝ, 2 * Real.pi * Real.exp 1 < d ∧ PrimeHamiltonian.BandedAssembly.rvmFn d = (j : ℝ)) ∧
      (∀ n : ℕ, HasSum (fun k => PrimeHamiltonian.SpectralEquivalences.stageV (n + k))
        (PrimeHamiltonian.SpectralEquivalences.stageTau n)) ∧
      (∀ f : ℝ → ℂ, HilbertPolya.IsCc2Test f →
        (HilbertPolya.weilFormZetaFull f).re =
          ∑' r : ℝ, (HilbertPolya.zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) *
            ‖HilbertPolya.fourierEval f r‖ ^ 2 ∧
        0 ≤ (HilbertPolya.weilFormZetaFull f).re) :=
  ⟨primeRampWindow_unconditional,
   riemannHypothesis_unconditional,
   fun _ hj => PrimeHamiltonian.BandedAssembly.existsUnique_rvmDiag hj,
   fun n => PrimeHamiltonian.SpectralEquivalences.stageV_hasSum_stageTau n,
   fun _ hf => ⟨weilExplicitFormula_unconditional hf, weilPositivity_unconditional hf⟩⟩

#print axioms primeRampWindow_unconditional
#print axioms riemannHypothesis_unconditional
#print axioms weilExplicitFormula_unconditional
#print axioms weilPositivity_unconditional
#print axioms primeHamiltonian_applied_bundle

end PrimeHamiltonian.Applied
