import Applied.PrimeEstimateFromRH
import HilbertPolya.DirectSpectrum.Levels
import HilbertPolya.Analytic.WeilExplicitFormula
import PrimeHamiltonian.WaveTraceBridge
import PrimeHamiltonian.WaveTraceConverse
import PrimeHamiltonian.BandedAssembly
import PrimeHamiltonian.SpectralEquivalences
import PrimeHamiltonian.ConcreteBandedOperator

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
4. `primeHamiltonian_concrete_stage_applied`: concrete assembled-seed, chiral anticommutation,
   cleared-denominator resolvent factorization `K (I + 1/4 R²) = R²`, and fail-safe tail
   compactness closure (`PrimeHamiltonian.ConcreteBandedOperator`) combined with `(P)` and RH.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped InnerProductSpace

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

/--
**Concrete Banded Stage & Fail-Safe Applied Closure (`PrimeHamiltonian`, Thm. 1.1 & §§4–5):**
For any `BandedStageSequence S`, unconditionally combines:
1. Self-adjointness, positivity, strict contraction (`‖X‖ < 1`), and all-power polynomial
   four-site confinement of `assembledSeed S`;
2. Self-adjointness, exact chiral anticommutation `Γ R + R Γ = 0`, and exact cleared-denominator
   resolvent factorization `K (I + 1/4 R²) = R²` of `bandedBoundedInv (assembledSeed S)` and
   `bandedK (assembledSeed S)`;
3. Compactness of any rational fail-safe tail difference `failSafeDiffOp s hdiff`;
4. Unconditional `(P)` and `RiemannHypothesis` (via `c592e91e`).
-/
theorem primeHamiltonian_concrete_stage_applied
    (S : PrimeHamiltonian.ConcreteBandedOperator.BandedStageSequence) :
    let X := PrimeHamiltonian.ConcreteBandedOperator.assembledSeed S
    let R := PrimeHamiltonian.ConcreteBandedOperator.bandedBoundedInv X
    IsSelfAdjoint X ∧
      (∀ u : PrimeHamiltonian.LimitOperator.HalfLine, 0 ≤ (⟪u, X u⟫_ℂ).re) ∧
      ‖X‖ < 1 ∧
      (∀ k i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
        ⟪PrimeHamiltonian.LimitOperator.stdBasis i,
          (X ^ k) (PrimeHamiltonian.LimitOperator.stdBasis j)⟫_ℂ = 0) ∧
      IsSelfAdjoint R ∧
      PrimeHamiltonian.ConcreteBandedOperator.chiralGamma * R +
        R * PrimeHamiltonian.ConcreteBandedOperator.chiralGamma = 0 ∧
      PrimeHamiltonian.ConcreteBandedOperator.bandedK X *
        (1 + (1 / 4 : ℂ) • (R * R)) = R * R ∧
      (∀ (s : ℕ → ℝ) (hdiff : ∀ j : ℕ,
          |s j - PrimeHamiltonian.ConcreteBandedOperator.rvmDiagSeq j| ≤ 1 / ((j : ℝ) + 1)),
        PrimeHamiltonian.ConcreteBandedOperator.failSafeDiffOp s hdiff ∈
          closure {F : PrimeHamiltonian.LimitOperator.HalfLine →L[ℂ]
              PrimeHamiltonian.LimitOperator.HalfLine |
            ModularEndpoint.EssentialWall.IsFiniteRankCLM F}) ∧
      HilbertPolya.PrimeRampWindow ∧
      RiemannHypothesis := by
  intro X R
  have hprop := PrimeHamiltonian.ConcreteBandedOperator.assembledSeed_properties S
  exact ⟨hprop.1, hprop.2.1, hprop.2.2.1, hprop.2.2.2,
    PrimeHamiltonian.ConcreteBandedOperator.bandedBoundedInv_isSelfAdjoint X,
    PrimeHamiltonian.ConcreteBandedOperator.chiralGamma_anticomm_bandedBoundedInv X,
    PrimeHamiltonian.ConcreteBandedOperator.assembledSeed_resolvent_factorization S,
    fun s hdiff => PrimeHamiltonian.ConcreteBandedOperator.failSafeDiffOp_compact s hdiff,
    primeRampWindow_unconditional,
    riemannHypothesis_unconditional⟩

#print axioms primeRampWindow_unconditional
#print axioms riemannHypothesis_unconditional
#print axioms weilExplicitFormula_unconditional
#print axioms weilPositivity_unconditional
#print axioms primeHamiltonian_applied_bundle
#print axioms primeHamiltonian_concrete_stage_applied

end PrimeHamiltonian.Applied
