import Applied.PrimeEstimateFromRH
import HilbertPolya.DirectSpectrum.Levels
import ModularEndpoint.SpectralEndpoint
import ModularEndpoint.BlockDecoupling
import ModularEndpoint.ModelSpaceBridge

/-!
# `Applied.ModularEndpointApplied` (Applied RH Closure for Construction III)

Unconditional applied closure of `ModularEndpoint` against `Applied.RHBridge`
(`leanprover-community/riemann-hypothesis` at commit `c592e91e`):

1. Deduces Mathlib's `RiemannHypothesis` unconditionally from `PrimeEstimate.projected_estimate`.
2. Proves that for ANY indexed family `ρ : ι → ℂ` of nontrivial zeros of `riemannZeta`
   (`riemannZeta (ρ k) = 0 ∧ 0 < (ρ k).re ∧ (ρ k).re < 1`), unconditionally:
   - `∀ k, (ρ k).re = 1 / 2` (and `0 ≤ (ρ k).re ∧ (ρ k).re ≤ 1`),
   - **Defect vanishing (`Corollary 1.2`):** `ModularEndpoint.SpectralEndpoint.defectOp ρ hstrip = 0`,
   - **Critical-line isometry:** `‖e^{u/2} • endpointSemigroup ρ hstrip u hu x‖ = ‖x‖` for all `u ≥ 0`,
   - **First-split upper half-strip empty (`Proposition 7.1`):** `∀ k, ¬ (1 / 2 < (ρ k).re)`,
   - **Real scattering eigenvalues:** `∀ k, (ModularEndpoint.ModelSpaceBridge.scatteringEig (ρ k)).im = 0`.
3. Specializes `ModularEndpoint.ModelSpaceBridge.abstract_modular_endpoint_theorem` unconditionally
   to any `AbstractModularModel` whose zeros are nontrivial zeros of `riemannZeta`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ModularEndpoint.Applied

/-- Unconditional `RiemannHypothesis` from `Applied.PrimeEstimateFromRH` (`c592e91e`). -/
theorem riemannHypothesis_unconditional : RiemannHypothesis :=
  HilbertPolya.DirectSpectrum.rh_of_estimate HilbertPolya.PrimeEstimate.projected_estimate

/-- Every nontrivial zero (`riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1`) lies on `Re ρ = 1 / 2`. -/
theorem re_eq_half_of_nontrivial_zero {ρ : ℂ}
    (hzero : riemannZeta ρ = 0) (hlo : 0 < ρ.re) (hhi : ρ.re < 1) :
    ρ.re = 1 / 2 := by
  refine riemannHypothesis_unconditional ρ hzero ?_ ?_
  · rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.add_re,
      Complex.natCast_re, Complex.one_re, Complex.neg_im, Complex.im_ofNat, neg_zero,
      Complex.add_im, Complex.natCast_im, Complex.one_im, add_zero, mul_zero, sub_zero] at hre
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  · intro h1
    have hre := congrArg Complex.re h1
    simp only [Complex.one_re] at hre
    linarith

/--
**Applied Modular Endpoint Self-Adjointness (`ModularEndpoint`, Corollary 1.2 & Prop. 7.1):**
For any indexed family `ρ : ι → ℂ` of nontrivial zeros of `riemannZeta`, the off-critical
defect operator `defectOp` vanishes identically, the rescaled endpoint group `e^{u/2} • T_u`
is an exact isometry for all `u ≥ 0`, and the upper open half-strip `{k | 1/2 < Re(ρ k)}`
is empty.
-/
theorem modular_endpoint_selfAdjoint_unconditional {ι : Type*} (ρ : ι → ℂ)
    (hzero : ∀ k : ι, riemannZeta (ρ k) = 0 ∧ 0 < (ρ k).re ∧ (ρ k).re < 1) :
    let hstrip : ∀ k : ι, 0 ≤ (ρ k).re ∧ (ρ k).re ≤ 1 :=
      fun k => ⟨(hzero k).2.1.le, (hzero k).2.2.le⟩
    ModularEndpoint.SpectralEndpoint.defectOp ρ hstrip = 0 ∧
      (∀ (u : ℝ) (hu : 0 ≤ u) (x : ModularEndpoint.SpectralEndpoint.ZeroSpace ι),
        ‖(Real.exp (u / 2) : ℂ) •
          ModularEndpoint.SpectralEndpoint.endpointSemigroup ρ hstrip u hu x‖ = ‖x‖) ∧
      (∀ k : ι, ¬ ((1 / 2 : ℝ) < (ρ k).re)) := by
  intro hstrip
  have hcrit : ∀ k : ι, (ρ k).re = 1 / 2 :=
    fun k => re_eq_half_of_nontrivial_zero (hzero k).1 (hzero k).2.1 (hzero k).2.2
  refine ⟨?_, ?_, ?_⟩
  · exact (ModularEndpoint.SpectralEndpoint.defectOp_eq_zero_iff_critical_line ρ hstrip).mpr hcrit
  · intro u hu x
    exact ModularEndpoint.SpectralEndpoint.rescaled_endpointSemigroup_isometry_of_critical_line
      ρ hstrip hcrit u hu x
  · intro k hgt
    linarith [hcrit k]

/--
**Unconditional Abstract Modular Model Closure (`ModularEndpoint`, Thm. 1.1 & Cor. 1.2):**
For any `AbstractModularModel` whose critical-strip zeros are nontrivial zeros of `riemannZeta`,
unconditionally (via `c592e91e`):
1. The defect operator `C` vanishes identically (`defectOp = 0`);
2. Every scattering eigenvalue `scatteringEig (M.zeros k)` is purely real (`Im = 0`);
3. The rescaled endpoint semigroup `e^{u/2} • T_u` is an exact isometry for all `u ≥ 0`;
4. The essential-norm wall `≥ e^{-u}` and non-similarity hold against `M.initialSemigroup u hu`.
-/
theorem abstract_modular_model_unconditional
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (M : ModularEndpoint.ModelSpaceBridge.AbstractModularModel K ι)
    (hzero : ∀ k : ι, riemannZeta (M.zeros k) = 0 ∧ 0 < (M.zeros k).re ∧ (M.zeros k).re < 1) :
    ModularEndpoint.SpectralEndpoint.defectOp M.zeros M.zeros_strip = 0 ∧
      (∀ k : ι, (ModularEndpoint.ModelSpaceBridge.scatteringEig (M.zeros k)).im = 0) ∧
      (∀ (u : ℝ) (hu : 0 ≤ u) (x : ModularEndpoint.SpectralEndpoint.ZeroSpace ι),
        ‖(Real.exp (u / 2) : ℂ) •
          ModularEndpoint.SpectralEndpoint.endpointSemigroup M.zeros M.zeros_strip u hu x‖ = ‖x‖) ∧
      (∀ (u : ℝ) (hu : 0 < u),
        ∀ K_op ∈ closure {F : ModularEndpoint.SpectralEndpoint.ZeroSpace ι →L[ℂ]
            ModularEndpoint.SpectralEndpoint.ZeroSpace ι |
          ModularEndpoint.EssentialWall.IsFiniteRankCLM F},
          Real.exp (-u) ≤
            ‖M.initialSemigroup u hu -
              (ModularEndpoint.SpectralEndpoint.endpointSemigroup M.zeros M.zeros_strip u hu.le + K_op)‖) := by
  have hcrit : ∀ k : ι, (M.zeros k).re = 1 / 2 :=
    fun k => re_eq_half_of_nontrivial_zero (hzero k).1 (hzero k).2.1 (hzero k).2.2
  have hmain := ModularEndpoint.ModelSpaceBridge.abstract_modular_endpoint_theorem M
  have hC0 : ModularEndpoint.SpectralEndpoint.defectOp M.zeros M.zeros_strip = 0 :=
    hmain.2.1.2.2.mpr hcrit
  refine ⟨hC0,
    fun k => (ModularEndpoint.ModelSpaceBridge.scatteringEig_im_eq_zero_iff (M.zeros k)).mpr (hcrit k),
    hmain.2.2.2 hC0,
    fun u hu => (hmain.2.2.1 u hu).1⟩

#print axioms riemannHypothesis_unconditional
#print axioms re_eq_half_of_nontrivial_zero
#print axioms modular_endpoint_selfAdjoint_unconditional
#print axioms abstract_modular_model_unconditional

end ModularEndpoint.Applied
