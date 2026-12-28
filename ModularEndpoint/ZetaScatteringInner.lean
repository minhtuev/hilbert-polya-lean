import ModularEndpoint.SpectralEndpoint
import ModularEndpoint.BlockDecoupling
import ModularEndpoint.DyadicPathAssembly
import ModularEndpoint.ModelSpaceBridge
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Concrete Zeta Scattering Function `Θ(q) = ξ(q)/ξ(1+q)` & Coupled Modular Endpoint Model (`ModularEndpoint`, §§1–3, 6)

This module upgrades the Construction III (`ModularEndpoint`, Hexagon `2612.07064v1`) formalization
with two concrete Mathlib-only bridges:

1. **Concrete Scattering Function `modularTheta q := modularXi q / modularXi (1 + q)` (§2):**
   Built directly from Mathlib's entire completed zeta function `completedRiemannZeta₀`:
   - `modularXi s := s * (s - 1) * completedRiemannZeta₀ s + 1` (equal to `2 ξ(s)` everywhere,
     entire, `modularXi (1 - s) = modularXi s`, `modularXi (star s) = star (modularXi s)`,
     `modularXi 0 = 1`, `modularXi 1 = 1`);
   - **Exact pole-cancellation / Eisenstein constant-term ratio (eq. (2.1)):**
     `modularTheta q = ((q - 1) / (q + 1)) * (completedRiemannZeta q / completedRiemannZeta (1 + q))`
     for `q ≠ 0, -1, 1`;
   - **Nonvanishing on `Re q ≥ 0`:** `modularXi (1 + q) ≠ 0` for all `0 ≤ q.re` (from
     `riemannZeta_ne_zero_of_one_le_re`), so `modularTheta` is holomorphic at every finite point
     of `Re q ≥ 0` (`differentiableAt_modularTheta_of_re_nonneg`);
   - **Exact unimodularity on the imaginary axis `Re q = 0` (Lemma 2.1):**
     `∀ y : ℝ, ‖modularTheta (y * Complex.I)‖ = 1` unconditionally from Mathlib alone;
   - **Exact critical-strip zero equivalence (§§2–3):**
     For `0 < q.re < 1`, `modularTheta q = 0 ↔ riemannZeta q = 0`, and in the scattering-strip
     coordinate `q = 1/2 - i z` (`|z.im| < 1/2`), `modularTheta (1/2 - i z) = 0 ↔ riemannZeta (1/2 - i z) = 0`.
2. **Coupled Single-Space Modular Endpoint Model (`CoupledModularEndpointModel`, Thm. 1.1 & Prop. 1.3):**
   Unlike the decoupled `AbstractModularModel` of `ModelSpaceBridge.lean`, a
   `CoupledModularEndpointModel K ι` equips a **single** Hilbert space `K` with a unitary
   equivalence `eigUnitary : K ≃ₗᵢ[ℂ] ZeroSpace ι` postulating the limiting diagonalization
   `dyadicRes n z → pullBackOp eigUnitary (diagOp ((λ_k - z)⁻¹))` on `K` (and carrying an
   abstract adjoint compression `initialOnK u hu` representing `Z_K(u)^*` with approximate null
   vectors on every finite-codimensional subspace; `initialOnK` is not coupled by an axiom to
   `dyadicRes 0`), and proves **directly on `K`**:
   - Exact commutation `defectOpOnK * R_inf z = R_inf z * defectOpOnK` for all `z ∈ resDomain`
     (via shared diagonalization through `eigUnitary`);
   - Self-adjointness `IsSelfAdjoint defectOpOnK`, `‖defectOpOnK‖ ≤ 1/2`, and
     `defectOpOnK = 0 ↔ ∀ k, (zeros k).re = 1/2`;
   - Essential-norm wall `e^{-u} ≤ ‖initialOnK u - (endpointOnK u + F)‖` against every
     `F ∈ closure {F | IsFiniteRankCLM F}` **directly on `K`**, and non-similarity on `K`;
   - Exact isometry of `e^{u/2} • endpointOnK u` on `K` whenever `defectOpOnK = 0`.
   - `nonempty_coupledModularEndpointModel` exhibits a concrete inhabitant on `ZeroSpace ℕ`,
     machine-verifying non-vacuity.

Note on scope: The interior contraction bound `|Θ(q)| ≤ 1` on `Re q > 0`, real-ray decay
`Θ(R) ~ √(2π / R)`, absence of a singular inner factor (Prop. 2.2), non-holomorphic Eisenstein
series on `PSL₂(ℤ)\ℍ`, the wave-space unfolding isometry `W`, Uetake's `-2A_c` equivalence,
concrete strip Hardy model spaces `K_Θ(I)`, derivation of `eigUnitary` / `res_limit_diag` from
the dyadic polar-transport construction, and the reproducing-kernel null sequence for `Z_K(u)^*`
remain paper-only in Hexagon `2612.07064v1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology
open scoped InnerProductSpace
open ModularEndpoint.EssentialWall
open ModularEndpoint.SpectralEndpoint
open ModularEndpoint.DyadicPathAssembly
open ModularEndpoint.ModelSpaceBridge

namespace ModularEndpoint.ZetaScatteringInner

section ConcreteZetaScatteringFunction

/-- Entire completed zeta function `modularXi s = s (s - 1) Λ₀(s) + 1` (`= 2 ξ(s)` everywhere),
defined directly from Mathlib's `completedRiemannZeta₀`. -/
noncomputable def modularXi (s : ℂ) : ℂ :=
  s * (s - 1) * completedRiemannZeta₀ s + 1

theorem differentiable_modularXi : Differentiable ℂ modularXi := by
  unfold modularXi
  exact ((differentiable_id.mul (differentiable_id.sub (differentiable_const 1))).mul
    differentiable_completedZeta₀).add (differentiable_const 1)

@[simp]
theorem modularXi_zero : modularXi 0 = 1 := by
  simp [modularXi]

@[simp]
theorem modularXi_one : modularXi 1 = 1 := by
  simp [modularXi]

/-- Functional equation `modularXi (1 - s) = modularXi s` for all `s : ℂ`. -/
theorem modularXi_one_sub (s : ℂ) : modularXi (1 - s) = modularXi s := by
  unfold modularXi
  rw [completedRiemannZeta₀_one_sub]
  ring

/-- Off the poles `s ≠ 0, 1`, `modularXi s = s (s - 1) completedRiemannZeta s`. -/
theorem modularXi_eq_mul_completedRiemannZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    modularXi s = s * (s - 1) * completedRiemannZeta s := by
  rw [modularXi, completedRiemannZeta_eq]
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp [hs0, h1s]
  ring

/-- Conjugation symmetry `modularXi (star s) = star (modularXi s)` for all `s : ℂ`. -/
theorem modularXi_conj (s : ℂ) : modularXi ((starRingEnd ℂ) s) = (starRingEnd ℂ) (modularXi s) := by
  by_cases hs0 : s = 0
  · subst hs0; simp [modularXi_zero]
  · by_cases hs1 : s = 1
    · subst hs1; simp [modularXi_one]
    · have hs0' : (starRingEnd ℂ) s ≠ 0 := by
        intro h; exact hs0 ((map_eq_zero (starRingEnd ℂ)).mp h)
      have hs1' : (starRingEnd ℂ) s ≠ 1 := by
        intro h
        have h' : (starRingEnd ℂ) ((starRingEnd ℂ) s) = (starRingEnd ℂ) 1 := congrArg (starRingEnd ℂ) h
        simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_one] at h'
        exact hs1 h'
      rw [modularXi_eq_mul_completedRiemannZeta hs0' hs1',
          modularXi_eq_mul_completedRiemannZeta hs0 hs1,
          completedRiemannZeta_conj]
      simp only [map_mul, map_sub, map_one]

/-- Nonvanishing of `modularXi s` on the closed right half-plane `1 ≤ s.re`. -/
theorem modularXi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : modularXi s ≠ 0 := by
  by_cases hs1 : s = 1
  · rw [hs1, modularXi_one]; exact one_ne_zero
  · have hs0 : s ≠ 0 := by
      intro h; rw [h, Complex.zero_re] at hs; linarith
    rw [modularXi_eq_mul_completedRiemannZeta hs0 hs1]
    have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs
    have hΓℝ : s.Gammaℝ ≠ 0 := by
      rw [Complex.Gammaℝ_def]
      refine mul_ne_zero ?_ ?_
      · rw [Ne, Complex.cpow_eq_zero_iff]
        intro h; exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp h.1)
      · exact Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hΛ : completedRiemannZeta s = s.Gammaℝ * riemannZeta s := by
      rw [riemannZeta_def_of_ne_zero hs0, mul_div_cancel₀ _ hΓℝ]
    rw [hΛ]
    exact mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (mul_ne_zero hΓℝ hζ)

/-- Concrete scattering function `Θ(q) = ξ(q) / ξ(1 + q)` (`ModularEndpoint`, eq. (2.4)). -/
noncomputable def modularTheta (q : ℂ) : ℂ :=
  modularXi q / modularXi (1 + q)

@[simp]
theorem modularTheta_zero : modularTheta 0 = 1 := by
  simp [modularTheta]

/-- Conjugation symmetry `Θ(conj q) = conj (Θ(q))`. -/
theorem modularTheta_conj (q : ℂ) :
    modularTheta ((starRingEnd ℂ) q) = (starRingEnd ℂ) (modularTheta q) := by
  unfold modularTheta
  have h1 : (1 : ℂ) + (starRingEnd ℂ) q = (starRingEnd ℂ) (1 + q) := by simp
  rw [h1, modularXi_conj, modularXi_conj, map_div₀]

/-- **Pole-Cancellation / Eisenstein Constant-Term Ratio (`ModularEndpoint`, eq. (2.1)):**
For `q ≠ 0, 1, -1`, `modularTheta q = ((q - 1) / (q + 1)) * (Λ(q) / Λ(1 + q))`. -/
theorem modularTheta_eq_blaschke_mul_completedRatio {q : ℂ}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1) :
    modularTheta q =
      ((q - 1) / (q + 1)) * (completedRiemannZeta q / completedRiemannZeta (1 + q)) := by
  have h1q0 : (1 : ℂ) + q ≠ 0 := by
    intro h; exact hqm1 (by linear_combination h)
  have h1q1 : (1 : ℂ) + q ≠ 1 := by
    intro h; exact hq0 (by linear_combination h)
  have hq1_add : q + 1 ≠ 0 := by rwa [add_comm]
  unfold modularTheta
  rw [modularXi_eq_mul_completedRiemannZeta hq0 hq1,
      modularXi_eq_mul_completedRiemannZeta h1q0 h1q1]
  have hsimp : (1 + q) - 1 = q := by ring
  rw [hsimp]
  field_simp [hq0, hq1_add, h1q0]
  ring

/-- **Holomorphy across every finite point of `Re q ≥ 0` (`ModularEndpoint`, Lemma 2.1):**
`modularTheta` is complex-differentiable at every `q : ℂ` with `0 ≤ q.re`. -/
theorem differentiableAt_modularTheta_of_re_nonneg {q : ℂ} (hq : 0 ≤ q.re) :
    DifferentiableAt ℂ modularTheta q := by
  have hden : modularXi (1 + q) ≠ 0 := by
    refine modularXi_ne_zero_of_one_le_re ?_
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hnum : DifferentiableAt ℂ modularXi q := differentiable_modularXi q
  have hshift : DifferentiableAt ℂ (fun z : ℂ => modularXi (1 + z)) q :=
    (differentiable_modularXi (1 + q)).comp q ((differentiableAt_const 1).add differentiableAt_id)
  exact hnum.div hshift hden

/-- **Exact Unimodularity on the Imaginary Axis `Re q = 0` (`ModularEndpoint`, Lemma 2.1):**
For every `y : ℝ`, `‖modularTheta (y * I)‖ = 1`, unconditionally from Mathlib alone! -/
theorem norm_modularTheta_on_imag_axis (y : ℝ) :
    ‖modularTheta ((y : ℂ) * Complex.I)‖ = 1 := by
  unfold modularTheta
  have hden_ne : modularXi (1 + (y : ℂ) * Complex.I) ≠ 0 := by
    refine modularXi_ne_zero_of_one_le_re ?_
    simp [Complex.add_re, Complex.mul_re]
  have hconj_arg : (starRingEnd ℂ) (1 + (y : ℂ) * Complex.I) = 1 - (y : ℂ) * Complex.I := by
    simp [sub_eq_add_neg]
  have hnum_eq : modularXi ((y : ℂ) * Complex.I) =
      (starRingEnd ℂ) (modularXi (1 + (y : ℂ) * Complex.I)) := by
    rw [← modularXi_one_sub, ← hconj_arg, modularXi_conj]
  rw [hnum_eq, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hden_ne)]

/-- Imaginary-axis conjugation symmetry `Θ(-i y) = conj (Θ(i y))`. -/
theorem modularTheta_imag_neg (y : ℝ) :
    modularTheta (-((y : ℂ) * Complex.I)) = (starRingEnd ℂ) (modularTheta ((y : ℂ) * Complex.I)) := by
  have h : -((y : ℂ) * Complex.I) = (starRingEnd ℂ) ((y : ℂ) * Complex.I) := by simp
  rw [h, modularTheta_conj]

/-- **Exact Critical-Strip Zero Equivalence (`ModularEndpoint`, §§2–3):**
For `0 < q.re < 1`, `modularTheta q = 0 ↔ riemannZeta q = 0`. -/
theorem modularTheta_eq_zero_iff_riemannZeta_eq_zero {q : ℂ}
    (hlo : 0 < q.re) (hhi : q.re < 1) :
    modularTheta q = 0 ↔ riemannZeta q = 0 := by
  have hq0 : q ≠ 0 := by intro h; rw [h, Complex.zero_re] at hlo; linarith
  have hq1 : q ≠ 1 := by intro h; rw [h, Complex.one_re] at hhi; linarith
  have hden : modularXi (1 + q) ≠ 0 := by
    refine modularXi_ne_zero_of_one_le_re ?_
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hΓℝ : q.Gammaℝ ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    refine mul_ne_zero ?_ ?_
    · rw [Ne, Complex.cpow_eq_zero_iff]
      intro h; exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp h.1)
    · exact Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hΛ : completedRiemannZeta q = q.Gammaℝ * riemannZeta q := by
    rw [riemannZeta_def_of_ne_zero hq0, mul_div_cancel₀ _ hΓℝ]
  unfold modularTheta
  rw [div_eq_zero_iff, or_iff_left hden, modularXi_eq_mul_completedRiemannZeta hq0 hq1, hΛ]
  have hpref : q * (q - 1) ≠ 0 := mul_ne_zero hq0 (sub_ne_zero.mpr hq1)
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · exact absurd h1 hpref
    · rcases mul_eq_zero.mp h2 with h3 | h4
      · exact absurd h3 hΓℝ
      · exact h4
  · intro h; simp [h]

/-- **Scattering-Strip Zero Equivalence (`q = 1/2 - i z`, `|z.im| < 1/2`):**
Inside the horizontal critical strip `|z.im| < 1/2`, `Θ(1/2 - i z) = 0 ↔ ζ(1/2 - i z) = 0`. -/
theorem modularTheta_strip_zero_iff {z : ℂ} (hz : |z.im| < 1 / 2) :
    modularTheta ((1 / 2 : ℂ) - Complex.I * z) = 0 ↔
      riemannZeta ((1 / 2 : ℂ) - Complex.I * z) = 0 := by
  have hre : ((1 / 2 : ℂ) - Complex.I * z).re = 1 / 2 + z.im := by
    simp [Complex.mul_re]
  rw [abs_lt] at hz
  exact modularTheta_eq_zero_iff_riemannZeta_eq_zero (by linarith) (by linarith)

end ConcreteZetaScatteringFunction

section CoupledModularEndpointModel

/-- Conjugate a bounded operator on `ZeroSpace ι` back to a Hilbert space `K` via a unitary
equivalence `U : K ≃ₗᵢ[ℂ] ZeroSpace ι`. -/
noncomputable def pullBackOp
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (U : K ≃ₗᵢ[ℂ] ZeroSpace ι) (A : ZeroSpace ι →L[ℂ] ZeroSpace ι) :
    K →L[ℂ] K :=
  (U.symm.toContinuousLinearEquiv : ZeroSpace ι →L[ℂ] K).comp
    (A.comp (U.toContinuousLinearEquiv : K →L[ℂ] ZeroSpace ι))

lemma pullBackOp_apply
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (U : K ≃ₗᵢ[ℂ] ZeroSpace ι) (A : ZeroSpace ι →L[ℂ] ZeroSpace ι) (x : K) :
    pullBackOp U A x = U.symm (A (U x)) := rfl

lemma pullBackOp_mul
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (U : K ≃ₗᵢ[ℂ] ZeroSpace ι) (A B : ZeroSpace ι →L[ℂ] ZeroSpace ι) :
    pullBackOp U A * pullBackOp U B = pullBackOp U (A * B) := by
  ext x
  simp [pullBackOp_apply]

lemma pullBackOp_norm
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (U : K ≃ₗᵢ[ℂ] ZeroSpace ι) (A : ZeroSpace ι →L[ℂ] ZeroSpace ι) :
    ‖pullBackOp U A‖ = ‖A‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
    rw [pullBackOp_apply, U.symm.norm_map]
    simpa [U.norm_map] using A.le_opNorm (U x)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (pullBackOp U A)) fun y => ?_
    have h1 := (pullBackOp U A).le_opNorm (U.symm y)
    rw [pullBackOp_apply, U.apply_symm_apply, U.symm.norm_map, U.symm.norm_map] at h1
    exact h1

lemma pullBackOp_isSelfAdjoint
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (U : K ≃ₗᵢ[ℂ] ZeroSpace ι) {A : ZeroSpace ι →L[ℂ] ZeroSpace ι}
    (hA : IsSelfAdjoint A) : IsSelfAdjoint (pullBackOp U A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hA ⊢
  intro x y
  change ⟪U.symm (A (U x)), y⟫_ℂ = ⟪x, U.symm (A (U y))⟫_ℂ
  calc
    ⟪U.symm (A (U x)), y⟫_ℂ
        = ⟪U (U.symm (A (U x))), U y⟫_ℂ := (U.inner_map_map _ _).symm
    _ = ⟪A (U x), U y⟫_ℂ := by rw [U.apply_symm_apply]
    _ = ⟪U x, A (U y)⟫_ℂ := hA (U x) (U y)
    _ = ⟪U.symm (U x), U.symm (A (U y))⟫_ℂ := (U.symm.inner_map_map _ _).symm
    _ = ⟪x, U.symm (A (U y))⟫_ℂ := by rw [U.symm_apply_apply]

lemma pullBackOp_eq_zero_iff
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (U : K ≃ₗᵢ[ℂ] ZeroSpace ι) (A : ZeroSpace ι →L[ℂ] ZeroSpace ι) :
    pullBackOp U A = 0 ↔ A = 0 := by
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro y
    have := congrArg (fun T : K →L[ℂ] K => U (T (U.symm y))) h
    simpa [pullBackOp_apply] using this
  · intro h; rw [h]; apply ContinuousLinearMap.ext; intro x; simp [pullBackOp_apply]

lemma pullBackOp_isBoundedBelow
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (U : K ≃ₗᵢ[ℂ] ZeroSpace ι) {A : ZeroSpace ι →L[ℂ] ZeroSpace ι} {c : ℝ}
    (hA : IsBoundedBelow A c) : IsBoundedBelow (pullBackOp U A) c := by
  intro x
  rw [pullBackOp_apply, U.symm.norm_map]
  simpa [U.norm_map] using hA (U x)

/--
A **coupled single-space modular endpoint model** (`ModularEndpoint`, Thm. 1.1, Cor. 1.2 & Prop. 1.3):
Unlike `AbstractModularModel`, all operators—the dyadic resolvent path `dyadicRes`, the initial
compression `initialOnK`, the defect operator `defectOpOnK`, and the damped endpoint semigroup
`endpointOnK`—live on the **same** Hilbert space `K`, coupled via an explicit unitary joint-eigenspace
equivalence `U : K ≃ₗᵢ[ℂ] ZeroSpace ι` that diagonalizes the limiting resolvent `R_inf z` into
`diagOp (fun k => (scatteringEig (zeros k) - z)⁻¹)`!
-/
structure CoupledModularEndpointModel
    (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ι : Type*) where
  resDomain : Set ℂ
  dyadicRes : ℕ → ℂ → (K →L[ℂ] K)
  stepConst : ℂ → ℝ
  commConst : ℂ → ℝ
  res_step : ∀ z ∈ resDomain, ∀ n : ℕ,
    ‖dyadicRes (n + 1) z - dyadicRes n z‖ ≤ stepConst z * (1 / 2 : ℝ) ^ (n + 1)
  res_ident : ∀ n : ℕ, ∀ z ∈ resDomain, ∀ w ∈ resDomain,
    dyadicRes n z - dyadicRes n w = (z - w) • (dyadicRes n z * dyadicRes n w)
  res_comm : ∀ z ∈ resDomain, ∀ n : ℕ,
    ‖star (dyadicRes n z) * dyadicRes n z - dyadicRes n z * star (dyadicRes n z)‖ ≤
      commConst z * (1 / 2 : ℝ) ^ n
  zeros : ι → ℂ
  zeros_strip : ∀ k : ι, 0 ≤ (zeros k).re ∧ (zeros k).re ≤ 1
  resBound : ℂ → ℝ
  resBound_nonneg : ∀ z ∈ resDomain, 0 ≤ resBound z
  res_eig_bound : ∀ z ∈ resDomain, ∀ k : ι, ‖(scatteringEig (zeros k) - z)⁻¹‖ ≤ resBound z
  /-- Unitary equivalence `U : K ≃ₗᵢ[ℂ] ZeroSpace ι` representing `K = ⊕_ρ K_ρ`. -/
  eigUnitary : K ≃ₗᵢ[ℂ] ZeroSpace ι
  /-- Coupling axiom: `dyadicRes n z` converges on `K` to the pullback of the exact scattering
  resolvent `(λ(ρ_k) - z)⁻¹` via `eigUnitary`. -/
  res_limit_diag : ∀ (z : ℂ) (hz : z ∈ resDomain),
    Tendsto (fun n => dyadicRes n z) atTop
      (nhds (pullBackOp eigUnitary
        (diagOp (fun k => (scatteringEig (zeros k) - z)⁻¹)
          (resBound z) (resBound_nonneg z hz) (res_eig_bound z hz))))
  /-- Initial non-normal adjoint compression (representing `Z_K(u)^*`) directly on `K` (`u > 0`).
  Note: `initialOnK` is an abstract operator on `K` with `HasNullVectorsOnFiniteCodim` and is not
  coupled by a separate structure axiom to `dyadicRes 0`. -/
  initialOnK : (u : ℝ) → 0 < u → (K →L[ℂ] K)
  initial_null_on_K : ∀ (u : ℝ) (hu : 0 < u), HasNullVectorsOnFiniteCodim (initialOnK u hu)

/-- The bounded self-adjoint off-critical defect operator `C_K` directly on `K`. -/
noncomputable def CoupledModularEndpointModel.defectOpOnK
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (M : CoupledModularEndpointModel K ι) : K →L[ℂ] K :=
  pullBackOp M.eigUnitary (defectOp M.zeros M.zeros_strip)

/-- The damped endpoint semigroup `T_K(u) = e^{-u/2} e^{i u N}` directly on `K`. -/
noncomputable def CoupledModularEndpointModel.endpointOnK
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (M : CoupledModularEndpointModel K ι) (u : ℝ) (hu : 0 ≤ u) : K →L[ℂ] K :=
  pullBackOp M.eigUnitary (endpointSemigroup M.zeros M.zeros_strip u hu)

/--
**Unified Coupled Modular Endpoint Theorem directly on `K` (`ModularEndpoint`, Thm. 1.1, Cor. 1.2 & Prop. 1.3):**
Every `CoupledModularEndpointModel K ι` satisfies, on the single Hilbert space `K`:
1. The dyadic resolvents `M.dyadicRes n z` converge in norm at rate `≤ M.stepConst z * 2^{-n}`
   to a normal resolvent `R_inf z` obeying the first resolvent identity;
2. `C_K := M.defectOpOnK` is self-adjoint, `‖C_K‖ ≤ 1/2`, **commutes exactly with `R_inf z`**
   (`C_K * R_inf z = R_inf z * C_K` for every `z ∈ M.resDomain`), and satisfies
   `C_K = 0 ↔ ∀ k, (M.zeros k).re = 1/2`;
3. For every `u > 0`, the essential-norm wall `e^{-u} ≤ ‖M.initialOnK u hu - (M.endpointOnK u + F)‖`
   holds against every `F ∈ closure {F : K →L[ℂ] K | IsFiniteRankCLM F}`, and `M.initialOnK u hu`
   is not boundedly similar on `K` to `M.endpointOnK u`;
4. Whenever `C_K = 0`, `e^{u/2} • M.endpointOnK u` is an exact isometry on `K` for all `u ≥ 0`.
-/
theorem coupled_modular_endpoint_theorem
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (M : CoupledModularEndpointModel K ι) :
    (∃ R_inf : ℂ → (K →L[ℂ] K),
      (∀ z ∈ M.resDomain, Tendsto (fun n => M.dyadicRes n z) atTop (nhds (R_inf z))) ∧
      (∀ z ∈ M.resDomain, ∀ n : ℕ, ‖M.dyadicRes n z - R_inf z‖ ≤ M.stepConst z * (1 / 2 : ℝ) ^ n) ∧
      (∀ z ∈ M.resDomain, ∀ w ∈ M.resDomain,
        R_inf z - R_inf w = (z - w) • (R_inf z * R_inf w)) ∧
      (∀ z ∈ M.resDomain, star (R_inf z) * R_inf z = R_inf z * star (R_inf z)) ∧
      (∀ z ∈ M.resDomain, M.defectOpOnK * R_inf z = R_inf z * M.defectOpOnK)) ∧
    (IsSelfAdjoint M.defectOpOnK ∧
      ‖M.defectOpOnK‖ ≤ (1 / 2 : ℝ) ∧
      (M.defectOpOnK = 0 ↔ ∀ k : ι, (M.zeros k).re = 1 / 2)) ∧
    (∀ (u : ℝ) (hu : 0 < u),
      (∀ F ∈ closure {F : K →L[ℂ] K | IsFiniteRankCLM F},
        Real.exp (-u) ≤ ‖M.initialOnK u hu - (M.endpointOnK u hu.le + F)‖) ∧
      ¬ ∃ B : K ≃L[ℂ] K,
        M.initialOnK u hu =
          (B : K →L[ℂ] K) * M.endpointOnK u hu.le * (B.symm : K →L[ℂ] K)) ∧
    (M.defectOpOnK = 0 →
      ∀ (u : ℝ) (hu : 0 ≤ u) (x : K),
        ‖(Real.exp (u / 2) : ℂ) • M.endpointOnK u hu x‖ = ‖x‖) := by
  obtain ⟨R_inf, hlim, herr, hres⟩ :=
    dyadic_resolvent_limit_and_identity M.resDomain M.dyadicRes M.stepConst M.res_step M.res_ident
  have hcomm_C : ∀ z ∈ M.resDomain, M.defectOpOnK * R_inf z = R_inf z * M.defectOpOnK := by
    intro z hz
    have hEq : R_inf z = pullBackOp M.eigUnitary
        (diagOp (fun k => (scatteringEig (M.zeros k) - z)⁻¹)
          (M.resBound z) (M.resBound_nonneg z hz) (M.res_eig_bound z hz)) :=
      tendsto_nhds_unique (hlim z hz) (M.res_limit_diag z hz)
    rw [hEq, CoupledModularEndpointModel.defectOpOnK, pullBackOp_mul, pullBackOp_mul]
    congr 1
    ext x k
    change (defectOp M.zeros M.zeros_strip
        (diagOp (fun k => (scatteringEig (M.zeros k) - z)⁻¹)
          (M.resBound z) (M.resBound_nonneg z hz) (M.res_eig_bound z hz) x)) k =
      (diagOp (fun k => (scatteringEig (M.zeros k) - z)⁻¹)
        (M.resBound z) (M.resBound_nonneg z hz) (M.res_eig_bound z hz)
        (defectOp M.zeros M.zeros_strip x)) k
    simp only [defectOp, diagOp_apply]
    ring
  have hC_sa : IsSelfAdjoint M.defectOpOnK :=
    pullBackOp_isSelfAdjoint M.eigUnitary (defectOp_isSelfAdjoint M.zeros M.zeros_strip)
  have hC_norm : ‖M.defectOpOnK‖ ≤ (1 / 2 : ℝ) := by
    rw [CoupledModularEndpointModel.defectOpOnK, pullBackOp_norm]
    exact defectOp_norm_le_half M.zeros M.zeros_strip
  have hC_iff : M.defectOpOnK = 0 ↔ ∀ k : ι, (M.zeros k).re = 1 / 2 := by
    rw [CoupledModularEndpointModel.defectOpOnK, pullBackOp_eq_zero_iff]
    exact defectOp_eq_zero_iff_critical_line M.zeros M.zeros_strip
  refine ⟨⟨R_inf, hlim, herr, hres, fun z hz =>
      norm_limit_isNormal_of_dyadic_commutator (fun n => M.dyadicRes n z) (R_inf z)
        (M.commConst z) (hlim z hz) (M.res_comm z hz), hcomm_C⟩,
    ⟨hC_sa, hC_norm, hC_iff⟩,
    fun u hu => modular_endpoint_wall_at_u u
      (pullBackOp_isBoundedBelow M.eigUnitary
        (endpointSemigroup_isBoundedBelow M.zeros M.zeros_strip u hu.le))
      (M.initial_null_on_K u hu),
    fun hC0 u hu x => ?_⟩
  have hcrit : ∀ k : ι, (M.zeros k).re = 1 / 2 := hC_iff.mp hC0
  change ‖(Real.exp (u / 2) : ℂ) • M.eigUnitary.symm
    (endpointSemigroup M.zeros M.zeros_strip u hu (M.eigUnitary x))‖ = ‖x‖
  rw [← map_smul, M.eigUnitary.symm.norm_map]
  simpa [M.eigUnitary.norm_map] using
    rescaled_endpointSemigroup_isometry_of_critical_line M.zeros M.zeros_strip hcrit u hu
      (M.eigUnitary x)

/-- Explicit non-vacuity witness showing `CoupledModularEndpointModel (ZeroSpace ℕ) ℕ` is
inhabited (constant critical-line diagonal resolvent on `{z | 1 ≤ |z.im|}` with `initialOnK = 0`). -/
theorem nonempty_coupledModularEndpointModel :
    Nonempty (CoupledModularEndpointModel (ZeroSpace ℕ) ℕ) := by
  let zeros : ℕ → ℂ := fun k => (1 / 2 : ℂ) + ((k : ℂ) + 1) * Complex.I
  have hstrip : ∀ k : ℕ, 0 ≤ (zeros k).re ∧ (zeros k).re ≤ 1 := by
    intro k
    have hre : (zeros k).re = 1 / 2 := by simp [zeros]
    rw [hre]
    norm_num
  have hscatt_im : ∀ k : ℕ, (scatteringEig (zeros k)).im = 0 := by
    intro k
    have hre : (zeros k).re = 1 / 2 := by simp [zeros]
    exact (scatteringEig_im_eq_zero_iff (zeros k)).mpr hre
  let dom : Set ℂ := {z : ℂ | 1 ≤ |z.im|}
  have hne_sub : ∀ z ∈ dom, ∀ k : ℕ, scatteringEig (zeros k) - z ≠ 0 := by
    intro z hz k h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, hscatt_im k, zero_sub, Complex.zero_im, neg_eq_zero] at him
    have hz' : 1 ≤ |z.im| := hz
    rw [him, abs_zero] at hz'
    norm_num at hz'
  have hbound : ∀ z ∈ dom, ∀ k : ℕ, ‖(scatteringEig (zeros k) - z)⁻¹‖ ≤ (1 : ℝ) := by
    intro z hz k
    rw [norm_inv]
    have him_ge : 1 ≤ ‖scatteringEig (zeros k) - z‖ := by
      calc
        (1 : ℝ) ≤ |z.im| := hz
        _ = |(scatteringEig (zeros k) - z).im| := by
            simp [Complex.sub_im, hscatt_im k]
        _ ≤ ‖scatteringEig (zeros k) - z‖ := Complex.abs_im_le_norm _
    exact inv_le_one_of_one_le₀ him_ge
  let resOp : ℂ → (ZeroSpace ℕ →L[ℂ] ZeroSpace ℕ) := fun z =>
    if hz : z ∈ dom then
      diagOp (fun k => (scatteringEig (zeros k) - z)⁻¹) 1 zero_le_one (hbound z hz)
    else 0
  have hres : ∀ z (hz : z ∈ dom), resOp z =
      diagOp (fun k => (scatteringEig (zeros k) - z)⁻¹) 1 zero_le_one (hbound z hz) := by
    intro z hz
    simp [resOp, hz]
  have hstar_diag : ∀ (d : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M) (hd : ∀ k, ‖d k‖ ≤ M),
      star (diagOp d M hM hd) =
        diagOp (fun k => (starRingEnd ℂ) (d k)) M hM (fun k => by
          simpa [Complex.norm_conj] using hd k) := by
    intro d M hM hd
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rw [lp.inner_eq_tsum (𝕜 := ℂ), lp.inner_eq_tsum (𝕜 := ℂ)]
    refine tsum_congr fun k => ?_
    simp only [diagOp_apply, RCLike.inner_apply, map_mul]
    ring
  have hzero_null : HasNullVectorsOnFiniteCodim (0 : ZeroSpace ℕ →L[ℂ] ZeroSpace ℕ) := by
    intro F hF ε hε
    have hker_ne : LinearMap.ker F.toLinearMap ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective F.toLinearMap := LinearMap.ker_eq_bot.mp hbot
      have : Module.Finite ℂ (LinearMap.range F.toLinearMap) := hF
      have hinj_r : Function.Injective F.toLinearMap.rangeRestrict := fun x y h =>
        hinj (congrArg Subtype.val h)
      have : Module.Finite ℂ (ZeroSpace ℕ) :=
        Module.Finite.of_injective F.toLinearMap.rangeRestrict hinj_r
      have hli : LinearIndependent ℂ (fun n : ℕ => lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ)) := by
        rw [linearIndependent_iff']
        intro s g hsum i hi
        have hcoord := congrArg (fun v : ZeroSpace ℕ => v i) hsum
        have hfin : (∑ n ∈ s, g n • lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ)) i =
            ∑ n ∈ s, g n * (lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ) i) := by
          clear hcoord hsum hi
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih,
              lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        rw [hfin] at hcoord
        have hsingle : ∑ n ∈ s, g n * (lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ) i) = g i := by
          rw [Finset.sum_eq_single i]
          · simp [lp.single_apply]
          · intro b _ hbi; simp [lp.single_apply, Ne.symm hbi]
          · intro hni; exact absurd hi hni
        rw [hsingle] at hcoord
        simpa using hcoord
      have hfin_nat : Finite ℕ := hli.finite
      exact not_finite ℕ
    obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    refine ⟨((‖v‖ : ℂ)⁻¹) • v, ?_, ?_, ?_⟩
    · change F (((‖v‖ : ℂ)⁻¹) • v) = 0
      rw [map_smul, show F v = 0 from hv_ker, smul_zero]
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnorm_pos,
        inv_mul_cancel₀ hnorm_pos.ne']
    · simpa using hε
  refine ⟨{
    resDomain := dom
    dyadicRes := fun _ z => resOp z
    stepConst := fun _ => 0
    commConst := fun _ => 0
    res_step := fun _ _ _ => by simp
    res_ident := fun _ z hz w hw => by
      rw [hres z hz, hres w hw]
      ext x k
      change ((scatteringEig (zeros k) - z)⁻¹ * x k) - ((scatteringEig (zeros k) - w)⁻¹ * x k) =
        (z - w) * ((scatteringEig (zeros k) - z)⁻¹ * ((scatteringEig (zeros k) - w)⁻¹ * x k))
      have h1 : scatteringEig (zeros k) - z ≠ 0 := hne_sub z hz k
      have h2 : scatteringEig (zeros k) - w ≠ 0 := hne_sub w hw k
      field_simp [h1, h2]
      ring
    res_comm := fun z hz _ => by
      rw [hres z hz]
      have hzero_comm :
          star (diagOp (fun k => (scatteringEig (zeros k) - z)⁻¹) 1 zero_le_one (hbound z hz)) *
            diagOp (fun k => (scatteringEig (zeros k) - z)⁻¹) 1 zero_le_one (hbound z hz) -
          diagOp (fun k => (scatteringEig (zeros k) - z)⁻¹) 1 zero_le_one (hbound z hz) *
            star (diagOp (fun k => (scatteringEig (zeros k) - z)⁻¹) 1 zero_le_one (hbound z hz)) = 0 := by
        rw [hstar_diag]
        ext x k
        change (starRingEnd ℂ) (scatteringEig (zeros k) - z)⁻¹ *
            ((scatteringEig (zeros k) - z)⁻¹ * x k) -
          (scatteringEig (zeros k) - z)⁻¹ *
            ((starRingEnd ℂ) (scatteringEig (zeros k) - z)⁻¹ * x k) = 0
        ring
      rw [hzero_comm, norm_zero]
      simp
    zeros := zeros
    zeros_strip := hstrip
    resBound := fun _ => 1
    resBound_nonneg := fun _ _ => zero_le_one
    res_eig_bound := hbound
    eigUnitary := LinearIsometryEquiv.refl ℂ (ZeroSpace ℕ)
    res_limit_diag := fun z hz => by
      have hEq : resOp z = pullBackOp (LinearIsometryEquiv.refl ℂ (ZeroSpace ℕ))
          (diagOp (fun k => (scatteringEig (zeros k) - z)⁻¹) 1 zero_le_one (hbound z hz)) := by
        rw [hres z hz]
        apply ContinuousLinearMap.ext
        intro x
        rfl
      rw [hEq]
      exact tendsto_const_nhds
    initialOnK := fun _ _ => 0
    initial_null_on_K := fun _ _ => hzero_null
  }⟩

end CoupledModularEndpointModel

#print axioms modularXi_one_sub
#print axioms modularXi_conj
#print axioms modularXi_ne_zero_of_one_le_re
#print axioms modularTheta_eq_blaschke_mul_completedRatio
#print axioms differentiableAt_modularTheta_of_re_nonneg
#print axioms norm_modularTheta_on_imag_axis
#print axioms modularTheta_eq_zero_iff_riemannZeta_eq_zero
#print axioms modularTheta_strip_zero_iff
#print axioms coupled_modular_endpoint_theorem
#print axioms nonempty_coupledModularEndpointModel

end ModularEndpoint.ZetaScatteringInner
