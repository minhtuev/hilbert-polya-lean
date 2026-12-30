import HilbertPolya.PrimeEstimate.PrimeRamp
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Doubled Hamiltonian, Paired Resolvent, Bohr Mean & Cross-Construction Bridge (`PrimeHamiltonian`, §§5–7)

This module formalizes the doubled-Hamiltonian algebra, paired resolvent identity, Bohr
oscillating-mean bound, and the direct bridge into `HilbertPolya.PrimeEstimate.PrimeRamp`
from *A Banded Prime-Form Hilbert–Pólya Operator as a Spectral Corollary of the Riemann Hypothesis*
(Sections 2, 5, 6, and 7):

1. **Doubled-Hamiltonian Diagonalization (§5.2):** With `H = [[0, A], [A, 0]]` and the
   constant involution `W = (1 / √2) [[I, I], [I, -I]]`, proves `W * W = 1` and
   `W * H * W = diag(A, -A)`.
2. **Paired Resolvent Identity (Lemma 6.1):**
   `(λ - z)⁻¹ + (-λ - z)⁻¹ = -2 z / (z² - λ²)` and on the imaginary axis `z = i s`,
   `(λ - i s)⁻¹ + (-λ - i s)⁻¹ = 2 i s / (s² + λ²)`.
3. **Bohr Oscillating-Exponential Mean Bound (Lemma 7.3 core):**
   For any real frequency `ω ≠ 0` and `T > 0`,
   `‖(1 / T) ∫_0^T exp(i ω t) dt‖ ≤ 2 / (T |ω|)`.
4. **Cross-Construction Prime-Ramp Bridge (§2 ↔ `HilbertPolya.PrimeEstimate.PrimeRamp`):**
   Proves that an eventual global one-sided prime bound
   (`∀ ε > 0, ∃ x₀ ≥ 1, ∀ x ≥ x₀, primeRampG x ≤ x ^ (1/2 + ε)`, sufficient for the paper's
   window hypothesis `(P)`) directly implies `HilbertPolya.PrimeRampWindow`, linking Construction II
   into the already machine-verified `HilbertPolya.PrimeEstimate` pipeline.
   (See `PrimeHamiltonian.BandedPrimeRealization.conditional_chain_from_window` for the direct
   chain starting from `PrimeRampWindow` itself.)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace PrimeHamiltonian.WaveTraceBridge

section DoubledHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Doubled off-diagonal Hamiltonian `H = [[0, A], [A, 0]]` on `E × E`. -/
def doubledH (A : E →L[ℂ] E) : (E × E) →L[ℂ] (E × E) :=
  (A.comp (ContinuousLinearMap.snd ℂ E E)).prod (A.comp (ContinuousLinearMap.fst ℂ E E))

/-- Block diagonal operator `diag(A, -A)` on `E × E`. -/
def signedDiag (A : E →L[ℂ] E) : (E × E) →L[ℂ] (E × E) :=
  (A.comp (ContinuousLinearMap.fst ℂ E E)).prod (-(A.comp (ContinuousLinearMap.snd ℂ E E)))

/-- Constant Hadamard involution `W = (1 / √2) [[I, I], [I, -I]]` on `E × E`. -/
noncomputable def hadamardW : (E × E) →L[ℂ] (E × E) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    ((ContinuousLinearMap.fst ℂ E E + ContinuousLinearMap.snd ℂ E E).prod
      (ContinuousLinearMap.fst ℂ E E - ContinuousLinearMap.snd ℂ E E))

lemma inv_sqrt_two_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
  exact_mod_cast (by
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ))

/-- `W² = I` on `E × E`. -/
theorem hadamardW_sq : (hadamardW : (E × E) →L[ℂ] (E × E)) * hadamardW = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (v.1 + v.2) + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (v.1 - v.2)) = v.1
    rw [← smul_add, smul_smul, inv_sqrt_two_mul_self]
    have h1 : (v.1 + v.2) + (v.1 - v.2) = (2 : ℂ) • v.1 := by rw [two_smul]; abel
    rw [h1, smul_smul]
    norm_num
  · change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (v.1 + v.2) - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (v.1 - v.2)) = v.2
    rw [← smul_sub, smul_smul, inv_sqrt_two_mul_self]
    have h2 : (v.1 + v.2) - (v.1 - v.2) = (2 : ℂ) • v.2 := by rw [two_smul]; abel
    rw [h2, smul_smul]
    norm_num

/-- **Doubled-Hamiltonian Diagonalization (`PrimeHamiltonian`, §5.2):** `W * H * W = diag(A, -A)`. -/
theorem hadamardW_conj_doubledH (A : E →L[ℂ] E) :
    hadamardW * doubledH A * hadamardW = signedDiag A := by
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (A ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (v.1 - v.2)) +
        A ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (v.1 + v.2))) = A v.1
    rw [map_smul, map_smul, ← smul_add, smul_smul, inv_sqrt_two_mul_self, ← map_add]
    have h1 : (v.1 - v.2) + (v.1 + v.2) = (2 : ℂ) • v.1 := by rw [two_smul]; abel
    rw [h1, map_smul, smul_smul]
    norm_num
  · change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (A ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (v.1 - v.2)) -
        A ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (v.1 + v.2))) = -A v.2
    rw [map_smul, map_smul, ← smul_sub, smul_smul, inv_sqrt_two_mul_self, ← map_sub]
    have h2 : (v.1 - v.2) - (v.1 + v.2) = -(2 : ℂ) • v.2 := by
      rw [neg_smul, two_smul]; abel
    rw [h2, map_smul, smul_smul]
    norm_num

end DoubledHamiltonian

section PairedResolvent

/--
**Paired Resolvent Identity (`PrimeHamiltonian`, Lemma 6.1):**
For `z ≠ λ` and `z ≠ -λ`, `(λ - z)⁻¹ + (-λ - z)⁻¹ = -2 z / (z² - λ²)`.
-/
theorem paired_resolvent_scalar (lam z : ℂ) (h1 : lam - z ≠ 0) (h2 : -lam - z ≠ 0) :
    (lam - z)⁻¹ + (-lam - z)⁻¹ = -(2 * z) / (z ^ 2 - lam ^ 2) := by
  have hsq : z ^ 2 - lam ^ 2 ≠ 0 := by
    have hfac : z ^ 2 - lam ^ 2 = (lam - z) * (-lam - z) := by ring
    rw [hfac]
    exact mul_ne_zero h1 h2
  field_simp [h1, h2, hsq]
  ring

/-- Imaginary-axis specialization `z = i s` (`s ∈ ℝ, s ≠ 0`):
`(λ - i s)⁻¹ + (-λ - i s)⁻¹ = 2 i s / (s² + λ²)`. -/
theorem paired_resolvent_imag_axis (lam s : ℝ) (hs : s ≠ 0) :
    ((lam : ℂ) - Complex.I * (s : ℂ))⁻¹ + (-(lam : ℂ) - Complex.I * (s : ℂ))⁻¹ =
      (2 * Complex.I * (s : ℂ)) / ((s : ℂ) ^ 2 + (lam : ℂ) ^ 2) := by
  have h1 : (lam : ℂ) - Complex.I * (s : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    exact hs him
  have h2 : -(lam : ℂ) - Complex.I * (s : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    exact hs him
  rw [paired_resolvent_scalar (lam : ℂ) (Complex.I * (s : ℂ)) h1 h2]
  have hI2 : (Complex.I * (s : ℂ)) ^ 2 - (lam : ℂ) ^ 2 = -((s : ℂ) ^ 2 + (lam : ℂ) ^ 2) := by
    rw [mul_pow, Complex.I_sq]; ring
  rw [hI2, neg_div_neg_eq]
  ring

end PairedResolvent

section BohrMean

/--
**Bohr Oscillating-Exponential Mean Bound (`PrimeHamiltonian`, Lemma 7.3 core):**
For any nonzero real frequency `ω ≠ 0` and any `T > 0`,
`‖(1 / T : ℂ) * ∫ t in (0 : ℝ)..T, exp(i ω t)‖ ≤ 2 / (T * |ω|)`.
-/
theorem bohr_oscillating_mean_bound {ω T : ℝ} (hω : ω ≠ 0) (hT : 0 < T) :
    ‖((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ ≤
      2 / (T * |ω|) := by
  have hIω : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  let F : ℝ → ℂ := fun t => (Complex.I * (ω : ℂ))⁻¹ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt F (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => Complex.I * (ω : ℂ) * (s : ℂ)) (Complex.I * (ω : ℂ)) t := by
      have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      simpa using hid.const_mul (Complex.I * (ω : ℂ))
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)))
        (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (Complex.I * (ω : ℂ))) t :=
      hlin.cexp
    have hmul := hexp.const_mul (Complex.I * (ω : ℂ))⁻¹
    have hsimp : (Complex.I * (ω : ℂ))⁻¹ *
        (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (Complex.I * (ω : ℂ))) =
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
      rw [← mul_assoc, mul_comm (Complex.I * (ω : ℂ))⁻¹, mul_assoc, inv_mul_cancel₀ hIω, mul_one]
    exact hmul.congr_deriv hsimp
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) volume 0 T := by
    apply Continuous.intervalIntegrable
    exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc]
  have hfac : F T - F 0 = (Complex.I * (ω : ℂ))⁻¹ * (Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)) - 1) := by
    simp only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    ring
  rw [hfac]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hT), norm_inv, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  have hsub_le : ‖Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)) - 1‖ ≤ 2 := by
    have hnorm_exp : ‖Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (Complex.I * (ω : ℂ) * (T : ℂ)).re = 0 := by
        simp [Complex.mul_re]
      rw [hre, Real.exp_zero]
    calc
      ‖Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)) - 1‖
          ≤ ‖Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [hnorm_exp, norm_one]
      _ = 2 := by norm_num
  have hpos_coef : 0 ≤ 1 / T * |ω|⁻¹ := by positivity
  calc
    1 / T * (|ω|⁻¹ * ‖Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)) - 1‖)
        = (1 / T * |ω|⁻¹) * ‖Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)) - 1‖ := by ring
    _ ≤ (1 / T * |ω|⁻¹) * 2 := mul_le_mul_of_nonneg_left hsub_le hpos_coef
    _ = 2 / (T * |ω|) := by ring

end BohrMean

section PrimeEstimateBridge

/--
**Cross-Construction Prime-Ramp Bridge (`PrimeHamiltonian` §2 ↔ `HilbertPolya.PrimeEstimate.PrimeRamp`):**
An eventual global one-sided prime-ramp bound
(`∀ ε > 0, ∃ x₀ ≥ 1, ∀ x ≥ x₀, primeRampG x ≤ x ^ (1/2 + ε)`, sufficient for the paper's
window hypothesis `(P)`) directly implies `HilbertPolya.PrimeRampWindow`.
-/
theorem primeRampWindow_of_one_sided_bound
    (hP : ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, 1 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → HilbertPolya.primeRampG x ≤ x ^ ((1 / 2 : ℝ) + ε)) :
    HilbertPolya.PrimeRampWindow := by
  refine ⟨1, zero_lt_one, fun ε hε _ Y₀ hY₀ => ?_⟩
  obtain ⟨x₀, _, hx₀⟩ := hP (9 * ε) (by linarith)
  refine ⟨max Y₀ x₀, le_max_left _ _, fun y hy _ => ?_⟩
  exact hx₀ y ((le_max_right Y₀ x₀).trans hy)

end PrimeEstimateBridge

#print axioms hadamardW_sq
#print axioms hadamardW_conj_doubledH
#print axioms paired_resolvent_scalar
#print axioms paired_resolvent_imag_axis
#print axioms bohr_oscillating_mean_bound
#print axioms primeRampWindow_of_one_sided_bound

end PrimeHamiltonian.WaveTraceBridge
