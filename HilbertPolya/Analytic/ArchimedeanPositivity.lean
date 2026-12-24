-- Verified locally on Lean v4.36.0 / Mathlib fc4f59e5 (zero sorries)
/-
ζ-free Constant-Weight Schur Bounds & Concrete Archimedean Positivity
(`HilbertPolya/Analytic/ArchimedeanPositivity.lean`).

Completely discharges the Schur-weight hypotheses (`q`, `hq`, `hq_meas`, `hrow`) of
`HilbertPolya/Analytic/FiniteLPositivity.lean` (`weilFormZeta_re_nonneg_of_archZeta_ge_schur`) via the
constant-weight `q ≡ 1` bound `constSchurBound`, and replaces the abstract archimedean lower
bound `harch` on real-valued diagonal `f` with explicit spectral-multiplier and Fourier
threshold-split hypotheses (`hlo`, `hhi`, `hdom`, `hint_k`, `hint_sq`, `hPlancherel`), with
zero `sorry`s and strict `#hp_natural` purity (zero imports or dependencies on `RiemannZeta`,
`LSeries`, `hardyZ`, or `RiemannHypothesis`).

Scope & Satisfiability Note:
- Every Lean proof in this file is kernel-verified and `sorry`-free, and is parametric over any
  nonnegative `Λ` (hence family-agnostic, not Euler-selective).
- For `archKernZeta`, `hlo` forces `c_lo ≤ ψ(1/4) - log π ≈ -5.372`. Consequently, the
  elementary uniform-`2L` low-band Cauchy–Schwarz bound `hdom` in
  `weilFormZeta_re_nonneg_of_even_threshold_split` (and its `_nonneg_` twin) is **unsatisfiable
  once a prime enters (`L ≥ (log 2)/2` and `M ≥ 2`)**, since `constSchurBoundZeta ≥ 2 log 2 / √2 ≈ 0.980`
  forces `2 * R * L / π > 1` and a negative RHS. In the sub-prime regime `2 * L < log 2`, the
  uniform-`2L` threshold split covers `L ≲ 0.015`. Engaging a prime in Lean requires replacing
  the uniform `2L` low-band bound with a band-limited / prolate concentration bound or a
  Löwner-type lower bound for `archKernZeta`, together with a proof of `hPlancherel` on `L²([-L, L])`.

1. **Constant-Weight (`q ≡ 1`) Prime-Sum Schur Bound**:
   - `constSchurBound`, `constSchurBoundZeta`:
     explicit finite sum `2 * ∑ n ∈ Finset.Icc 2 M, if log n ≤ 2 * L then Λ n / √n else 0`.
   - `constSchurBound_eq_zero_of_lt_half_log_two`, `constSchurBoundZeta_eq_zero_of_lt_half_log_two`:
     vanishes identically whenever `2 * L < Real.log 2`.
   - `weilForm_prime_sum_abs_le_constSchur`, `weilForm_re_nonneg_of_arch_ge_constSchur`,
     `weilFormZeta_re_nonneg_of_archZeta_ge_constSchur`:
     completely discharges `q`, `hq`, `hq_meas`, and `hrow` from `FiniteLPositivity.lean`.

2. **Direct Pole-Term & `archZeta` Positivity / Decomposition**:
   - `zetaPoleTerm_self_re`, `zetaPoleTerm_re_eq_of_even`, `zetaPoleTerm_re_nonneg_of_even`,
     `zetaPoleTerm_re_nonneg_of_nonneg_real`:
     exact real-part formulas and unconditional nonnegativity of `zetaPoleTerm f f` for even
     complex functions and for nonnegative real functions.
   - `archIntegral_self_re`, `archIntegral_re_nonneg_of_nonneg_kern`, `archZeta_self_re`,
     `archIntegral_le_archZeta_re_of_even`, `archIntegral_le_archZeta_re_of_nonneg_real`.

3. **Spectral-Multiplier Archimedean Lower Bounds & End-to-End Weil Positivity**:
   - `archSpectral`, `archSpectral_conj_symm`, `archSpectral_self_re`,
     `archSpectral_re_ge_of_multiplier_ge`, `weilForm_re_nonneg_of_spectral_arch_ge_constSchur`.
   - `archIntegral_re_ge_of_kern_ge`, `weilForm_re_nonneg_of_archIntegral_ge_constSchur`.

4. **Fourier Uncertainty-Principle Low-Frequency Split & Concrete `weilFormZeta` Positivity**:
   - `norm_poleEval_fourier_sq_le`:
     elementary Cauchy-Schwarz bound `‖poleEval f_ℂ (-r * I)‖^2 ≤ 2 * L * ∫_{[-L, L]} f^2`.
   - `archIntegral_re_ge_of_threshold_split`:
     splits any real kernel `kern` into low frequencies `[-R, R]` (`kern ≥ c_lo`) and high
     frequencies `|r| > R` (`kern ≥ c_hi`), yielding the explicit coercive lower bound
     `(c_hi - (c_hi - c_lo) * (2 * R * L / π)) * ∫_{[-L, L]} f^2 ≤ (archIntegral kern f_ℂ f_ℂ).re`.
   - `weilFormZeta_re_nonneg_of_even_threshold_split`,
     `weilFormZeta_re_nonneg_of_nonneg_threshold_split`:
     end-to-end positivity on `weilFormZeta` combining pole nonnegativity, threshold-split
     archimedean coercivity, and `constSchurBoundZeta`.

5. **Concrete Sub-Prime (`2 * L < Real.log 2`) Positivity Theorems**:
   - `weilFormZeta_re_nonneg_of_support_lt_half_log_two`,
     `weilFormZeta_re_nonneg_of_support_lt_half_log_two_of_even_archIntegral_nonneg`,
     `weilFormZeta_re_nonneg_of_support_lt_half_log_two_of_threshold_split`,
     `weilForm_re_nonneg_of_support_lt_half_log_two_of_nonneg_kern`.
-/
import HilbertPolya.Analytic.FiniteLPositivity

/-!
# `HilbertPolya.Analytic.ArchimedeanPositivity`

Positivity estimates for the archimedean contribution to the Weil functional.
-/

namespace HilbertPolya

open MeasureTheory
open scoped BigOperators

section ConstWeightSchur

/-- Explicit constant-weight (`q ≡ 1`) Schur prime-sum bound on `[-L, L]` for cutoff `M`:
only integers `n ∈ [2, M]` with `Real.log n ≤ 2 * L` can produce overlapping shifts on `[-L, L]`. -/
noncomputable def constSchurBound (Λ : ℕ → ℝ) (M : ℕ) (L : ℝ) : ℝ :=
  2 * ∑ n ∈ Finset.Icc 2 M,
    if Real.log (n : ℝ) ≤ 2 * L then Λ n / Real.sqrt (n : ℝ) else 0

/-- Specialization of `constSchurBound` to the von Mangoldt function. -/
noncomputable def constSchurBoundZeta (M : ℕ) (L : ℝ) : ℝ :=
  constSchurBound (fun n => ArithmeticFunction.vonMangoldt n) M L

/-- Equivalence between the `if`-gated and `Finset.filter` forms of `constSchurBound`. -/
theorem constSchurBound_eq_filter (Λ : ℕ → ℝ) (M : ℕ) (L : ℝ) :
    constSchurBound Λ M L =
      2 * ∑ n ∈ (Finset.Icc 2 M).filter (fun n : ℕ => Real.log (n : ℝ) ≤ 2 * L),
        Λ n / Real.sqrt (n : ℝ) := by
  unfold constSchurBound
  rw [Finset.sum_filter (s := Finset.Icc 2 M)]

/-- Nonnegativity of `constSchurBound` whenever `Λ` is nonnegative. -/
theorem constSchurBound_nonneg (Λ : ℕ → ℝ) (hΛ : ∀ n, 0 ≤ Λ n) (M : ℕ) (L : ℝ) :
    0 ≤ constSchurBound Λ M L := by
  unfold constSchurBound
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun n _ => ?_)
  split_ifs
  · exact div_nonneg (hΛ n) (Real.sqrt_nonneg _)
  · exact le_rfl

/-- Sub-prime vanishing of `constSchurBound`: when `2 * L < Real.log 2`, no `n ≥ 2` satisfies
`Real.log n ≤ 2 * L`, so `constSchurBound Λ M L = 0`. -/
theorem constSchurBound_eq_zero_of_lt_half_log_two (Λ : ℕ → ℝ) (M : ℕ) {L : ℝ}
    (hL : 2 * L < Real.log 2) :
    constSchurBound Λ M L = 0 := by
  unfold constSchurBound
  have hsum :
      (∑ n ∈ Finset.Icc 2 M,
        if Real.log (n : ℝ) ≤ 2 * L then Λ n / Real.sqrt (n : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
    have hnot : ¬ Real.log (n : ℝ) ≤ 2 * L := not_le.mpr (lt_of_lt_of_le hL hlog_ge)
    simp [hnot]
  rw [hsum, mul_zero]

/-- Sub-prime vanishing of `constSchurBoundZeta` for `2 * L < Real.log 2`. -/
theorem constSchurBoundZeta_eq_zero_of_lt_half_log_two (M : ℕ) {L : ℝ}
    (hL : 2 * L < Real.log 2) :
    constSchurBoundZeta M L = 0 :=
  constSchurBound_eq_zero_of_lt_half_log_two (fun n => ArithmeticFunction.vonMangoldt n) M hL

/-- Pointwise Schur row bound on `[-L, L]` for the constant weight `q ≡ 1`:
for `x ∈ [-L, L]`, either `x + log n ≤ L` or `-L ≤ x - log n` implies `log n ≤ 2 * L`. -/
theorem constSchurBound_row_le (Λ : ℕ → ℝ) (hΛ : ∀ n, 0 ≤ Λ n) (M : ℕ) (L : ℝ) :
    ∀ x ∈ Set.Icc (-L) L,
      (∑ n ∈ Finset.Icc 2 M, (Λ n / Real.sqrt (n : ℝ)) *
        (if x + Real.log (n : ℝ) ≤ L then (1 : ℝ) else 0)) +
      (∑ n ∈ Finset.Icc 2 M, (Λ n / Real.sqrt (n : ℝ)) *
        (if -L ≤ x - Real.log (n : ℝ) then (1 : ℝ) else 0)) ≤
      constSchurBound Λ M L * 1 := by
  intro x hx
  have h1 :
      (∑ n ∈ Finset.Icc 2 M, (Λ n / Real.sqrt (n : ℝ)) *
        (if x + Real.log (n : ℝ) ≤ L then (1 : ℝ) else 0)) ≤
      ∑ n ∈ Finset.Icc 2 M,
        if Real.log (n : ℝ) ≤ 2 * L then Λ n / Real.sqrt (n : ℝ) else 0 := by
    refine Finset.sum_le_sum fun n _ => ?_
    have hw : 0 ≤ Λ n / Real.sqrt (n : ℝ) := div_nonneg (hΛ n) (Real.sqrt_nonneg _)
    by_cases hcond : x + Real.log (n : ℝ) ≤ L
    · have hlog : Real.log (n : ℝ) ≤ 2 * L := by linarith [hx.1, hcond]
      simp [hcond, hlog]
    · simp only [hcond, ↓reduceIte, mul_zero]
      split_ifs
      · exact hw
      · exact le_rfl
  have h2 :
      (∑ n ∈ Finset.Icc 2 M, (Λ n / Real.sqrt (n : ℝ)) *
        (if -L ≤ x - Real.log (n : ℝ) then (1 : ℝ) else 0)) ≤
      ∑ n ∈ Finset.Icc 2 M,
        if Real.log (n : ℝ) ≤ 2 * L then Λ n / Real.sqrt (n : ℝ) else 0 := by
    refine Finset.sum_le_sum fun n _ => ?_
    have hw : 0 ≤ Λ n / Real.sqrt (n : ℝ) := div_nonneg (hΛ n) (Real.sqrt_nonneg _)
    by_cases hcond : -L ≤ x - Real.log (n : ℝ)
    · have hlog : Real.log (n : ℝ) ≤ 2 * L := by linarith [hx.2, hcond]
      simp [hcond, hlog]
    · simp only [hcond, ↓reduceIte, mul_zero]
      split_ifs
      · exact hw
      · exact le_rfl
  unfold constSchurBound
  linarith

/-- Explicit constant-weight prime-sum bound on `HilbertPolya.weilForm` with ZERO `q`/`hrow`
hypotheses: instantiates `weilForm_prime_sum_abs_le_schur` with `q ≡ 1` and `constSchurBound`. -/
theorem weilForm_prime_sum_abs_le_constSchur (Λ : ℕ → ℝ) (hΛ : ∀ n, 0 ≤ Λ n)
    (arch : (ℝ → ℂ) → (ℝ → ℂ) → ℂ) (M : ℕ) (L : ℝ)
    (f : ℝ → ℝ) (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) L)))
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-L) L) volume) :
    |(arch (fun x => (f x : ℂ)) (fun x => (f x : ℂ)) -
        weilForm Λ arch M (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re| ≤
      constSchurBound Λ M L * ∫ x in Set.Icc (-L) L, (f x) ^ 2 :=
  weilForm_prime_sum_abs_le_schur Λ hΛ arch M L
    (fun _ => (1 : ℝ)) (fun _ => zero_lt_one) aestronglyMeasurable_const
    (constSchurBound_row_le Λ hΛ M L) f hsupp hf_meas hf_sq

/-- Explicit constant-weight positivity criterion on `HilbertPolya.weilForm` with ZERO `q`/`hrow`
hypotheses. -/
theorem weilForm_re_nonneg_of_arch_ge_constSchur (Λ : ℕ → ℝ) (hΛ : ∀ n, 0 ≤ Λ n)
    (arch : (ℝ → ℂ) → (ℝ → ℂ) → ℂ) (M : ℕ) (L : ℝ)
    (f : ℝ → ℝ) (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) L)))
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-L) L) volume)
    (harch : constSchurBound Λ M L * ∫ x in Set.Icc (-L) L, (f x) ^ 2 ≤
      (arch (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re) :
    0 ≤ (weilForm Λ arch M (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re :=
  weilForm_re_nonneg_of_arch_ge_schur Λ hΛ arch M L
    (fun _ => (1 : ℝ)) (fun _ => zero_lt_one) aestronglyMeasurable_const
    (constSchurBound_row_le Λ hΛ M L) f hsupp hf_meas hf_sq harch

/-- Explicit RH-free constant-weight positivity criterion on `HilbertPolya.weilFormZeta`:
requires ONLY `constSchurBoundZeta M L * ∫ x in Set.Icc (-L) L, (f x) ^ 2 ≤ (archZeta f_ℂ f_ℂ).re`. -/
theorem weilFormZeta_re_nonneg_of_archZeta_ge_constSchur (M : ℕ) (L : ℝ)
    (f : ℝ → ℝ) (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) L)))
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-L) L) volume)
    (harch : constSchurBoundZeta M L * ∫ x in Set.Icc (-L) L, (f x) ^ 2 ≤
      (archZeta (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re) :
    0 ≤ (weilFormZeta M (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re :=
  weilForm_re_nonneg_of_arch_ge_constSchur
    (fun n => ArithmeticFunction.vonMangoldt n)
    (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
    archZeta M L f hsupp hf_meas hf_sq harch

end ConstWeightSchur

section PoleAndArchZeta

/-- Exact real part of the diagonal `s = 0, 1` simple-pole term `zetaPoleTerm f f`:
`(zetaPoleTerm f f).re = 2 * (poleEval f (1 / 2) * star (poleEval f (-1 / 2))).re`. -/
theorem zetaPoleTerm_self_re (f : ℝ → ℂ) :
    (zetaPoleTerm f f).re =
      2 * (poleEval f (1 / 2) * star (poleEval f (-1 / 2))).re := by
  unfold zetaPoleTerm
  rw [Complex.add_re]
  have hconj :
      poleEval f (-1 / 2) * star (poleEval f (1 / 2)) =
        star (poleEval f (1 / 2) * star (poleEval f (-1 / 2))) := by
    simp [mul_comm]
  rw [hconj, Complex.star_def, Complex.conj_re]
  ring

/-- For an even function `f (-u) = f u`, the bilateral Laplace/Fourier evaluation satisfies
`poleEval f (-s) = poleEval f s`. -/
theorem poleEval_neg_of_even (f : ℝ → ℂ) (heven : ∀ u, f (-u) = f u) (s : ℂ) :
    poleEval f (-s) = poleEval f s := by
  unfold poleEval
  rw [← integral_neg_eq_self (fun u : ℝ => f u * Complex.exp (-s * (u : ℂ)))]
  congr 1 with u
  rw [heven u]
  simp

/-- For an even function `f (-u) = f u`, the diagonal `s = 0, 1` pole term equals
`2 * ‖poleEval f (1 / 2)‖ ^ 2`. -/
theorem zetaPoleTerm_re_eq_of_even (f : ℝ → ℂ) (heven : ∀ u, f (-u) = f u) :
    (zetaPoleTerm f f).re = 2 * ‖poleEval f (1 / 2)‖ ^ 2 := by
  rw [zetaPoleTerm_self_re]
  have hneg : poleEval f (-1 / 2) = poleEval f (1 / 2) := by
    have h := poleEval_neg_of_even f heven (1 / 2)
    simpa [neg_div] using h
  rw [hneg, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Unconditional nonnegativity of `(zetaPoleTerm f f).re` for any even `f : ℝ → ℂ`. -/
theorem zetaPoleTerm_re_nonneg_of_even (f : ℝ → ℂ) (heven : ∀ u, f (-u) = f u) :
    0 ≤ (zetaPoleTerm f f).re := by
  rw [zetaPoleTerm_re_eq_of_even f heven]
  positivity

/-- Real-valued bilateral Laplace identity for `f : ℝ → ℝ` at a real parameter `a : ℝ`. -/
theorem poleEval_ofReal_ofReal (f : ℝ → ℝ) (a : ℝ) :
    poleEval (fun x => (f x : ℂ)) (a : ℂ) =
      ((∫ u : ℝ, f u * Real.exp (a * u) : ℝ) : ℂ) := by
  unfold poleEval
  have hfun :
      (fun u : ℝ => (f u : ℂ) * Complex.exp ((a : ℂ) * (u : ℂ))) =
        fun u : ℝ => ((f u * Real.exp (a * u) : ℝ) : ℂ) := by
    funext u
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  rw [hfun]
  exact integral_ofReal

/-- Unconditional nonnegativity of `(zetaPoleTerm f_ℂ f_ℂ).re` for any nonnegative real
function `f : ℝ → ℝ` (no evenness required). -/
theorem zetaPoleTerm_re_nonneg_of_nonneg_real (f : ℝ → ℝ) (hf : ∀ u, 0 ≤ f u) :
    0 ≤ (zetaPoleTerm (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re := by
  rw [zetaPoleTerm_self_re]
  have hpos :
      poleEval (fun x => (f x : ℂ)) (1 / 2) =
        ((∫ u : ℝ, f u * Real.exp ((1 / 2 : ℝ) * u) : ℝ) : ℂ) := by
    simpa using poleEval_ofReal_ofReal f (1 / 2 : ℝ)
  have hneg :
      poleEval (fun x => (f x : ℂ)) (-1 / 2) =
        ((∫ u : ℝ, f u * Real.exp ((-1 / 2 : ℝ) * u) : ℝ) : ℂ) := by
    simpa using poleEval_ofReal_ofReal f (-1 / 2 : ℝ)
  rw [hpos, hneg, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  refine mul_nonneg (by norm_num) (mul_nonneg ?_ ?_)
  · exact integral_nonneg fun u => mul_nonneg (hf u) (Real.exp_nonneg _)
  · exact integral_nonneg fun u => mul_nonneg (hf u) (Real.exp_nonneg _)

/-- Exact real-part spectral identity for the diagonal archimedean integral `archIntegral kern f f`. -/
theorem archIntegral_self_re (kern : ℝ → ℝ) (f : ℝ → ℂ) :
    (archIntegral kern f f).re =
      (1 / (2 * Real.pi)) *
        ∫ r : ℝ, kern r * ‖poleEval f (-(r : ℂ) * Complex.I)‖ ^ 2 := by
  unfold archIntegral
  have hfun :
      (fun r : ℝ =>
        (kern r : ℂ) *
          (poleEval f (-(r : ℂ) * Complex.I) * star (poleEval f (-(r : ℂ) * Complex.I)))) =
      fun r : ℝ => ((kern r * ‖poleEval f (-(r : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
    funext r
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  rw [hfun]
  have hofReal :
      (∫ r : ℝ, ((kern r * ‖poleEval f (-(r : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)) =
        ((∫ r : ℝ, kern r * ‖poleEval f (-(r : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) :=
    integral_ofReal
  rw [hofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Unconditional nonnegativity of `(archIntegral kern f f).re` for any nonnegative kernel
`0 ≤ kern r`. -/
theorem archIntegral_re_nonneg_of_nonneg_kern (kern : ℝ → ℝ) (hkern : ∀ r, 0 ≤ kern r)
    (f : ℝ → ℂ) :
    0 ≤ (archIntegral kern f f).re := by
  rw [archIntegral_self_re]
  refine mul_nonneg (by positivity) (integral_nonneg fun r => ?_)
  exact mul_nonneg (hkern r) (sq_nonneg _)

/-- Exact real-part decomposition of `archZeta f f` into its pole term plus its spectral
archimedean integral. -/
theorem archZeta_self_re (f : ℝ → ℂ) :
    (archZeta f f).re =
      (zetaPoleTerm f f).re +
        (1 / (2 * Real.pi)) *
          ∫ r : ℝ, archKernZeta r * ‖poleEval f (-(r : ℂ) * Complex.I)‖ ^ 2 := by
  unfold archZeta
  rw [Complex.add_re, archIntegral_self_re]

/-- For any even `f : ℝ → ℂ`, the `s = 0, 1` pole contribution is nonnegative, so `archZeta`
dominates `archIntegral archKernZeta`. -/
theorem archIntegral_le_archZeta_re_of_even (f : ℝ → ℂ) (heven : ∀ u, f (-u) = f u) :
    (archIntegral archKernZeta f f).re ≤ (archZeta f f).re := by
  unfold archZeta
  rw [Complex.add_re]
  linarith [zetaPoleTerm_re_nonneg_of_even f heven]

/-- For any nonnegative real `f : ℝ → ℝ`, the `s = 0, 1` pole contribution is nonnegative, so
`archZeta` dominates `archIntegral archKernZeta`. -/
theorem archIntegral_le_archZeta_re_of_nonneg_real (f : ℝ → ℝ) (hf : ∀ u, 0 ≤ f u) :
    (archIntegral archKernZeta (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re ≤
      (archZeta (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re := by
  unfold archZeta
  rw [Complex.add_re]
  linarith [zetaPoleTerm_re_nonneg_of_nonneg_real f hf]

end PoleAndArchZeta

section SpectralArchimedean

/-- General Plancherel/Fourier spectral-multiplier archimedean form:
`archSpectral w fHat f g = ∫ r : ℝ, (w r : ℂ) * (fHat f r * star (fHat g r))`. -/
noncomputable def archSpectral (w : ℝ → ℝ) (fHat : (ℝ → ℂ) → ℝ → ℂ) (f g : ℝ → ℂ) : ℂ :=
  ∫ r : ℝ, (w r : ℂ) * (fHat f r * star (fHat g r))

/-- Hermitian symmetry of `archSpectral w fHat` for any real multiplier `w : ℝ → ℝ`. -/
theorem archSpectral_conj_symm (w : ℝ → ℝ) (fHat : (ℝ → ℂ) → ℝ → ℂ) (f g : ℝ → ℂ) :
    star (archSpectral w fHat f g) = archSpectral w fHat g f := by
  unfold archSpectral
  rw [Complex.star_def, ← integral_conj]
  congr 1 with r
  simp only [map_mul, Complex.conj_ofReal, ← Complex.star_def, star_star]
  ring

/-- Exact diagonal real-part identity for `archSpectral w fHat f f`. -/
theorem archSpectral_self_re (w : ℝ → ℝ) (fHat : (ℝ → ℂ) → ℝ → ℂ) (f : ℝ → ℂ) :
    (archSpectral w fHat f f).re = ∫ r : ℝ, w r * ‖fHat f r‖ ^ 2 := by
  unfold archSpectral
  have hfun :
      (fun r : ℝ => (w r : ℂ) * (fHat f r * star (fHat f r))) =
        fun r : ℝ => ((w r * ‖fHat f r‖ ^ 2 : ℝ) : ℂ) := by
    funext r
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  rw [hfun]
  have hofReal :
      (∫ r : ℝ, ((w r * ‖fHat f r‖ ^ 2 : ℝ) : ℂ)) =
        ((∫ r : ℝ, w r * ‖fHat f r‖ ^ 2 : ℝ) : ℂ) :=
    integral_ofReal
  rw [hofReal, Complex.ofReal_re]

/-- Spectral-multiplier coercivity bound: if `c ≤ w r` a.e. and `fHat` is isometric from
`L²([-L, L])` into `L²(ℝ)`, then `c * ∫_{[-L, L]} f^2 ≤ (archSpectral w fHat f_ℂ f_ℂ).re`. -/
theorem archSpectral_re_ge_of_multiplier_ge (w : ℝ → ℝ) (fHat : (ℝ → ℂ) → ℝ → ℂ)
    {c L : ℝ} (hw : ∀ᵐ r : ℝ, c ≤ w r) (f : ℝ → ℝ)
    (hint_w : Integrable (fun r : ℝ => w r * ‖fHat (fun x => (f x : ℂ)) r‖ ^ 2))
    (hint_sq : Integrable (fun r : ℝ => ‖fHat (fun x => (f x : ℂ)) r‖ ^ 2))
    (hisom : ∫ r : ℝ, ‖fHat (fun x => (f x : ℂ)) r‖ ^ 2 =
      ∫ x in Set.Icc (-L) L, (f x) ^ 2) :
    c * ∫ x in Set.Icc (-L) L, (f x) ^ 2 ≤
      (archSpectral w fHat (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re := by
  rw [archSpectral_self_re, ← hisom, ← integral_const_mul]
  refine integral_mono_ae (hint_sq.const_mul c) hint_w ?_
  filter_upwards [hw] with r hr
  exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)

/-- End-to-end concrete Weil-form positivity theorem for any spectral-multiplier archimedean form
whose multiplier `w` dominates `constSchurBound Λ M L` a.e. under an isometric transform `fHat`. -/
theorem weilForm_re_nonneg_of_spectral_arch_ge_constSchur (Λ : ℕ → ℝ) (hΛ : ∀ n, 0 ≤ Λ n)
    (w : ℝ → ℝ) (fHat : (ℝ → ℂ) → ℝ → ℂ) (M : ℕ) {c L : ℝ}
    (hc : constSchurBound Λ M L ≤ c) (hw : ∀ᵐ r : ℝ, c ≤ w r)
    (f : ℝ → ℝ) (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) L)))
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-L) L) volume)
    (hint_w : Integrable (fun r : ℝ => w r * ‖fHat (fun x => (f x : ℂ)) r‖ ^ 2))
    (hint_sq : Integrable (fun r : ℝ => ‖fHat (fun x => (f x : ℂ)) r‖ ^ 2))
    (hisom : ∫ r : ℝ, ‖fHat (fun x => (f x : ℂ)) r‖ ^ 2 =
      ∫ x in Set.Icc (-L) L, (f x) ^ 2) :
    0 ≤ (weilForm Λ (archSpectral w fHat) M (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re := by
  refine weilForm_re_nonneg_of_arch_ge_constSchur Λ hΛ (archSpectral w fHat) M L
    f hsupp hf_meas hf_sq ?_
  have hnorm_nonneg : 0 ≤ ∫ x in Set.Icc (-L) L, (f x) ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun x _ => sq_nonneg (f x)
  exact le_trans (mul_le_mul_of_nonneg_right hc hnorm_nonneg)
    (archSpectral_re_ge_of_multiplier_ge w fHat hw f hint_w hint_sq hisom)

/-- Plancherel coercivity bound directly for `HilbertPolya.archIntegral kern`:
if `c ≤ kern r` a.e. and `f` satisfies Plancherel, then
`c * ∫_{[-L, L]} f^2 ≤ (archIntegral kern f_ℂ f_ℂ).re`. -/
theorem archIntegral_re_ge_of_kern_ge (kern : ℝ → ℝ) {c L : ℝ}
    (hkern : ∀ᵐ r : ℝ, c ≤ kern r) (f : ℝ → ℝ)
    (hint_k : Integrable (fun r : ℝ =>
      kern r * ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2))
    (hint_sq : Integrable (fun r : ℝ =>
      ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2))
    (hPlancherel :
      (1 / (2 * Real.pi)) * ∫ r : ℝ, ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2 =
        ∫ x in Set.Icc (-L) L, (f x) ^ 2) :
    c * ∫ x in Set.Icc (-L) L, (f x) ^ 2 ≤
      (archIntegral kern (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re := by
  rw [archIntegral_self_re, ← hPlancherel]
  have hmono :
      c * ∫ r : ℝ, ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2 ≤
        ∫ r : ℝ, kern r * ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hint_sq.const_mul c) hint_k ?_
    filter_upwards [hkern] with r hr
    exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)
  have hpi : 0 ≤ 1 / (2 * Real.pi) := by positivity
  calc
    c * ((1 / (2 * Real.pi)) *
        ∫ r : ℝ, ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2)
      = (1 / (2 * Real.pi)) *
        (c * ∫ r : ℝ, ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2) := by ring
    _ ≤ (1 / (2 * Real.pi)) *
        ∫ r : ℝ, kern r * ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hmono hpi

/-- End-to-end concrete Weil-form positivity theorem for `weilForm Λ (archIntegral kern) M`
whenever `constSchurBound Λ M L ≤ c ≤ kern r` a.e. and Plancherel holds. -/
theorem weilForm_re_nonneg_of_archIntegral_ge_constSchur (Λ : ℕ → ℝ) (hΛ : ∀ n, 0 ≤ Λ n)
    (kern : ℝ → ℝ) (M : ℕ) {c L : ℝ}
    (hc : constSchurBound Λ M L ≤ c) (hkern : ∀ᵐ r : ℝ, c ≤ kern r)
    (f : ℝ → ℝ) (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) L)))
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-L) L) volume)
    (hint_k : Integrable (fun r : ℝ =>
      kern r * ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2))
    (hint_sq : Integrable (fun r : ℝ =>
      ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2))
    (hPlancherel :
      (1 / (2 * Real.pi)) * ∫ r : ℝ, ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2 =
        ∫ x in Set.Icc (-L) L, (f x) ^ 2) :
    0 ≤ (weilForm Λ (archIntegral kern) M (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re := by
  refine weilForm_re_nonneg_of_arch_ge_constSchur Λ hΛ (archIntegral kern) M L
    f hsupp hf_meas hf_sq ?_
  have hnorm_nonneg : 0 ≤ ∫ x in Set.Icc (-L) L, (f x) ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun x _ => sq_nonneg (f x)
  exact le_trans (mul_le_mul_of_nonneg_right hc hnorm_nonneg)
    (archIntegral_re_ge_of_kern_ge kern hkern f hint_k hint_sq hPlancherel)

end SpectralArchimedean

section FourierThresholdPositivity

/-- Elementary Cauchy-Schwarz bound on `Set.Icc (-L) L` (`0 ≤ L`):
`(∫ x in Set.Icc (-L) L, |f x|) ^ 2 ≤ (2 * L) * ∫ x in Set.Icc (-L) L, (f x) ^ 2`. -/
private theorem sq_setIntegral_abs_le {L : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) L)))
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-L) L) volume) :
    (∫ x in Set.Icc (-L) L, |f x|) ^ 2 ≤ (2 * L) * ∫ x in Set.Icc (-L) L, (f x) ^ 2 := by
  have hvol_lt : volume (Set.Icc (-L) L) < ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hvol_real : volume.real (Set.Icc (-L) L) = 2 * L := by
    rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have h1_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc (-L) L) volume :=
    integrableOn_const hvol_lt.ne
  have habs_int : IntegrableOn (fun x => |f x|) (Set.Icc (-L) L) volume := by
    refine (hf_sq.add h1_int).mono' hf_meas.norm (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_abs]
    nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x)]
  rcases hL.eq_or_lt with rfl | hL_pos
  · simp
  · set a := ∫ x in Set.Icc (-L) L, |f x|
    set b := 2 * L
    have hb_pos : 0 < b := by linarith
    have hnonneg :
        0 ≤ ∫ x in Set.Icc (-L) L, (b ^ 2 * (f x) ^ 2 - (2 * a * b) * |f x| + a ^ 2) := by
      refine setIntegral_nonneg measurableSet_Icc fun x _ => ?_
      have hsq : (b * |f x| - a) ^ 2 = b ^ 2 * (f x) ^ 2 - (2 * a * b) * |f x| + a ^ 2 := by
        rw [sub_sq, mul_pow, sq_abs]
        ring
      rw [← hsq]
      exact sq_nonneg _
    have hint1 : IntegrableOn (fun x => b ^ 2 * (f x) ^ 2) (Set.Icc (-L) L) volume :=
      hf_sq.const_mul (b ^ 2)
    have hint2 : IntegrableOn (fun x => (2 * a * b) * |f x|) (Set.Icc (-L) L) volume :=
      habs_int.const_mul (2 * a * b)
    have hint12 :
        IntegrableOn (fun x => b ^ 2 * (f x) ^ 2 - (2 * a * b) * |f x|) (Set.Icc (-L) L) volume :=
      hint1.sub hint2
    have hint3 : IntegrableOn (fun _ : ℝ => a ^ 2) (Set.Icc (-L) L) volume :=
      integrableOn_const hvol_lt.ne
    rw [integral_add hint12 hint3, integral_sub hint1 hint2,
      integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, hvol_real] at hnonneg
    set I := ∫ x in Set.Icc (-L) L, (f x) ^ 2
    have hnonneg' : 0 ≤ b ^ 2 * I - 2 * a * b * a + b * a ^ 2 := by
      simpa [a, I] using hnonneg
    have hpos_rhs : 0 ≤ b * (b * I - a ^ 2) := by
      linarith [hnonneg']
    have hsub_nonneg : 0 ≤ b * I - a ^ 2 :=
      nonneg_of_mul_nonneg_right hpos_rhs hb_pos
    linarith

/-- Pointwise Fourier uncertainty bound on `[-L, L]` (`0 ≤ L`):
for every frequency `r : ℝ`, `‖poleEval f_ℂ (-(r : ℂ) * I)‖ ^ 2 ≤ (2 * L) * ∫_{[-L, L]} f^2`. -/
theorem norm_poleEval_fourier_sq_le {L : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) L)))
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-L) L) volume) (r : ℝ) :
    ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2 ≤
      (2 * L) * ∫ x in Set.Icc (-L) L, (f x) ^ 2 := by
  have heq :
      poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I) =
        ∫ u in Set.Icc (-L) L,
          (f u : ℂ) * Complex.exp (-(r : ℂ) * Complex.I * (u : ℂ)) := by
    unfold poleEval
    rw [← integral_indicator measurableSet_Icc]
    congr 1 with u
    by_cases hu : u ∈ Set.Icc (-L) L
    · simp [Set.indicator_of_mem hu]
    · simp [Set.indicator_of_notMem hu, hsupp u hu]
  have hnorm_le :
      ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ≤
        ∫ u in Set.Icc (-L) L, |f u| := by
    rw [heq]
    calc
      ‖∫ u in Set.Icc (-L) L,
          (f u : ℂ) * Complex.exp (-(r : ℂ) * Complex.I * (u : ℂ))‖
        ≤ ∫ u in Set.Icc (-L) L,
            ‖(f u : ℂ) * Complex.exp (-(r : ℂ) * Complex.I * (u : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ u in Set.Icc (-L) L, |f u| := by
          refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hexp :
              -(r : ℂ) * Complex.I * (u : ℂ) = (((-(r * u) : ℝ) : ℂ) * Complex.I) := by
            push_cast
            ring
          rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsq_le :
      ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2 ≤
        (∫ u in Set.Icc (-L) L, |f u|) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  exact le_trans hsq_le (sq_setIntegral_abs_le hL f hf_meas hf_sq)

/-- Threshold-split coercivity lower bound for `HilbertPolya.archIntegral kern` on `L²([-L, L])`:
if `kern` is bounded below by `c_lo` on the compact low-frequency band `[-R, R]` and by
`c_hi ≥ c_lo` on the high-frequency tail `|r| > R`, then the Fourier uncertainty bound on `[-L, L]`
gives
`(c_hi - (c_hi - c_lo) * (2 * R * L / Real.pi)) * ∫_{[-L, L]} f^2 ≤ (archIntegral kern f_ℂ f_ℂ).re`.
This directly captures why `archKernZeta` (which dips negative near `r = 0` but grows as
`log(|r|/2)` for large `|r|`) is strictly positive definite on `L²([-L, L])` for small `L`. -/
theorem archIntegral_re_ge_of_threshold_split (kern : ℝ → ℝ)
    {R c_lo c_hi L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hc : c_lo ≤ c_hi)
    (hlo : ∀ r ∈ Set.Icc (-R) R, c_lo ≤ kern r)
    (hhi : ∀ r, r ∉ Set.Icc (-R) R → c_hi ≤ kern r)
    (f : ℝ → ℝ) (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) L)))
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-L) L) volume)
    (hint_k : Integrable (fun r : ℝ =>
      kern r * ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2))
    (hint_sq : Integrable (fun r : ℝ =>
      ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2))
    (hPlancherel :
      (1 / (2 * Real.pi)) * ∫ r : ℝ, ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2 =
        ∫ x in Set.Icc (-L) L, (f x) ^ 2) :
    (c_hi - (c_hi - c_lo) * (2 * R * L / Real.pi)) * ∫ x in Set.Icc (-L) L, (f x) ^ 2 ≤
      (archIntegral kern (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re := by
  let g : ℝ → ℝ := fun r => ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2
  have hpoint :
      ∀ r : ℝ,
        c_hi * g r - (c_hi - c_lo) * (Set.Icc (-R) R).indicator g r ≤ kern r * g r := by
    intro r
    have hg : 0 ≤ g r := sq_nonneg _
    by_cases hr : r ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem hr]
      have h1 : c_hi * g r - (c_hi - c_lo) * g r = c_lo * g r := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right (hlo r hr) hg
    · rw [Set.indicator_of_notMem hr, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right (hhi r hr) hg
  have hint_ind : Integrable (fun r : ℝ => (Set.Icc (-R) R).indicator g r) :=
    hint_sq.indicator measurableSet_Icc
  have hdiff_int :
      Integrable (fun r : ℝ => c_hi * g r - (c_hi - c_lo) * (Set.Icc (-R) R).indicator g r) :=
    (hint_sq.const_mul c_hi).sub (hint_ind.const_mul (c_hi - c_lo))
  have hmain :
      c_hi * (∫ r : ℝ, g r) - (c_hi - c_lo) * (∫ r in Set.Icc (-R) R, g r) ≤
        ∫ r : ℝ, kern r * g r := by
    have hsub := integral_mono hdiff_int hint_k hpoint
    rw [integral_sub (hint_sq.const_mul c_hi) (hint_ind.const_mul (c_hi - c_lo)),
      integral_const_mul, integral_const_mul, integral_indicator measurableSet_Icc] at hsub
    exact hsub
  have hvol_R_lt : volume (Set.Icc (-R) R) < ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hvol_R_real : volume.real (Set.Icc (-R) R) = 2 * R := by
    rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hlow_band :
      ∫ r in Set.Icc (-R) R, g r ≤
        (2 * R) * ((2 * L) * ∫ x in Set.Icc (-L) L, (f x) ^ 2) := by
    have hconst_int :
        IntegrableOn (fun _ : ℝ => (2 * L) * ∫ x in Set.Icc (-L) L, (f x) ^ 2)
          (Set.Icc (-R) R) volume :=
      integrableOn_const hvol_R_lt.ne
    have hle :=
      setIntegral_mono_on hint_sq.integrableOn hconst_int measurableSet_Icc fun r _ =>
        norm_poleEval_fourier_sq_le hL f hsupp hf_meas hf_sq r
    rw [setIntegral_const, smul_eq_mul, hvol_R_real] at hle
    exact hle
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_inv_nonneg : 0 ≤ 1 / (2 * Real.pi) := by positivity
  have hdiff_nonneg : 0 ≤ c_hi - c_lo := sub_nonneg.mpr hc
  have hstep1 :
      (1 / (2 * Real.pi)) *
        (c_hi * (∫ r : ℝ, g r) - (c_hi - c_lo) * (∫ r in Set.Icc (-R) R, g r)) ≤
      (archIntegral kern (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re := by
    rw [archIntegral_self_re]
    exact mul_le_mul_of_nonneg_left hmain hpi_inv_nonneg
  have hstep2 :
      (c_hi - (c_hi - c_lo) * (2 * R * L / Real.pi)) * ∫ x in Set.Icc (-L) L, (f x) ^ 2 ≤
        (1 / (2 * Real.pi)) *
          (c_hi * (∫ r : ℝ, g r) - (c_hi - c_lo) * (∫ r in Set.Icc (-R) R, g r)) := by
    have hband_mul :
        (1 / (2 * Real.pi)) * ((c_hi - c_lo) * ∫ r in Set.Icc (-R) R, g r) ≤
          (c_hi - c_lo) * (2 * R * L / Real.pi) * ∫ x in Set.Icc (-L) L, (f x) ^ 2 := by
      have h1 :
          (1 / (2 * Real.pi)) * ((c_hi - c_lo) * ∫ r in Set.Icc (-R) R, g r) ≤
            (1 / (2 * Real.pi)) *
              ((c_hi - c_lo) * ((2 * R) * ((2 * L) * ∫ x in Set.Icc (-L) L, (f x) ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow_band hdiff_nonneg) hpi_inv_nonneg
      have h2 :
          (1 / (2 * Real.pi)) *
            ((c_hi - c_lo) * ((2 * R) * ((2 * L) * ∫ x in Set.Icc (-L) L, (f x) ^ 2))) =
            (c_hi - c_lo) * (2 * R * L / Real.pi) * ∫ x in Set.Icc (-L) L, (f x) ^ 2 := by
        field_simp [hpi_pos.ne']
      linarith
    have hPlanch_mul :
        (1 / (2 * Real.pi)) * (c_hi * ∫ r : ℝ, g r) =
          c_hi * ∫ x in Set.Icc (-L) L, (f x) ^ 2 := by
      calc
        (1 / (2 * Real.pi)) * (c_hi * ∫ r : ℝ, g r)
          = c_hi * ((1 / (2 * Real.pi)) * ∫ r : ℝ, g r) := by ring
        _ = c_hi * ∫ x in Set.Icc (-L) L, (f x) ^ 2 := by rw [hPlancherel]
    linarith [hband_mul, hPlanch_mul]
  exact le_trans hstep2 hstep1

/-- Conditional positivity theorem on `HilbertPolya.weilFormZeta` for even real functions
supported on `[-L, L]`: combines `zetaPoleTerm_re_nonneg_of_even`,
`archIntegral_re_ge_of_threshold_split` on `archKernZeta`, and `constSchurBoundZeta`.
Note: because `archKernZeta 0 ≈ -5.372`, the uniform-`2L` dominance
hypothesis `hdom` is only satisfiable in the sub-prime sliver `L ≲ 0.015` (vacuous once
`L ≥ (log 2)/2` and `M ≥ 2`); see module header. -/
theorem weilFormZeta_re_nonneg_of_even_threshold_split (M : ℕ)
    {R c_lo c_hi L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hc : c_lo ≤ c_hi)
    (hlo : ∀ r ∈ Set.Icc (-R) R, c_lo ≤ archKernZeta r)
    (hhi : ∀ r, r ∉ Set.Icc (-R) R → c_hi ≤ archKernZeta r)
    (hdom : constSchurBoundZeta M L ≤ c_hi - (c_hi - c_lo) * (2 * R * L / Real.pi))
    (f : ℝ → ℝ) (heven : ∀ u, f (-u) = f u)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) L)))
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-L) L) volume)
    (hint_k : Integrable (fun r : ℝ =>
      archKernZeta r * ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2))
    (hint_sq : Integrable (fun r : ℝ =>
      ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2))
    (hPlancherel :
      (1 / (2 * Real.pi)) * ∫ r : ℝ, ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2 =
        ∫ x in Set.Icc (-L) L, (f x) ^ 2) :
    0 ≤ (weilFormZeta M (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re := by
  refine weilFormZeta_re_nonneg_of_archZeta_ge_constSchur M L f hsupp hf_meas hf_sq ?_
  have hnorm_nonneg : 0 ≤ ∫ x in Set.Icc (-L) L, (f x) ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun x _ => sq_nonneg (f x)
  have harch_int :=
    archIntegral_re_ge_of_threshold_split archKernZeta hR hL hc hlo hhi
      f hsupp hf_meas hf_sq hint_k hint_sq hPlancherel
  have hpole :=
    archIntegral_le_archZeta_re_of_even (fun x => (f x : ℂ)) (fun u => by simp [heven u])
  exact le_trans (mul_le_mul_of_nonneg_right hdom hnorm_nonneg) (le_trans harch_int hpole)

/-- End-to-end concrete positivity theorem on `HilbertPolya.weilFormZeta` for nonnegative real
functions supported on `[-L, L]` (no evenness required). -/
theorem weilFormZeta_re_nonneg_of_nonneg_threshold_split (M : ℕ)
    {R c_lo c_hi L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hc : c_lo ≤ c_hi)
    (hlo : ∀ r ∈ Set.Icc (-R) R, c_lo ≤ archKernZeta r)
    (hhi : ∀ r, r ∉ Set.Icc (-R) R → c_hi ≤ archKernZeta r)
    (hdom : constSchurBoundZeta M L ≤ c_hi - (c_hi - c_lo) * (2 * R * L / Real.pi))
    (f : ℝ → ℝ) (hf_nonneg : ∀ u, 0 ≤ f u)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) L)))
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-L) L) volume)
    (hint_k : Integrable (fun r : ℝ =>
      archKernZeta r * ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2))
    (hint_sq : Integrable (fun r : ℝ =>
      ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2))
    (hPlancherel :
      (1 / (2 * Real.pi)) * ∫ r : ℝ, ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2 =
        ∫ x in Set.Icc (-L) L, (f x) ^ 2) :
    0 ≤ (weilFormZeta M (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re := by
  refine weilFormZeta_re_nonneg_of_archZeta_ge_constSchur M L f hsupp hf_meas hf_sq ?_
  have hnorm_nonneg : 0 ≤ ∫ x in Set.Icc (-L) L, (f x) ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun x _ => sq_nonneg (f x)
  have harch_int :=
    archIntegral_re_ge_of_threshold_split archKernZeta hR hL hc hlo hhi
      f hsupp hf_meas hf_sq hint_k hint_sq hPlancherel
  have hpole := archIntegral_le_archZeta_re_of_nonneg_real f hf_nonneg
  exact le_trans (mul_le_mul_of_nonneg_right hdom hnorm_nonneg) (le_trans harch_int hpole)

end FourierThresholdPositivity

section SubPrimePositivity

/-- Concrete sub-prime (`2 * L < Real.log 2`) positivity for `weilFormZeta`:
every prime-power shift vanishes identically, so `0 ≤ (archZeta f f).re` implies
`0 ≤ (weilFormZeta M f f).re` for EVERY truncation `M`. -/
theorem weilFormZeta_re_nonneg_of_support_lt_half_log_two (M : ℕ) {L : ℝ}
    (hL : 2 * L < Real.log 2) (f : ℝ → ℂ)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0)
    (harch : 0 ≤ (archZeta f f).re) :
    0 ≤ (weilFormZeta M f f).re := by
  rwa [weilFormZeta_eq_archZeta_of_support_lt_half_log_two M hL f hsupp]

/-- Concrete sub-prime (`2 * L < Real.log 2`) positivity for `weilFormZeta` on even functions:
since `zetaPoleTerm f f ≥ 0`, nonnegativity of `(archIntegral archKernZeta f f).re` alone suffices
for `0 ≤ (weilFormZeta M f f).re`. -/
theorem weilFormZeta_re_nonneg_of_support_lt_half_log_two_of_even_archIntegral_nonneg (M : ℕ)
    {L : ℝ} (hL : 2 * L < Real.log 2) (f : ℝ → ℂ) (heven : ∀ u, f (-u) = f u)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0)
    (harch : 0 ≤ (archIntegral archKernZeta f f).re) :
    0 ≤ (weilFormZeta M f f).re :=
  weilFormZeta_re_nonneg_of_support_lt_half_log_two M hL f hsupp
    (le_trans harch (archIntegral_le_archZeta_re_of_even f heven))

/-- Concrete sub-prime (`2 * L < Real.log 2`) threshold-split positivity for `weilFormZeta`:
since `constSchurBoundZeta M L = 0`, any threshold split of `archKernZeta` with
`(c_hi - c_lo) * (2 * R * L / Real.pi) ≤ c_hi` yields `0 ≤ (weilFormZeta M f_ℂ f_ℂ).re`. -/
theorem weilFormZeta_re_nonneg_of_support_lt_half_log_two_of_threshold_split (M : ℕ)
    {R c_lo c_hi L : ℝ} (hR : 0 ≤ R) (hL_nonneg : 0 ≤ L) (hL : 2 * L < Real.log 2)
    (hc : c_lo ≤ c_hi)
    (hlo : ∀ r ∈ Set.Icc (-R) R, c_lo ≤ archKernZeta r)
    (hhi : ∀ r, r ∉ Set.Icc (-R) R → c_hi ≤ archKernZeta r)
    (hpos : (c_hi - c_lo) * (2 * R * L / Real.pi) ≤ c_hi)
    (f : ℝ → ℝ) (heven : ∀ u, f (-u) = f u)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) L)))
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-L) L) volume)
    (hint_k : Integrable (fun r : ℝ =>
      archKernZeta r * ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2))
    (hint_sq : Integrable (fun r : ℝ =>
      ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2))
    (hPlancherel :
      (1 / (2 * Real.pi)) * ∫ r : ℝ, ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2 =
        ∫ x in Set.Icc (-L) L, (f x) ^ 2) :
    0 ≤ (weilFormZeta M (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re := by
  refine weilFormZeta_re_nonneg_of_even_threshold_split M hR hL_nonneg hc hlo hhi ?_
    f heven hsupp hf_meas hf_sq hint_k hint_sq hPlancherel
  rw [constSchurBoundZeta_eq_zero_of_lt_half_log_two M hL]
  linarith

/-- Unconditional sub-prime (`2 * L < Real.log 2`) positivity for `weilForm Λ (archIntegral kern)`:
requires ZERO integrability, Plancherel, or sign assumptions on `Λ` whenever `0 ≤ kern r`. -/
theorem weilForm_re_nonneg_of_support_lt_half_log_two_of_nonneg_kern (Λ : ℕ → ℝ)
    (kern : ℝ → ℝ) (hkern : ∀ r, 0 ≤ kern r) (M : ℕ) {L : ℝ} (hL : 2 * L < Real.log 2)
    (f : ℝ → ℂ) (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0) :
    0 ≤ (weilForm Λ (archIntegral kern) M f f).re := by
  rw [weilForm_eq_arch_of_support_lt_half_log_two Λ (archIntegral kern) M hL f hsupp]
  exact archIntegral_re_nonneg_of_nonneg_kern kern hkern f

end SubPrimePositivity

end HilbertPolya
