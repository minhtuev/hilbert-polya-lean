-- Verified locally on Lean v4.36.0 / Mathlib fc4f59e5 (zero sorries)
/-
ζ-free Finite-`L` Weil Form Positivity Bridge (`HilbertPolya/Analytic/FiniteLPositivity.lean`).

Connects `HilbertPolya.Analytic.WeilForm` (`shiftCorr`, `weilForm`, `weilFormZeta`) directly with
the continuum translation-shift weighted Schur-test theorem
`HilbertPolya.abs_translation_shift_schur_test_le` from `HilbertPolya.Analytic.SchurCertificate`:

1. **Sub-Prime Support Vanishing (`2 L < log 2`)**:
   - `shiftCorr_eq_zero_of_support_subset_Icc`:
     for `f : ℝ → ℂ` vanishing outside `[-L, L]` and `2 * L < |t|`, `shiftCorr f f t = 0`.
   - `weilForm_eq_arch_of_support_lt_half_log_two`:
     for any `Λ`, `arch`, `M`, and `f` supported in `[-L, L]` with `2 * L < Real.log 2`,
     `weilForm Λ arch M f f = arch f f`.
   - `weilFormZeta_eq_archZeta_of_support_lt_half_log_two`:
     direct specialization `weilFormZeta M f f = archZeta f f`.

2. **Direct Prime-Sum Weighted Schur-Test Positivity Bridge**:
   - `shiftCorr_ofReal_add_neg`:
     for real-valued `f : ℝ → ℝ` supported in `[-L, L]`,
     `(shiftCorr f_ℂ f_ℂ t + shiftCorr f_ℂ f_ℂ (-t)).re = ∫ x in Set.Icc (-L) (L - t), 2 * f x * f (x + t)`.
   - `weilForm_prime_sum_abs_le_schur`:
     directly applies `HilbertPolya.abs_translation_shift_schur_test_le` to bound the prime sum
     `|(arch f_ℂ f_ℂ - weilForm Λ arch M f_ℂ f_ℂ).re| ≤ S * ∫ x in Set.Icc (-L) L, (f x) ^ 2`.
   - `weilForm_re_nonneg_of_arch_ge_schur`:
     if `S * ∫ x in Set.Icc (-L) L, (f x) ^ 2 ≤ (arch f_ℂ f_ℂ).re`, then
     `0 ≤ (weilForm Λ arch M f_ℂ f_ℂ).re`.
   - `weilFormZeta_re_nonneg_of_archZeta_ge_schur`:
     direct specialization to `HilbertPolya.weilFormZeta` using
     `ArithmeticFunction.vonMangoldt_nonneg`.

Strictly ζ-free: zero imports or dependencies on `LSeries`, `RiemannZeta`, `hardyZ`,
or `RiemannHypothesis`.
-/
import HilbertPolya.Analytic.WeilForm
import HilbertPolya.Analytic.SchurCertificate

/-!
# `HilbertPolya.Analytic.FiniteLPositivity`

Finite-support positivity estimates for the Weil form.
-/

namespace HilbertPolya

open MeasureTheory
open scoped BigOperators

section SubPrimeSupportVanishing

/-- If `f : ℝ → ℂ` vanishes outside `[-L, L]` and `2 * L < |t|`, then its shift correlation
`shiftCorr f f t` vanishes identically. -/
theorem shiftCorr_eq_zero_of_support_subset_Icc {L t : ℝ} (f : ℝ → ℂ)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0) (ht : 2 * L < |t|) :
    shiftCorr f f t = 0 := by
  unfold shiftCorr
  have hzero : ∀ u : ℝ, f (u + t) * star (f u) = 0 := by
    intro u
    by_cases hu : u ∈ Set.Icc (-L) L
    · have hut : u + t ∉ Set.Icc (-L) L := by
        intro hmem
        have h1 : t ≤ 2 * L := by linarith [hu.1, hmem.2]
        have h2 : -t ≤ 2 * L := by linarith [hu.2, hmem.1]
        have habs : |t| ≤ 2 * L := abs_le.mpr ⟨by linarith, h1⟩
        linarith
      rw [hsupp (u + t) hut, zero_mul]
    · rw [hsupp u hu, star_zero, mul_zero]
  simp_rw [hzero]
  simp

/-- Sub-prime support vanishing for the general parametric Weil form: if `f : ℝ → ℂ` vanishes
outside `[-L, L]` with `2 * L < Real.log 2`, then every prime-power shift `± log n` (`n ≥ 2`)
vanishes and `weilForm Λ arch M f f = arch f f`. -/
theorem weilForm_eq_arch_of_support_lt_half_log_two (Λ : ℕ → ℝ)
    (arch : (ℝ → ℂ) → (ℝ → ℂ) → ℂ) (M : ℕ) {L : ℝ} (hL : 2 * L < Real.log 2)
    (f : ℝ → ℂ) (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0) :
    weilForm Λ arch M f f = arch f f := by
  unfold weilForm
  have hsum :
      ∑ n ∈ Finset.Icc 2 M,
        ((Λ n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          (shiftCorr f f (Real.log (n : ℝ)) + shiftCorr f f (-Real.log (n : ℝ))) = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2_pos hlog_ge
    have hgt_pos : 2 * L < |Real.log (n : ℝ)| := by
      rw [abs_of_pos hlog_pos]
      exact lt_of_lt_of_le hL hlog_ge
    have hgt_neg : 2 * L < |-Real.log (n : ℝ)| := by
      rw [abs_neg]
      exact hgt_pos
    rw [shiftCorr_eq_zero_of_support_subset_Icc f hsupp hgt_pos,
      shiftCorr_eq_zero_of_support_subset_Icc f hsupp hgt_neg, add_zero, mul_zero]
  rw [hsum, sub_zero]

/-- Sub-prime support vanishing for `weilFormZeta`: for any cutoff `M` and `f : ℝ → ℂ`
supported in `[-L, L]` with `2 * L < Real.log 2`, `weilFormZeta M f f = archZeta f f`. -/
theorem weilFormZeta_eq_archZeta_of_support_lt_half_log_two (M : ℕ) {L : ℝ}
    (hL : 2 * L < Real.log 2) (f : ℝ → ℂ) (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0) :
    weilFormZeta M f f = archZeta f f :=
  weilForm_eq_arch_of_support_lt_half_log_two
    (fun n => ArithmeticFunction.vonMangoldt n) archZeta M hL f hsupp

end SubPrimeSupportVanishing

section PrimeSumSchurBridge

/-- Support-restricted real-function shift-correlation identity: for any real-valued `f : ℝ → ℝ`
vanishing outside `[-L, L]` and any `t : ℝ`,
`(shiftCorr f_ℂ f_ℂ t + shiftCorr f_ℂ f_ℂ (-t)).re = ∫ x in Set.Icc (-L) (L - t), 2 * f x * f (x + t)`. -/
theorem shiftCorr_ofReal_add_neg {L t : ℝ} (f : ℝ → ℝ)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0) :
    (shiftCorr (fun x => (f x : ℂ)) (fun x => (f x : ℂ)) t +
      shiftCorr (fun x => (f x : ℂ)) (fun x => (f x : ℂ)) (-t)).re =
      ∫ x in Set.Icc (-L) (L - t), 2 * f x * f (x + t) := by
  have hshift_re : ∀ s : ℝ,
      (shiftCorr (fun x => (f x : ℂ)) (fun x => (f x : ℂ)) s).re =
        ∫ u : ℝ, f (u + s) * f u := by
    intro s
    unfold shiftCorr
    have hfun :
        (fun u : ℝ => (f (u + s) : ℂ) * star (f u : ℂ)) =
          fun u : ℝ => ((f (u + s) * f u : ℝ) : ℂ) := by
      funext u
      simp [Complex.conj_ofReal]
    rw [hfun]
    have hofReal :
        (∫ u : ℝ, ((f (u + s) * f u : ℝ) : ℂ)) = ((∫ u : ℝ, f (u + s) * f u : ℝ) : ℂ) :=
      integral_ofReal
    rw [hofReal, Complex.ofReal_re]
  have hneg_eq :
      (∫ u : ℝ, f (u + -t) * f u) = ∫ u : ℝ, f u * f (u + t) := by
    rw [← integral_add_right_eq_self (fun u : ℝ => f (u + -t) * f u) t]
    congr 1 with u
    rw [add_assoc, add_neg_cancel, add_zero]
  have hpos_eq :
      (∫ u : ℝ, f (u + t) * f u) = ∫ u : ℝ, f u * f (u + t) := by
    congr 1 with u
    ring
  have hsum_eq :
      (shiftCorr (fun x => (f x : ℂ)) (fun x => (f x : ℂ)) t +
        shiftCorr (fun x => (f x : ℂ)) (fun x => (f x : ℂ)) (-t)).re =
        ∫ u : ℝ, 2 * f u * f (u + t) := by
    rw [Complex.add_re, hshift_re t, hshift_re (-t), hpos_eq, hneg_eq]
    have h2 :
        (∫ u : ℝ, f u * f (u + t)) + (∫ u : ℝ, f u * f (u + t)) =
          2 * ∫ u : ℝ, f u * f (u + t) := by ring
    rw [h2, ← integral_const_mul]
    congr 1 with u
    ring
  rw [hsum_eq, ← integral_indicator measurableSet_Icc]
  congr 1 with u
  by_cases hu : u ∈ Set.Icc (-L) (L - t)
  · simp [Set.indicator_of_mem hu]
  · rw [Set.indicator_of_notMem hu]
    have hor : u < -L ∨ L - t < u := by
      by_contra h
      push Not at h
      exact hu ⟨h.1, h.2⟩
    rcases hor with hlt | hgt
    · have hu_out : u ∉ Set.Icc (-L) L := fun h => not_lt_of_ge h.1 hlt
      rw [hsupp u hu_out]
      ring
    · have hut_out : u + t ∉ Set.Icc (-L) L := fun h => by linarith [h.2]
      rw [hsupp (u + t) hut_out]
      ring

/-- Direct weighted Schur-test bound on the prime sum of `HilbertPolya.weilForm`:
for any nonnegative arithmetic weight `Λ : ℕ → ℝ`, positive measurable Schur weight `q : ℝ → ℝ`
satisfying the pointwise row bound `S` on `[-L, L]` for the prime-power shifts `log n` and weights
`Λ n / √n` (`n ∈ Finset.Icc 2 M`), and any measurable real-valued `f ∈ L²([-L, L])` vanishing
outside `[-L, L]`,
`|(arch f_ℂ f_ℂ - weilForm Λ arch M f_ℂ f_ℂ).re| ≤ S * ∫ x in Set.Icc (-L) L, (f x) ^ 2`. -/
theorem weilForm_prime_sum_abs_le_schur (Λ : ℕ → ℝ) (hΛ : ∀ n, 0 ≤ Λ n)
    (arch : (ℝ → ℂ) → (ℝ → ℂ) → ℂ) (M : ℕ) (L : ℝ)
    (q : ℝ → ℝ) (hq : ∀ x, 0 < q x)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Set.Icc (-L) L)))
    {S : ℝ}
    (hrow : ∀ x ∈ Set.Icc (-L) L,
      (∑ n ∈ Finset.Icc 2 M, (Λ n / Real.sqrt (n : ℝ)) *
        (if x + Real.log (n : ℝ) ≤ L then q (x + Real.log (n : ℝ)) else 0)) +
      (∑ n ∈ Finset.Icc 2 M, (Λ n / Real.sqrt (n : ℝ)) *
        (if -L ≤ x - Real.log (n : ℝ) then q (x - Real.log (n : ℝ)) else 0)) ≤ S * q x)
    (f : ℝ → ℝ) (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) L)))
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-L) L) volume) :
    |(arch (fun x => (f x : ℂ)) (fun x => (f x : ℂ)) -
        weilForm Λ arch M (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re| ≤
      S * ∫ x in Set.Icc (-L) L, (f x) ^ 2 := by
  let fC : ℝ → ℂ := fun x => (f x : ℂ)
  have hdiff :
      (arch fC fC - weilForm Λ arch M fC fC).re =
        ∑ n ∈ Finset.Icc 2 M,
          (Λ n / Real.sqrt (n : ℝ)) *
            ∫ x in Set.Icc (-L) (L - Real.log (n : ℝ)), 2 * f x * f (x + Real.log (n : ℝ)) := by
    have hsub :
        arch fC fC - weilForm Λ arch M fC fC =
          ∑ n ∈ Finset.Icc 2 M,
            ((Λ n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
              (shiftCorr fC fC (Real.log (n : ℝ)) + shiftCorr fC fC (-Real.log (n : ℝ))) := by
      unfold weilForm
      ring
    rw [hsub, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [shiftCorr_ofReal_add_neg f hsupp]
  change |(arch fC fC - weilForm Λ arch M fC fC).re| ≤ S * ∫ x in Set.Icc (-L) L, (f x) ^ 2
  rw [hdiff]
  let u : { n : ℕ // n ∈ Finset.Icc 2 M } → ℝ := fun n => Real.log (n.1 : ℝ)
  let w : { n : ℕ // n ∈ Finset.Icc 2 M } → ℝ := fun n => Λ n.1 / Real.sqrt (n.1 : ℝ)
  have hu : ∀ i : { n : ℕ // n ∈ Finset.Icc 2 M }, 0 ≤ u i := by
    intro i
    have hi : 2 ≤ i.1 := (Finset.mem_Icc.mp i.2).1
    have h1 : (1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ i.1)
    exact Real.log_nonneg h1
  have hw : ∀ i : { n : ℕ // n ∈ Finset.Icc 2 M }, 0 ≤ w i := fun i =>
    div_nonneg (hΛ i.1) (Real.sqrt_nonneg _)
  have hrow' : ∀ x ∈ Set.Icc (-L) L,
      (∑ i : { n : ℕ // n ∈ Finset.Icc 2 M },
        w i * (if x + u i ≤ L then q (x + u i) else 0)) +
      (∑ i : { n : ℕ // n ∈ Finset.Icc 2 M },
        w i * (if -L ≤ x - u i then q (x - u i) else 0)) ≤ S * q x := by
    intro x hx
    have h1 :
        (∑ i : { n : ℕ // n ∈ Finset.Icc 2 M },
          w i * (if x + u i ≤ L then q (x + u i) else 0)) =
          ∑ n ∈ Finset.Icc 2 M, (Λ n / Real.sqrt (n : ℝ)) *
            (if x + Real.log (n : ℝ) ≤ L then q (x + Real.log (n : ℝ)) else 0) :=
      Finset.sum_coe_sort (Finset.Icc 2 M) (fun n =>
        (Λ n / Real.sqrt (n : ℝ)) *
          (if x + Real.log (n : ℝ) ≤ L then q (x + Real.log (n : ℝ)) else 0))
    have h2 :
        (∑ i : { n : ℕ // n ∈ Finset.Icc 2 M },
          w i * (if -L ≤ x - u i then q (x - u i) else 0)) =
          ∑ n ∈ Finset.Icc 2 M, (Λ n / Real.sqrt (n : ℝ)) *
            (if -L ≤ x - Real.log (n : ℝ) then q (x - Real.log (n : ℝ)) else 0) :=
      Finset.sum_coe_sort (Finset.Icc 2 M) (fun n =>
        (Λ n / Real.sqrt (n : ℝ)) *
          (if -L ≤ x - Real.log (n : ℝ) then q (x - Real.log (n : ℝ)) else 0))
    rw [h1, h2]
    exact hrow x hx
  have hschur :=
    abs_translation_shift_schur_test_le L u hu w hw q hq hq_meas hrow' f hf_meas hf_sq
  have hsum_eq :
      (∑ i : { n : ℕ // n ∈ Finset.Icc 2 M },
        w i * ∫ x in Set.Icc (-L) (L - u i), 2 * f x * f (x + u i)) =
        ∑ n ∈ Finset.Icc 2 M, (Λ n / Real.sqrt (n : ℝ)) *
          ∫ x in Set.Icc (-L) (L - Real.log (n : ℝ)), 2 * f x * f (x + Real.log (n : ℝ)) :=
    Finset.sum_coe_sort (Finset.Icc 2 M) (fun n =>
      (Λ n / Real.sqrt (n : ℝ)) *
        ∫ x in Set.Icc (-L) (L - Real.log (n : ℝ)), 2 * f x * f (x + Real.log (n : ℝ)))
  rwa [hsum_eq] at hschur

/-- Direct weighted Schur-test positivity criterion on `HilbertPolya.weilForm`:
if the archimedean/pole real part dominates the weighted Schur prime bound
`S * ∫ x in Set.Icc (-L) L, (f x) ^ 2 ≤ (arch f_ℂ f_ℂ).re`, then
`0 ≤ (weilForm Λ arch M f_ℂ f_ℂ).re`. -/
theorem weilForm_re_nonneg_of_arch_ge_schur (Λ : ℕ → ℝ) (hΛ : ∀ n, 0 ≤ Λ n)
    (arch : (ℝ → ℂ) → (ℝ → ℂ) → ℂ) (M : ℕ) (L : ℝ)
    (q : ℝ → ℝ) (hq : ∀ x, 0 < q x)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Set.Icc (-L) L)))
    {S : ℝ}
    (hrow : ∀ x ∈ Set.Icc (-L) L,
      (∑ n ∈ Finset.Icc 2 M, (Λ n / Real.sqrt (n : ℝ)) *
        (if x + Real.log (n : ℝ) ≤ L then q (x + Real.log (n : ℝ)) else 0)) +
      (∑ n ∈ Finset.Icc 2 M, (Λ n / Real.sqrt (n : ℝ)) *
        (if -L ≤ x - Real.log (n : ℝ) then q (x - Real.log (n : ℝ)) else 0)) ≤ S * q x)
    (f : ℝ → ℝ) (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) L)))
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-L) L) volume)
    (harch : S * ∫ x in Set.Icc (-L) L, (f x) ^ 2 ≤
      (arch (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re) :
    0 ≤ (weilForm Λ arch M (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re := by
  have hbound :=
    weilForm_prime_sum_abs_le_schur Λ hΛ arch M L q hq hq_meas hrow f hsupp hf_meas hf_sq
  have hle :
      (arch (fun x => (f x : ℂ)) (fun x => (f x : ℂ)) -
        weilForm Λ arch M (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re ≤
        S * ∫ x in Set.Icc (-L) L, (f x) ^ 2 :=
    le_trans (le_abs_self _) hbound
  rw [Complex.sub_re] at hle
  linarith

/-- Direct RH-free weighted Schur-test positivity criterion on `HilbertPolya.weilFormZeta`:
if a positive measurable weight `q` satisfies the pointwise Schur row bound `S` on `[-L, L]`
for the von Mangoldt prime-power shifts `log n` with weights `Λ(n) / √n` (`n ∈ Finset.Icc 2 M`)
and `S * ∫ x in Set.Icc (-L) L, (f x) ^ 2 ≤ (archZeta f_ℂ f_ℂ).re`, then
`0 ≤ (weilFormZeta M f_ℂ f_ℂ).re`. -/
theorem weilFormZeta_re_nonneg_of_archZeta_ge_schur (M : ℕ) (L : ℝ)
    (q : ℝ → ℝ) (hq : ∀ x, 0 < q x)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Set.Icc (-L) L)))
    {S : ℝ}
    (hrow : ∀ x ∈ Set.Icc (-L) L,
      (∑ n ∈ Finset.Icc 2 M, (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) *
        (if x + Real.log (n : ℝ) ≤ L then q (x + Real.log (n : ℝ)) else 0)) +
      (∑ n ∈ Finset.Icc 2 M, (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) *
        (if -L ≤ x - Real.log (n : ℝ) then q (x - Real.log (n : ℝ)) else 0)) ≤ S * q x)
    (f : ℝ → ℝ) (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) L)))
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-L) L) volume)
    (harch : S * ∫ x in Set.Icc (-L) L, (f x) ^ 2 ≤
      (archZeta (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re) :
    0 ≤ (weilFormZeta M (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re :=
  weilForm_re_nonneg_of_arch_ge_schur
    (fun n => ArithmeticFunction.vonMangoldt n)
    (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
    archZeta M L q hq hq_meas hrow f hsupp hf_meas hf_sq harch

end PrimeSumSchurBridge

end HilbertPolya
