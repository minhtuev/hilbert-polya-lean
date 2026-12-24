-- Verified locally on Lean v4.36.0 / Mathlib fc4f59e5 (zero sorries)
/-
Concrete Archimedean Kernel Bounds (`HilbertPolya.archKernZeta`) & Unconditional
Single-Witness High-Frequency Satisfiability Directly on `HilbertPolya.weilFormZeta`
(`HilbertPolya/Analytic/ArchKernZetaBounds.lean`).

Proves concrete global, asymptotic, regularity, and integrability properties of the actual
Riemann zeta archimedean kernel
  `archKernZeta r = (Complex.digamma (1 / 4 + (r / 2 : ℂ) * I)).re - Real.log Real.pi`
directly from Mathlib's `Complex.digamma` and `Complex.GammaSeq`, and combines them with
`HilbertPolya/Analytic/PrimeEngagingPositivity.lean` to establish a 100% unconditional,
prime-active (`p = 2` strictly active at `L = 9/25 > (log 2)/2`, `M = 2`) **single-witness
high-frequency satisfiability theorem** directly on `HilbertPolya.weilFormZeta 2` with ZERO
abstract kernel hypotheses (`hlo`, `hhi`, `hPlancherel`, `hint_sq`, or `hint_k`).

Scope and honesty note:
- Establishes existence of a nonzero even high-frequency test function `f` with
  `0 ≤ (weilFormZeta M f_ℂ f_ℂ).re` — NOT positivity on a closed subspace, NOT a GNS inner
  product, NOT Euler-selective (the Schur triangle bound is parametric over any `Λ ≥ 0`,
  including planted Beurling weights), and NOT RH.
- No machine-checked link in this file ties `weilFormZeta` (normalization / pole sign) to the
  explicit formula over zeta zeros (which would violate `#hp_natural` on this module).

## Main Results

1. **Exact Origin Evaluation & Concrete Global Lower Bound**:
   - `digamma_one_fourth`:
     `Complex.digamma (1 / 4) = -γ - π / 2 - 3 * log 2`
     (from Mathlib's duplication, reflection, and `digamma_one_half` formulas).
   - `archKernZeta_zero_eq`, `neg_six_le_archKernZeta_zero`:
     `archKernZeta 0 = -γ - π / 2 - 3 * log 2 - log π ≥ -6`.

2. **Gauss Series for `digamma` via Locally Uniform Convergence of `Complex.GammaSeq`**:
   - `tendstoLocallyUniformlyOn_GammaSeq`:
     `Complex.GammaSeq · n → Complex.Gamma` locally uniformly on `{s : ℂ | 0 < s.re}`.
   - `tendsto_log_sub_sum_digamma`:
     `log n - ∑_{k=0}^n (s + k)⁻¹ → Complex.digamma s` for `0 < s.re`.
   - `digamma_sub_digamma_hasSum`:
     `∑'_{k=0}^∞ ((s₀ + k)⁻¹ - (s + k)⁻¹) = Complex.digamma s - Complex.digamma s₀`.
   - `archKernZeta_sub_zero_hasSum`:
     `archKernZeta r - archKernZeta 0 = ∑'_{k=0}^∞ (r/2)² / ((k + 1/4)((k + 1/4)² + (r/2)²))`.

3. **Global Minimum, High-Frequency Unboundedness, Continuity & Linear Growth**:
   - `archKernZeta_ge_zero`, `neg_six_le_archKernZeta`:
     `archKernZeta` attains its exact global minimum at `r = 0`, and `-6 ≤ archKernZeta r` for all `r`.
   - `archKernZeta_sub_zero_ge_half_harmonic`, `exists_archKernZeta_ge`:
     `archKernZeta r - archKernZeta 0 ≥ (1/2) * harmonic N` whenever `|r| ≥ 2 N`, hence
     `archKernZeta r → +∞` as `|r| → ∞`.
   - `archKernZeta_continuous`, `exists_abs_archKernZeta_le_linear`:
     `archKernZeta` is continuous on `ℝ` and satisfies `|archKernZeta r| ≤ A + B * |r|`.

4. **Exact Fourier Decay of `tentFn` / `modulatedTent` & Unconditional `hint_k`**:
   - `poleEval_tentFn_eq`, `norm_poleEval_tentFn_le`, `norm_poleEval_modulatedTent_le`:
     exact evaluation `poleEval (tentFn L)_ℂ (-r * I) = 2 (1 - cos (r L)) / r²` and `O(1 / r²)`
     decay for `modulatedTent L ω`.
   - `integrable_archKernZeta_mul_norm_poleEval_modulatedTent_sq`:
     unconditionally proves `hint_k` for every `modulatedTent L ω`.

5. **Headline Unconditional Theorems Directly on `HilbertPolya.weilFormZeta`**:
   - `exists_even_nonzero_weilFormZeta_nonneg`:
     for EVERY `M : ℕ` and EVERY `L > 0`, there exists a continuous nonzero even function `f`
     supported on `[-L, L]` with `0 ≤ (weilFormZeta M f_ℂ f_ℂ).re`.
   - `exists_prime_active_even_nonzero_weilFormZeta_nonneg`:
     unconditional prime-engaging (`L = 9/25 > (log 2)/2`, `M = 2`, where `p = 2` is strictly
     active with `0 < constSchurBoundZeta 2 (9/25) = 2 log 2 / √2 < 1`) nonzero even witness
     directly on `HilbertPolya.weilFormZeta 2` with ZERO abstract hypotheses.

**Scope & Honesty Note:** `exists_even_nonzero_weilFormZeta_nonneg` and
`exists_prime_active_even_nonzero_weilFormZeta_nonneg` establish *existence* of high-frequency
nonzero even test functions on which `weilFormZeta M` is nonnegative; they do NOT prove
positivity for *all* `f ∈ L²([-L, L])` and do NOT imply the Riemann Hypothesis.

Strictly `#hp_natural`-clean: zero imports or references to `RiemannZeta`, `LSeries`, `hardyZ`,
or `RiemannHypothesis`, and only standard axioms `[propext, Classical.choice, Quot.sound]`.
-/
import HilbertPolya.Analytic.PrimeEngagingPositivity
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# `HilbertPolya.Analytic.ArchKernZetaBounds`

Analytic bounds for the archimedean kernel and zeta logarithmic derivative.
-/

namespace HilbertPolya

open MeasureTheory Filter Complex
open scoped BigOperators FourierTransform Real Topology Nat

section OriginValue

/-- Exact value of the complex digamma function at `1 / 4`:
`ψ(1/4) = -γ - π/2 - 3 log 2`. -/
theorem digamma_one_fourth :
    Complex.digamma (1 / 4 : ℂ) =
      -(Real.eulerMascheroniConstant : ℂ) - (Real.pi : ℂ) / 2 - 3 * (Real.log 2 : ℂ) := by
  have hdup := Complex.digamma_two_mul (s := (1 / 4 : ℂ)) (by
    intro m hm
    have hre := congrArg Complex.re hm
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m])
  have hrefl := Complex.digamma_one_sub (s := (1 / 4 : ℂ)) (by
    intro n hn
    have hre := congrArg Complex.re hn
    simp at hre
    have h4 : (4 : ℝ) * (n : ℝ) = 1 := by linarith
    have h4z : (4 : ℤ) * n = 1 := by exact_mod_cast h4
    omega)
  have hcot : Complex.cot ((Real.pi : ℂ) * (1 / 4 : ℂ)) = 1 := by
    have harg : (Real.pi : ℂ) * (1 / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.cot, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hne : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (Real.sqrt 2 / 2 : ℝ) ≠ 0 by positivity)
    exact div_self hne
  have htwo : (2 : ℂ) * (1 / 4 : ℂ) = (1 / 2 : ℂ) := by norm_num
  have hthree : (1 / 4 : ℂ) + 1 / 2 = 1 - (1 / 4 : ℂ) := by norm_num
  rw [htwo, hthree, hrefl, hcot, mul_one, Complex.digamma_one_half] at hdup
  have hlog2 : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hlog2] at hdup
  linear_combination -hdup

/-- Exact real value of `archKernZeta 0`:
`archKernZeta 0 = -γ - π / 2 - 3 * log 2 - log π`. -/
theorem archKernZeta_zero_eq :
    archKernZeta 0 =
      -Real.eulerMascheroniConstant - Real.pi / 2 - 3 * Real.log 2 - Real.log Real.pi := by
  unfold archKernZeta
  have harg : (1 / 4 : ℂ) + (((0 : ℝ) / 2 : ℝ) : ℂ) * Complex.I = (1 / 4 : ℂ) := by simp
  rw [harg, digamma_one_fourth]
  simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.div_ofNat_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- Concrete numerical lower bound at the origin: `-6 ≤ archKernZeta 0`
(numerically `archKernZeta 0 ≈ -5.372`). -/
theorem neg_six_le_archKernZeta_zero : (-6 : ℝ) ≤ archKernZeta 0 := by
  rw [archKernZeta_zero_eq]
  have hγ : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  have hπ : Real.pi < 3.15 := Real.pi_lt_d2
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlogπ : Real.log Real.pi ≤ (Real.pi / 2 - 1) + Real.log 2 := by
    have hsplit : Real.log Real.pi = Real.log (Real.pi / 2) + Real.log 2 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      congr 1
      ring
    rw [hsplit]
    have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Real.pi / 2 by positivity)
    linarith
  linarith

end OriginValue

section DigammaGaussSeries

/-- Helper: for `0 < a ≤ s.re ≤ b` and `0 < x`, `‖(x : ℂ) ^ (s - 1)‖ ≤ x ^ (a - 1) + x ^ (b - 1)`. -/
private lemma norm_cpow_sub_one_le {a b x : ℝ} {s : ℂ} (hx : 0 < x)
    (ha : a ≤ s.re) (hb : s.re ≤ b) :
    ‖(x : ℂ) ^ (s - 1)‖ ≤ x ^ (a - 1) + x ^ (b - 1) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]
  rcases le_or_gt x 1 with hx1 | hx1
  · have h1 : x ^ (s.re - 1) ≤ x ^ (a - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
    linarith [Real.rpow_nonneg hx.le (b - 1)]
  · have h2 : x ^ (s.re - 1) ≤ x ^ (b - 1) :=
      Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    linarith [Real.rpow_nonneg hx.le (a - 1)]

/-- Locally uniform convergence of Euler's product sequence `Complex.GammaSeq · n` to `Complex.Gamma`
on the open right half-plane `{s : ℂ | 0 < s.re}`. -/
theorem tendstoLocallyUniformlyOn_GammaSeq :
    TendstoLocallyUniformlyOn (fun n : ℕ => fun s : ℂ => Complex.GammaSeq s n)
      Complex.Gamma atTop {s : ℂ | 0 < s.re} := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact tendstoUniformlyOn_empty
  obtain ⟨s_min, hs_min, hmin⟩ := hK.exists_isMinOn hKne Complex.continuous_re.continuousOn
  obtain ⟨s_max, hs_max, hmax⟩ := hK.exists_isMaxOn hKne Complex.continuous_re.continuousOn
  set a : ℝ := s_min.re
  set b : ℝ := s_max.re
  have ha : 0 < a := hKU hs_min
  have hb : 0 < b := hKU hs_max
  -- Dominating error integrand independent of `s ∈ K`:
  let errFn : ℕ → ℝ → ℝ := fun n x =>
    |Set.indicator (Set.Ioc 0 (n : ℝ)) (fun t : ℝ => (1 - t / (n : ℝ)) ^ n) x - Real.exp (-x)| *
      (x ^ (a - 1) + x ^ (b - 1))
  let dom : ℝ → ℝ := fun x =>
    2 * (Real.exp (-x) * x ^ (a - 1) + Real.exp (-x) * x ^ (b - 1))
  have hdom_int : IntegrableOn dom (Set.Ioi 0) volume :=
    ((Real.GammaIntegral_convergent ha).add (Real.GammaIntegral_convergent hb)).const_mul 2
  have herr_meas : ∀ n : ℕ, AEStronglyMeasurable (errFn n) (volume.restrict (Set.Ioi 0)) := by
    intro n
    have h1 : Measurable (Set.indicator (Set.Ioc 0 (n : ℝ)) (fun t : ℝ => (1 - t / (n : ℝ)) ^ n)) :=
      (by fun_prop : Continuous fun t : ℝ => (1 - t / (n : ℝ)) ^ n).measurable.indicator
        measurableSet_Ioc
    have h2 : Measurable (fun x : ℝ => Real.exp (-x)) := by fun_prop
    have h3 : Measurable (fun x : ℝ => x ^ (a - 1) + x ^ (b - 1)) := by fun_prop
    exact ((continuous_abs.measurable.comp (h1.sub h2)).mul h3).aestronglyMeasurable
  have herr_bound : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)), ‖errFn n x‖ ≤ dom x := by
    intro n
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    simp only [Set.mem_Ioi] at hx
    have hpow_nonneg : 0 ≤ x ^ (a - 1) + x ^ (b - 1) :=
      add_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hx.le _)
    have herr_nonneg : 0 ≤ errFn n x := mul_nonneg (abs_nonneg _) hpow_nonneg
    rw [Real.norm_of_nonneg herr_nonneg]
    have habs_le :
        |Set.indicator (Set.Ioc 0 (n : ℝ)) (fun t : ℝ => (1 - t / (n : ℝ)) ^ n) x - Real.exp (-x)| ≤
          2 * Real.exp (-x) := by
      rcases le_or_gt x (n : ℝ) with hxn | hxn
      · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hx, hxn⟩)]
        have h0 : 0 ≤ (1 - x / (n : ℝ)) ^ n :=
          pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hxn (by positivity))) n
        have hle : (1 - x / (n : ℝ)) ^ n ≤ Real.exp (-x) :=
          Real.one_sub_div_pow_le_exp_neg hxn
        rw [abs_le]
        constructor <;> linarith [Real.exp_pos (-x)]
      · rw [Set.indicator_of_notMem (Set.notMem_Ioc_of_gt hxn), zero_sub, abs_neg,
          abs_of_pos (Real.exp_pos (-x))]
        linarith [Real.exp_pos (-x)]
    calc
      errFn n x ≤ (2 * Real.exp (-x)) * (x ^ (a - 1) + x ^ (b - 1)) :=
        mul_le_mul_of_nonneg_right habs_le hpow_nonneg
      _ = dom x := by dsimp [dom]; ring
  have herr_tendsto : ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)), Tendsto (fun n => errFn n x) atTop (𝓝 0) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    simp only [Set.mem_Ioi] at hx
    have h1 : Tendsto (fun n : ℕ =>
        Set.indicator (Set.Ioc 0 (n : ℝ)) (fun t : ℝ => (1 - t / (n : ℝ)) ^ n) x)
        atTop (𝓝 (Real.exp (-x))) := by
      apply Tendsto.congr' (f₁ := fun n : ℕ => (1 - x / (n : ℝ)) ^ n)
      · filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
        rw [Nat.ceil_le] at hn
        exact (Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hx, hn⟩)
          (fun t : ℝ => (1 - t / (n : ℝ)) ^ n)).symm
      · convert Real.tendsto_one_add_div_pow_exp (-x) using 1
        ext n
        rw [neg_div, sub_eq_add_neg]
    have h2 : Tendsto (fun n : ℕ =>
        |Set.indicator (Set.Ioc 0 (n : ℝ)) (fun t : ℝ => (1 - t / (n : ℝ)) ^ n) x - Real.exp (-x)|)
        atTop (𝓝 0) := by
      have hsub := h1.sub (tendsto_const_nhds (x := Real.exp (-x)))
      rw [sub_self] at hsub
      simpa using hsub.abs
    simpa [errFn] using h2.mul_const (x ^ (a - 1) + x ^ (b - 1))
  have hE_tendsto : Tendsto (fun n : ℕ => ∫ x in Set.Ioi (0 : ℝ), errFn n x) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence dom herr_meas hdom_int herr_bound herr_tendsto
    simpa using h
  -- Uniform bound `‖GammaSeq s n - Gamma s‖ ≤ ∫_{Ioi 0} errFn n` for all `s ∈ K` and `n ≠ 0`:
  have hbound_K : ∀ n : ℕ, n ≠ 0 → ∀ s ∈ K,
      dist (Complex.Gamma s) (Complex.GammaSeq s n) ≤ ∫ x in Set.Ioi (0 : ℝ), errFn n x := by
    intro n hn s hsK
    have hs : 0 < s.re := hKU hsK
    have ha_le : a ≤ s.re := hmin hsK
    have hb_le : s.re ≤ b := hmax hsK
    rw [dist_comm, dist_eq_norm, Complex.GammaSeq_eq_approx_Gamma_integral hs hn,
      Complex.Gamma_eq_integral hs]
    let f1 : ℝ → ℂ := Set.indicator (Set.Ioc 0 (n : ℝ))
      (fun x : ℝ => ((1 - x / (n : ℝ)) ^ n : ℝ) * (x : ℂ) ^ (s - 1))
    let f2 : ℝ → ℂ := fun x : ℝ => (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1)
    have hf1_eq :
        ∫ x : ℝ in (0 : ℝ)..(n : ℝ), ((1 - x / (n : ℝ)) ^ n : ℝ) * (x : ℂ) ^ (s - 1) =
          ∫ x in Set.Ioi (0 : ℝ), f1 x := by
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ n),
        ← Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self,
        MeasureTheory.integral_indicator measurableSet_Ioc]
    have hf1_int : IntegrableOn f1 (Set.Ioi 0) volume := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
        Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self,
        ← IntegrableOn, ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ n)]
      apply IntervalIntegrable.continuousOn_mul
      · refine intervalIntegral.intervalIntegrable_cpow' ?_
        rwa [Complex.sub_re, Complex.one_re, ← zero_sub, sub_lt_sub_iff_right]
      · fun_prop
    have hf2_int : IntegrableOn f2 (Set.Ioi 0) volume := by
      have hg : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s.re - 1)) (Set.Ioi 0) volume :=
        Real.GammaIntegral_convergent hs
      have hf2_contOn : ContinuousOn f2 (Set.Ioi 0) := by
        intro x hx
        have hcpow : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (s - 1)) x :=
          (Complex.continuous_ofReal.continuousAt).cpow continuousAt_const
            (Complex.ofReal_mem_slitPlane.mpr hx)
        have hexp : ContinuousAt (fun t : ℝ => (Real.exp (-t) : ℂ)) x := by fun_prop
        exact (hexp.mul hcpow).continuousWithinAt
      refine hg.mono' (hf2_contOn.aestronglyMeasurable measurableSet_Ioi) ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with x hx
      simp only [Set.mem_Ioi] at hx
      simp only [f2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos (-x)).le,
        Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re, le_refl]
    have herr_int : IntegrableOn (errFn n) (Set.Ioi 0) volume :=
      hdom_int.mono' (herr_meas n) (herr_bound n)
    rw [hf1_eq, Complex.GammaIntegral, ← integral_sub hf1_int hf2_int]
    refine le_trans (norm_integral_le_integral_norm _) ?_
    refine integral_mono_ae (hf1_int.sub hf2_int).norm herr_int ?_
    change ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)), ‖f1 x - f2 x‖ ≤ errFn n x
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    simp only [Set.mem_Ioi] at hx
    have hdiff_eq :
        f1 x - f2 x =
          ((Set.indicator (Set.Ioc 0 (n : ℝ)) (fun t : ℝ => (1 - t / (n : ℝ)) ^ n) x -
            Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) := by
      by_cases hmem : x ∈ Set.Ioc 0 (n : ℝ)
      · simp [f1, f2, Set.indicator_of_mem hmem, sub_mul]
      · simp [f1, f2, Set.indicator_of_notMem hmem]
    rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_cpow_sub_one_le hx ha_le hb_le) (abs_nonneg _)
  -- Conclude uniform convergence on `K`:
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hev : ∀ᶠ n : ℕ in atTop, ∫ x in Set.Ioi (0 : ℝ), errFn n x < ε := by
    have hmem : {y : ℝ | y < ε} ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hε
    exact hE_tendsto.eventually hmem
  filter_upwards [hev, eventually_ne_atTop 0] with n hn_lt hn0 s hsK
  exact lt_of_le_of_lt (hbound_K n hn0 s hsK) hn_lt

/-- Exact logarithmic derivative of `s ↦ Complex.GammaSeq s n` for `0 < s.re` and `n ≠ 0`:
`logDeriv (GammaSeq · n) s = Complex.log n - ∑ k ∈ Finset.range (n + 1), (s + k)⁻¹`. -/
theorem logDeriv_GammaSeq {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    logDeriv (fun z : ℂ => Complex.GammaSeq z n) s =
      Complex.log (n : ℂ) - ∑ k ∈ Finset.range (n + 1), (s + (k : ℂ))⁻¹ := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hfacC : ((n ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hterm_ne : ∀ k ∈ Finset.range (n + 1), s + (k : ℂ) ≠ 0 := by
    intro k _ h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hprod_ne : (∏ k ∈ Finset.range (n + 1), (s + (k : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hterm_ne
  have hpow_ne : (n : ℂ) ^ s ≠ 0 := by
    simp [Complex.cpow_eq_zero_iff, hnC]
  have hnum_ne : (n : ℂ) ^ s * ((n ! : ℕ) : ℂ) ≠ 0 := mul_ne_zero hpow_ne hfacC
  have hpow_hasDeriv : HasDerivAt (fun z : ℂ => (n : ℂ) ^ z) ((n : ℂ) ^ s * Complex.log (n : ℂ)) s := by
    simpa using (hasDerivAt_id s).const_cpow (Or.inl hnC)
  have hnum_diff : DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ z * ((n ! : ℕ) : ℂ)) s :=
    hpow_hasDeriv.differentiableAt.mul (differentiableAt_const _)
  have hprod_diff : DifferentiableAt ℂ (fun z : ℂ => ∏ k ∈ Finset.range (n + 1), (z + (k : ℂ))) s := by
    fun_prop
  have hfun : (fun z : ℂ => Complex.GammaSeq z n) =
      (fun z : ℂ => (n : ℂ) ^ z * ((n ! : ℕ) : ℂ)) /
        (fun z : ℂ => ∏ k ∈ Finset.range (n + 1), (z + (k : ℂ))) := rfl
  rw [hfun, logDeriv_div s hnum_ne hprod_ne hnum_diff hprod_diff]
  have hnum_ld : logDeriv (fun z : ℂ => (n : ℂ) ^ z * ((n ! : ℕ) : ℂ)) s = Complex.log (n : ℂ) := by
    rw [logDeriv_mul_const s _ hfacC, logDeriv_apply, hpow_hasDeriv.deriv,
      mul_div_cancel_left₀ _ hpow_ne]
  have hprod_ld :
      logDeriv (fun z : ℂ => ∏ k ∈ Finset.range (n + 1), (z + (k : ℂ))) s =
        ∑ k ∈ Finset.range (n + 1), (s + (k : ℂ))⁻¹ := by
    have hprod_eq : (fun z : ℂ => ∏ k ∈ Finset.range (n + 1), (z + (k : ℂ))) =
        ∏ k ∈ Finset.range (n + 1), (fun z : ℂ => z + (k : ℂ)) := by
      ext z
      simp [Finset.prod_apply]
    have hlp :
        logDeriv (fun z : ℂ => ∏ k ∈ Finset.range (n + 1), (z + (k : ℂ))) s =
          ∑ k ∈ Finset.range (n + 1), logDeriv (fun z : ℂ => z + (k : ℂ)) s := by
      rw [hprod_eq]
      exact logDeriv_prod (s := Finset.range (n + 1)) (f := fun k z => z + (k : ℂ)) (x := s)
        hterm_ne (fun k _ => (differentiableAt_id.add (differentiableAt_const _)))
    rw [hlp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [logDeriv_apply]
    have hd : HasDerivAt (fun z : ℂ => z + (k : ℂ)) 1 s := by
      simpa using (hasDerivAt_id s).add_const (k : ℂ)
    rw [hd.deriv, one_div]
  rw [hnum_ld, hprod_ld]

/-- Gauss limit formula for `Complex.digamma` on the open right half-plane `0 < s.re`:
`log n - ∑_{k=0}^n (s + k)⁻¹ → Complex.digamma s` as `n → ∞`. -/
theorem tendsto_log_sub_sum_digamma {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => Complex.log (n : ℂ) - ∑ k ∈ Finset.range (n + 1), (s + (k : ℂ))⁻¹)
      atTop (𝓝 (Complex.digamma s)) := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff_ev : ∀ᶠ n : ℕ in atTop,
      DifferentiableOn ℂ (fun z : ℂ => Complex.GammaSeq z n) {z : ℂ | 0 < z.re} := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    intro z hz
    have hterm_ne : ∀ k ∈ Finset.range (n + 1), z + (k : ℂ) ≠ 0 := by
      intro k _ h0
      have hz' : 0 < z.re := hz
      have hre := congrArg Complex.re h0
      simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hprod_ne : (∏ k ∈ Finset.range (n + 1), (z + (k : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hterm_ne
    have hpow : DifferentiableAt ℂ (fun w : ℂ => (n : ℂ) ^ w) z :=
      ((hasDerivAt_id z).const_cpow (Or.inl hnC)).differentiableAt
    have hnum : DifferentiableAt ℂ (fun w : ℂ => (n : ℂ) ^ w * ((n ! : ℕ) : ℂ)) z :=
      hpow.mul (differentiableAt_const _)
    have hden : DifferentiableAt ℂ (fun w : ℂ => ∏ k ∈ Finset.range (n + 1), (w + (k : ℂ))) z := by
      fun_prop
    exact (hnum.div hden hprod_ne).differentiableWithinAt
  have hderiv_unif := tendstoLocallyUniformlyOn_GammaSeq.deriv hdiff_ev hU
  have hderiv_pt :
      Tendsto (fun n : ℕ => deriv (fun z : ℂ => Complex.GammaSeq z n) s) atTop
        (𝓝 (deriv Complex.Gamma s)) :=
    hderiv_unif.tendsto_at hs
  have hval_pt : Tendsto (fun n : ℕ => Complex.GammaSeq s n) atTop (𝓝 (Complex.Gamma s)) :=
    Complex.GammaSeq_tendsto_Gamma s
  have hGamma_ne : Complex.Gamma s ≠ 0 :=
    Complex.Gamma_ne_zero fun m hm => by
      have hre := congrArg Complex.re hm
      simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlogDeriv_pt :
      Tendsto (fun n : ℕ => logDeriv (fun z : ℂ => Complex.GammaSeq z n) s) atTop
        (𝓝 (Complex.digamma s)) := by
    rw [Complex.digamma_def, logDeriv_apply]
    exact hderiv_pt.div hval_pt hGamma_ne
  refine hlogDeriv_pt.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact logDeriv_GammaSeq hs hn

/-- Difference series identity for `Complex.digamma` on `{0 < Re s}`:
`∑'_{k=0}^∞ ((s₀ + k)⁻¹ - (s + k)⁻¹) = Complex.digamma s - Complex.digamma s₀`. -/
theorem digamma_sub_digamma_hasSum {s s₀ : ℂ} (hs : 0 < s.re) (hs₀ : 0 < s₀.re) :
    HasSum (fun k : ℕ => (s₀ + (k : ℂ))⁻¹ - (s + (k : ℂ))⁻¹)
      (Complex.digamma s - Complex.digamma s₀) := by
  let f : ℕ → ℂ := fun k => (s₀ + (k : ℂ))⁻¹ - (s + (k : ℂ))⁻¹
  have hsumm : Summable f := by
    have hbase : Summable (fun k : ℕ => ‖s - s₀‖ * (1 / (k : ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left ‖s - s₀‖
    refine Summable.of_norm_bounded_eventually_nat hbase ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hne0 : s₀ + (k : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    have hne : s + (k : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    have hident : f k = (s - s₀) / ((s₀ + (k : ℂ)) * (s + (k : ℂ))) := by
      dsimp [f]
      field_simp [hne0, hne]
      ring
    rw [hident, norm_div, norm_mul]
    have h1 : (k : ℝ) ≤ ‖s₀ + (k : ℂ)‖ := by
      calc
        (k : ℝ) ≤ s₀.re + (k : ℝ) := by linarith
        _ = (s₀ + (k : ℂ)).re := by simp
        _ ≤ ‖s₀ + (k : ℂ)‖ := Complex.re_le_norm _
    have h2 : (k : ℝ) ≤ ‖s + (k : ℂ)‖ := by
      calc
        (k : ℝ) ≤ s.re + (k : ℝ) := by linarith
        _ = (s + (k : ℂ)).re := by simp
        _ ≤ ‖s + (k : ℂ)‖ := Complex.re_le_norm _
    have hprod_le : (k : ℝ) ^ 2 ≤ ‖s₀ + (k : ℂ)‖ * ‖s + (k : ℂ)‖ := by
      rw [sq]
      exact mul_le_mul h1 h2 hk_pos.le (le_trans hk_pos.le h1)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hprod_le
  have ht1 := tendsto_log_sub_sum_digamma hs
  have ht0 := tendsto_log_sub_sum_digamma hs₀
  have hsub : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), f k) atTop
      (𝓝 (Complex.digamma s - Complex.digamma s₀)) := by
    have h := ht1.sub ht0
    refine h.congr fun n => ?_
    simp only [f, Finset.sum_sub_distrib]
    ring
  have hsum_nat : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), f k) atTop (𝓝 (∑' k, f k)) :=
    (hsumm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have heq : (∑' k, f k) = Complex.digamma s - Complex.digamma s₀ :=
    tendsto_nhds_unique hsum_nat hsub
  simpa [heq] using hsumm.hasSum

/-- Exact positive-term series representation of `archKernZeta r - archKernZeta 0`:
`archKernZeta r - archKernZeta 0 = ∑'_{k=0}^∞ (r/2)² / ((k + 1/4) * ((k + 1/4)² + (r/2)²))`. -/
theorem archKernZeta_sub_zero_hasSum (r : ℝ) :
    HasSum
      (fun k : ℕ => (r / 2) ^ 2 / (((k : ℝ) + 1 / 4) * (((k : ℝ) + 1 / 4) ^ 2 + (r / 2) ^ 2)))
      (archKernZeta r - archKernZeta 0) := by
  set s : ℂ := (1 / 4 : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I
  set s₀ : ℂ := (1 / 4 : ℂ)
  have hs : 0 < s.re := by simp [s]
  have hs₀ : 0 < s₀.re := by simp [s₀]
  have hC := digamma_sub_digamma_hasSum hs hs₀
  have hR := Complex.reCLM.hasSum hC
  have htarget : Complex.reCLM (Complex.digamma s - Complex.digamma s₀) =
      archKernZeta r - archKernZeta 0 := by
    unfold archKernZeta
    have h0 : (1 / 4 : ℂ) + (((0 : ℝ) / 2 : ℝ) : ℂ) * Complex.I = s₀ := by simp [s₀]
    rw [h0]
    simp [s, s₀, Complex.reCLM_apply]
  rw [htarget] at hR
  refine hR.congr_fun fun k => ?_
  set a : ℝ := (k : ℝ) + 1 / 4
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hden_pos : 0 < a ^ 2 + (r / 2) ^ 2 := by positivity
  have h1 : ((s₀ + (k : ℂ))⁻¹).re = 1 / a := by
    have heq : s₀ + (k : ℂ) = (a : ℂ) := by dsimp [s₀, a]; push_cast; ring
    rw [heq, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  have h2 : ((s + (k : ℂ))⁻¹).re = a / (a ^ 2 + (r / 2) ^ 2) := by
    have hre : (s + (k : ℂ)).re = a := by simp [s, a]; ring
    have him : (s + (k : ℂ)).im = r / 2 := by simp [s]
    rw [Complex.inv_re, Complex.normSq_apply, hre, him]
    ring_nf
  change _ = ((s₀ + (k : ℂ))⁻¹ - (s + (k : ℂ))⁻¹).re
  rw [Complex.sub_re, h1, h2]
  field_simp [ha_pos.ne', hden_pos.ne']
  ring

end DigammaGaussSeries

section ArchKernZetaProperties

/-- Global minimum of `archKernZeta`: `archKernZeta 0 ≤ archKernZeta r` for every `r : ℝ`. -/
theorem archKernZeta_ge_zero (r : ℝ) : archKernZeta 0 ≤ archKernZeta r := by
  have hsum := archKernZeta_sub_zero_hasSum r
  have hnonneg : 0 ≤ archKernZeta r - archKernZeta 0 :=
    hsum.nonneg fun k => by positivity
  linarith

/-- Concrete global lower bound: `-6 ≤ archKernZeta r` for every `r : ℝ`. -/
theorem neg_six_le_archKernZeta (r : ℝ) : (-6 : ℝ) ≤ archKernZeta r :=
  le_trans neg_six_le_archKernZeta_zero (archKernZeta_ge_zero r)

/-- Explicit harmonic-number lower bound on `archKernZeta r - archKernZeta 0`:
for every `N : ℕ` and every `r : ℝ` with `2 * N ≤ |r|`,
`(1 / 2) * harmonic N ≤ archKernZeta r - archKernZeta 0`. -/
theorem archKernZeta_sub_zero_ge_half_harmonic (N : ℕ) {r : ℝ} (hr : 2 * (N : ℝ) ≤ |r|) :
    (1 / 2 : ℝ) * (harmonic N : ℝ) ≤ archKernZeta r - archKernZeta 0 := by
  have hsum := archKernZeta_sub_zero_hasSum r
  have hpart :
      ∑ k ∈ Finset.range N,
          (r / 2) ^ 2 / (((k : ℝ) + 1 / 4) * (((k : ℝ) + 1 / 4) ^ 2 + (r / 2) ^ 2)) ≤
        archKernZeta r - archKernZeta 0 :=
    sum_le_hasSum (Finset.range N) (fun k _ => by positivity) hsum
  refine le_trans ?_ hpart
  have hharm : (harmonic N : ℝ) = ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) := by
    rw [harmonic]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_div]
  rw [hharm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk_lt : k < N := Finset.mem_range.mp hk
  have hk_le_N : (k : ℝ) + 1 / 4 ≤ (N : ℝ) := by
    have hk1 : (k + 1 : ℕ) ≤ N := hk_lt
    have hk1R : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk1
    linarith
  have hN_le_y : (N : ℝ) ≤ |r / 2| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have ha_le_y : (k : ℝ) + 1 / 4 ≤ |r / 2| := le_trans hk_le_N hN_le_y
  have hy_pos : 0 < |r / 2| := lt_of_lt_of_le (by positivity) ha_le_y
  have hy_sq_pos : 0 < (r / 2) ^ 2 := by
    rw [← sq_abs]
    exact sq_pos_of_pos hy_pos
  have ha_sq_le : ((k : ℝ) + 1 / 4) ^ 2 ≤ (r / 2) ^ 2 := by
    rw [← sq_abs (r / 2)]
    exact pow_le_pow_left₀ (by positivity) ha_le_y 2
  have hden_le : ((k : ℝ) + 1 / 4) ^ 2 + (r / 2) ^ 2 ≤ 2 * (r / 2) ^ 2 := by linarith
  have h1 :
      (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1)) ≤
        1 / (2 * ((k : ℝ) + 1 / 4)) := by
    have hmul : 2 * ((k : ℝ) + 1 / 4) ≤ 2 * ((k : ℝ) + 1) := by linarith
    calc
      (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1)) = 1 / (2 * ((k : ℝ) + 1)) := by
        field_simp
      _ ≤ 1 / (2 * ((k : ℝ) + 1 / 4)) := one_div_le_one_div_of_le (by positivity) hmul
  have h2 :
      1 / (2 * ((k : ℝ) + 1 / 4)) ≤
        (r / 2) ^ 2 / (((k : ℝ) + 1 / 4) * (((k : ℝ) + 1 / 4) ^ 2 + (r / 2) ^ 2)) := by
    have hmul_den :
        ((k : ℝ) + 1 / 4) * (((k : ℝ) + 1 / 4) ^ 2 + (r / 2) ^ 2) ≤
          2 * ((k : ℝ) + 1 / 4) * (r / 2) ^ 2 := by
      nlinarith [show (0 : ℝ) < (k : ℝ) + 1 / 4 by positivity]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact le_trans h1 h2

/-- High-frequency unboundedness of `archKernZeta`: for EVERY threshold `C : ℝ`, there exists
`R ≥ 0` such that `C ≤ archKernZeta r` whenever `R ≤ |r|`. -/
theorem exists_archKernZeta_ge (C : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ r : ℝ, R ≤ |r| → C ≤ archKernZeta r := by
  let T : ℝ := 2 * max 0 (C - archKernZeta 0)
  let N : ℕ := ⌈Real.exp T⌉₊
  refine ⟨2 * (N : ℝ), by positivity, fun r hr => ?_⟩
  have hharm := archKernZeta_sub_zero_ge_half_harmonic N hr
  have hlog : Real.log ((N + 1 : ℕ) : ℝ) ≤ (harmonic N : ℝ) := log_add_one_le_harmonic N
  have hT_le_log : T ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have hceil : Real.exp T ≤ (N : ℝ) := Nat.le_ceil (Real.exp T)
    have hN_le : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
    linarith
  have hC_sub : C - archKernZeta 0 ≤ (1 / 2 : ℝ) * T := by
    dsimp [T]
    linarith [le_max_right (0 : ℝ) (C - archKernZeta 0)]
  linarith

/-- Continuity of `archKernZeta` on `ℝ`, proved from holomorphicity and nonvanishing of
`Complex.Gamma` on `{s : ℂ | 0 < s.re}`. -/
theorem archKernZeta_continuous : Continuous archKernZeta := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hGamma_diff : DifferentiableOn ℂ Complex.Gamma {s : ℂ | 0 < s.re} := fun s hs =>
    (Complex.differentiableAt_Gamma s fun m hm => by
      have hs' : 0 < s.re := hs
      have hre := congrArg Complex.re hm
      simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
  have hderiv_cont : ContinuousOn (deriv Complex.Gamma) {s : ℂ | 0 < s.re} :=
    (hGamma_diff.deriv hU).continuousOn
  have hGamma_cont : ContinuousOn Complex.Gamma {s : ℂ | 0 < s.re} :=
    hGamma_diff.continuousOn
  have hdigamma_cont : ContinuousOn Complex.digamma {s : ℂ | 0 < s.re} := by
    have hEq : Complex.digamma = fun s => deriv Complex.Gamma s / Complex.Gamma s := rfl
    rw [hEq]
    refine hderiv_cont.div hGamma_cont fun s hs => ?_
    exact Complex.Gamma_ne_zero fun m hm => by
      have hs' : 0 < s.re := hs
      have hre := congrArg Complex.re hm
      simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
  let γ : ℝ → ℂ := fun r => (1 / 4 : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_mem : ∀ r : ℝ, γ r ∈ {s : ℂ | 0 < s.re} := fun r => by simp [γ]
  have hcomp : Continuous (fun r : ℝ => Complex.digamma (γ r)) :=
    hdigamma_cont.comp_continuous hγ_cont hγ_mem
  unfold archKernZeta
  exact (Complex.continuous_re.comp hcomp).sub continuous_const

/-- Linear growth upper bound on `|archKernZeta r|` via AM–GM on the positive-term Gauss series:
there exist `A ≥ 0`, `B ≥ 0` such that `|archKernZeta r| ≤ A + B * |r|` for every `r : ℝ`. -/
theorem exists_abs_archKernZeta_le_linear :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ r : ℝ, |archKernZeta r| ≤ A + B * |r| := by
  have hsumm_inv : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1 / 4) ^ 2) := by
    have hbase : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have hfin : Summable (fun k : ℕ => if k = 0 then (16 : ℝ) else (0 : ℝ)) :=
      summable_of_ne_finset_zero (s := {0}) fun k hk => by
        simp at hk; simp [hk]
    have hdom_sum : Summable (fun k : ℕ => if k = 0 then (16 : ℝ) else (1 : ℝ) / (k : ℝ) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_)
        (hfin.add hbase)
      by_cases hk : k = 0
      · subst hk; simp
      · simp [hk]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hdom_sum
    by_cases hk : k = 0
    · subst hk; norm_num
    · simp only [hk, ↓reduceIte]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ hk_pos.le (by linarith) 2)
  set S : ℝ := ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1 / 4) ^ 2
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun _ => by positivity
  refine ⟨|archKernZeta 0|, S / 4, abs_nonneg _, by positivity, fun r => ?_⟩
  have hsum := archKernZeta_sub_zero_hasSum r
  have hupper_sum : HasSum (fun k : ℕ => (|r| / 4) * ((1 : ℝ) / ((k : ℝ) + 1 / 4) ^ 2))
      ((|r| / 4) * S) :=
    hsumm_inv.hasSum.mul_left (|r| / 4)
  have hterm_le : ∀ k : ℕ,
      (r / 2) ^ 2 / (((k : ℝ) + 1 / 4) * (((k : ℝ) + 1 / 4) ^ 2 + (r / 2) ^ 2)) ≤
        (|r| / 4) * ((1 : ℝ) / ((k : ℝ) + 1 / 4) ^ 2) := by
    intro k
    set a : ℝ := (k : ℝ) + 1 / 4
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hamgm : 2 * a * |r / 2| ≤ a ^ 2 + (r / 2) ^ 2 := by
      have hsq : 0 ≤ (a - |r / 2|) ^ 2 := sq_nonneg _
      have habs_sq : |r / 2| ^ 2 = (r / 2) ^ 2 := sq_abs (r / 2)
      nlinarith
    have hmul : 2 * a ^ 2 * |r / 2| ≤ a * (a ^ 2 + (r / 2) ^ 2) := by
      nlinarith
    have hden_pos : 0 < a * (a ^ 2 + (r / 2) ^ 2) := by positivity
    have hrew : (|r| / 4) * (1 / a ^ 2) = |r / 2| / (2 * a ^ 2) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      field_simp [ha_pos.ne']
      ring
    rw [hrew, div_le_div_iff₀ hden_pos (by positivity)]
    have habs_sq : (r / 2) ^ 2 = |r / 2| * |r / 2| := by rw [← sq, sq_abs]
    rw [habs_sq]
    nlinarith [abs_nonneg (r / 2)]
  have hdiff_le : archKernZeta r - archKernZeta 0 ≤ (S / 4) * |r| := by
    have hle := hasSum_le hterm_le hsum hupper_sum
    linarith
  have hdiff_nonneg : 0 ≤ archKernZeta r - archKernZeta 0 :=
    sub_nonneg.mpr (archKernZeta_ge_zero r)
  have habs_sub : |archKernZeta r| ≤ |archKernZeta 0| + |archKernZeta r - archKernZeta 0| := by
    have h := abs_add_le (archKernZeta 0) (archKernZeta r - archKernZeta 0)
    simpa [add_sub_cancel] using h
  rw [abs_of_nonneg hdiff_nonneg] at habs_sub
  linarith

end ArchKernZetaProperties

section TentFourierDecay

/-- Exact closed-form evaluation of the Fourier transform of the tent function `tentFn L` for
`0 ≤ L` and `r ≠ 0`:
`poleEval (tentFn L)_ℂ (-r * I) = 2 * (1 - cos (r * L)) / r ^ 2`. -/
theorem poleEval_tentFn_eq {L r : ℝ} (hL : 0 ≤ L) (hr : r ≠ 0) :
    poleEval (fun x => (tentFn L x : ℂ)) (-(r : ℂ) * Complex.I) =
      ((2 * (1 - Real.cos (r * L)) / r ^ 2 : ℝ) : ℂ) := by
  unfold poleEval
  have hcont : Continuous (fun x : ℝ =>
      (tentFn L x : ℂ) * Complex.exp (-(r : ℂ) * Complex.I * (x : ℂ))) := by
    exact (Complex.continuous_ofReal.comp (tentFn_continuous L)).mul (by fun_prop)
  have hind : ∫ x : ℝ, (tentFn L x : ℂ) * Complex.exp (-(r : ℂ) * Complex.I * (x : ℂ)) =
      ∫ x in (-L)..L, (tentFn L x : ℂ) * Complex.exp (-(r : ℂ) * Complex.I * (x : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by linarith),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Icc]
    congr 1 with x
    by_cases hx : x ∈ Set.Icc (-L) L
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, tentFn_eq_zero_of_notMem_Icc hx]
  rw [hind]
  have hsplit :
      ∫ x in (-L)..L, (tentFn L x : ℂ) * Complex.exp (-(r : ℂ) * Complex.I * (x : ℂ)) =
        (∫ x in (-L)..0, (tentFn L x : ℂ) * Complex.exp (-(r : ℂ) * Complex.I * (x : ℂ))) +
          (∫ x in (0 : ℝ)..L, (tentFn L x : ℂ) * Complex.exp (-(r : ℂ) * Complex.I * (x : ℂ))) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-L) 0) (hcont.intervalIntegrable 0 L)).symm
  rw [hsplit]
  -- Fold the left half `[-L, 0]` onto `[0, L]` via `x ↦ -x`:
  have hleft :
      ∫ x in (-L)..0, (tentFn L x : ℂ) * Complex.exp (-(r : ℂ) * Complex.I * (x : ℂ)) =
        ∫ x in (0 : ℝ)..L, (tentFn L x : ℂ) * Complex.exp ((r : ℂ) * Complex.I * (x : ℂ)) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun x : ℝ => (tentFn L x : ℂ) * Complex.exp (-(r : ℂ) * Complex.I * (x : ℂ)))
      (a := (0 : ℝ)) (b := L)
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [tentFn_even]
    congr 2
    push_cast
    ring
  rw [hleft]
  have hcont_pos : Continuous (fun x : ℝ =>
      (tentFn L x : ℂ) * Complex.exp ((r : ℂ) * Complex.I * (x : ℂ))) :=
    (Complex.continuous_ofReal.comp (tentFn_continuous L)).mul (by fun_prop)
  rw [← intervalIntegral.integral_add (hcont_pos.intervalIntegrable 0 L)
    (hcont.intervalIntegrable 0 L)]
  have hreal_integrand :
      ∫ x in (0 : ℝ)..L,
          ((tentFn L x : ℂ) * Complex.exp ((r : ℂ) * Complex.I * (x : ℂ)) +
            (tentFn L x : ℂ) * Complex.exp (-(r : ℂ) * Complex.I * (x : ℂ))) =
        ∫ x in (0 : ℝ)..L, ((2 * (L - x) * Real.cos (r * x) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hL] at hx
    have htent : tentFn L x = L - x := by
      unfold tentFn
      rw [abs_of_nonneg hx.1, max_eq_right (by linarith [hx.2])]
    rw [htent]
    have hcos :
        Complex.exp ((r : ℂ) * Complex.I * (x : ℂ)) +
          Complex.exp (-(r : ℂ) * Complex.I * (x : ℂ)) =
            ((2 * Real.cos (r * x) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
      push_cast
      have h1 : (r : ℂ) * Complex.I * (x : ℂ) = (r : ℂ) * (x : ℂ) * Complex.I := by ring
      have h2 : -(r : ℂ) * Complex.I * (x : ℂ) = -((r : ℂ) * (x : ℂ)) * Complex.I := by ring
      rw [h1, h2, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
    calc
      ((L - x : ℝ) : ℂ) * Complex.exp ((r : ℂ) * Complex.I * (x : ℂ)) +
          ((L - x : ℝ) : ℂ) * Complex.exp (-(r : ℂ) * Complex.I * (x : ℂ))
        = ((L - x : ℝ) : ℂ) *
            (Complex.exp ((r : ℂ) * Complex.I * (x : ℂ)) +
              Complex.exp (-(r : ℂ) * Complex.I * (x : ℂ))) := by ring
      _ = ((L - x : ℝ) : ℂ) * ((2 * Real.cos (r * x) : ℝ) : ℂ) := by rw [hcos]
      _ = ((2 * (L - x) * Real.cos (r * x) : ℝ) : ℂ) := by push_cast; ring
  rw [hreal_integrand, intervalIntegral.integral_ofReal]
  congr 1
  -- Fundamental Theorem of Calculus on `[0, L]`:
  let G : ℝ → ℝ := fun x =>
    2 * ((L - x) * Real.sin (r * x) / r - Real.cos (r * x) / r ^ 2)
  have hG_deriv : ∀ x ∈ Set.uIcc 0 L, HasDerivAt G (2 * (L - x) * Real.cos (r * x)) x := by
    intro x _
    have hrx : HasDerivAt (fun t : ℝ => r * t) r x := by
      simpa using (hasDerivAt_id x).const_mul r
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (r * t)) (Real.cos (r * x) * r) x :=
      (Real.hasDerivAt_sin (r * x)).comp x hrx
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (r * t)) (-Real.sin (r * x) * r) x :=
      (Real.hasDerivAt_cos (r * x)).comp x hrx
    have hLx : HasDerivAt (fun t : ℝ => L - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub L
    have hterm1 :
        HasDerivAt (fun t : ℝ => (L - t) * Real.sin (r * t) / r)
          (((-1) * Real.sin (r * x) + (L - x) * (Real.cos (r * x) * r)) / r) x :=
      (hLx.mul hsin).div_const r
    have hterm2 :
        HasDerivAt (fun t : ℝ => Real.cos (r * t) / r ^ 2)
          ((-Real.sin (r * x) * r) / r ^ 2) x :=
      hcos.div_const (r ^ 2)
    have hfull := (hterm1.sub hterm2).const_mul 2
    refine hfull.congr_deriv ?_
    field_simp [hr]
    ring
  have hint_real : IntervalIntegrable (fun x : ℝ => 2 * (L - x) * Real.cos (r * x)) volume 0 L :=
    (by fun_prop : Continuous fun x : ℝ => 2 * (L - x) * Real.cos (r * x)).intervalIntegrable 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint_real]
  dsimp [G]
  simp only [sub_self, zero_mul, zero_div, zero_sub, mul_zero, Real.sin_zero, Real.cos_zero]
  field_simp [hr]
  ring

/-- `O(1 / r^2)` decay of the tent Fourier transform for `0 ≤ L` and `r ≠ 0`:
`‖poleEval (tentFn L)_ℂ (-r * I)‖ ≤ 4 / r ^ 2`. -/
theorem norm_poleEval_tentFn_le {L r : ℝ} (hL : 0 ≤ L) (hr : r ≠ 0) :
    ‖poleEval (fun x => (tentFn L x : ℂ)) (-(r : ℂ) * Complex.I)‖ ≤ 4 / r ^ 2 := by
  rw [poleEval_tentFn_eq hL hr, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (sq_pos_of_ne_zero hr)]
  have hcos : |Real.cos (r * L)| ≤ 1 := Real.abs_cos_le_one (r * L)
  have hnum : |2 * (1 - Real.cos (r * L))| ≤ 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |1 - Real.cos (r * L)| ≤ 2 := by
      rw [abs_le]
      have hc := abs_le.mp hcos
      constructor <;> linarith
    linarith
  exact div_le_div_of_nonneg_right hnum (sq_nonneg r)

/-- `O(1 / r^2)` decay of the cosine-modulated tent Fourier transform for `0 ≤ L` and
`|r| ≥ 2 * |ω| + 1`: `‖poleEval (modulatedTent L ω)_ℂ (-r * I)‖ ≤ 16 / r ^ 2`. -/
theorem norm_poleEval_modulatedTent_le {L ω r : ℝ} (hL : 0 ≤ L) (hr : 2 * |ω| + 1 ≤ |r|) :
    ‖poleEval (fun x => (modulatedTent L ω x : ℂ)) (-(r : ℂ) * Complex.I)‖ ≤ 16 / r ^ 2 := by
  have hr_pos : 0 < |r| := by linarith [abs_nonneg ω]
  have hr_ne : r ≠ 0 := abs_pos.mp hr_pos
  have hminus_ge : |r| / 2 ≤ |r - ω| := by
    have htri := abs_sub_abs_le_abs_sub r ω
    linarith
  have hplus_ge : |r| / 2 ≤ |r + ω| := by
    have htri := abs_sub_abs_le_abs_sub r (-ω)
    rw [sub_neg_eq_add, abs_neg] at htri
    linarith
  have hminus_ne : r - ω ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hminus_ge)
  have hplus_ne : r + ω ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hplus_ge)
  have hminus_sq : r ^ 2 / 4 ≤ (r - ω) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hminus_ge 2
    rw [sq_abs] at hsq
    have hrew : (|r| / 2) ^ 2 = r ^ 2 / 4 := by rw [div_pow, sq_abs]; norm_num
    linarith
  have hplus_sq : r ^ 2 / 4 ≤ (r + ω) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hplus_ge 2
    rw [sq_abs] at hsq
    have hrew : (|r| / 2) ^ 2 = r ^ 2 / 4 := by rw [div_pow, sq_abs]; norm_num
    linarith
  rw [poleEval_modulatedTent L ω r, ← poleEval_eq_fourier, ← poleEval_eq_fourier, norm_mul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  have htri := norm_add_le
    (poleEval (fun x : ℝ => (tentFn L x : ℂ)) (-((r - ω : ℝ) : ℂ) * Complex.I))
    (poleEval (fun x : ℝ => (tentFn L x : ℂ)) (-((r + ω : ℝ) : ℂ) * Complex.I))
  have hb1 : ‖poleEval (fun x : ℝ => (tentFn L x : ℂ)) (-((r - ω : ℝ) : ℂ) * Complex.I)‖ ≤
      16 / r ^ 2 := by
    refine le_trans (norm_poleEval_tentFn_le hL hminus_ne) ?_
    calc
      4 / (r - ω) ^ 2 ≤ 4 / (r ^ 2 / 4) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hminus_sq
      _ = 16 / r ^ 2 := by field_simp [hr_ne]; ring
  have hb2 : ‖poleEval (fun x : ℝ => (tentFn L x : ℂ)) (-((r + ω : ℝ) : ℂ) * Complex.I)‖ ≤
      16 / r ^ 2 := by
    refine le_trans (norm_poleEval_tentFn_le hL hplus_ne) ?_
    calc
      4 / (r + ω) ^ 2 ≤ 4 / (r ^ 2 / 4) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hplus_sq
      _ = 16 / r ^ 2 := by field_simp [hr_ne]; ring
  linarith

/-- Unconditional integrability (`hint_k`) of `archKernZeta r * ‖poleEval (modulatedTent L ω)_ℂ (-r * I)‖^2`
for every `L ≥ 0` and every `ω : ℝ`. -/
theorem integrable_archKernZeta_mul_norm_poleEval_modulatedTent_sq {L : ℝ} (hL : 0 ≤ L) (ω : ℝ) :
    Integrable (fun r : ℝ =>
      archKernZeta r * ‖poleEval (fun x => (modulatedTent L ω x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2) := by
  let g : ℝ → ℝ := fun r =>
    archKernZeta r * ‖poleEval (fun x => (modulatedTent L ω x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2
  have hf_int : Integrable (fun x : ℝ => (modulatedTent L ω x : ℂ)) :=
    integrable_ofReal_of_support_Icc (modulatedTent L ω)
      (fun x hx => modulatedTent_eq_zero_of_notMem_Icc hx)
      (modulatedTent_continuous L ω).aestronglyMeasurable
      ((modulatedTent_continuous L ω).pow 2).continuousOn.integrableOn_Icc
  have hpole_cont : Continuous (fun r : ℝ =>
      poleEval (fun x => (modulatedTent L ω x : ℂ)) (-(r : ℂ) * Complex.I)) := by
    have hEq : (fun r : ℝ =>
        poleEval (fun x => (modulatedTent L ω x : ℂ)) (-(r : ℂ) * Complex.I)) =
        (fun r : ℝ => 𝓕 (fun x : ℝ => (modulatedTent L ω x : ℂ)) (r / (2 * Real.pi))) := by
      ext r; exact poleEval_eq_fourier _ r
    rw [hEq]
    have hF_cont : Continuous (𝓕 (fun x : ℝ => (modulatedTent L ω x : ℂ))) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf_int
    exact hF_cont.comp (continuous_id.div_const (2 * Real.pi))
  have hg_cont : Continuous g :=
    archKernZeta_continuous.mul ((hpole_cont.norm).pow 2)
  obtain ⟨A, B, hA, hB, hlin⟩ := exists_abs_archKernZeta_le_linear
  let R₀ : ℝ := 2 * |ω| + 1
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith [abs_nonneg ω]
  have hR₀_ge_one : 1 ≤ R₀ := by dsimp [R₀]; linarith [abs_nonneg ω]
  -- Integrability on `[-R₀, R₀]` by continuity:
  have hint_mid : IntegrableOn g (Set.Icc (-R₀) R₀) volume :=
    hg_cont.continuousOn.integrableOn_Icc
  -- Integrability on `(R₀, ∞)` by comparison with `C / r^3`:
  have htail_bound : ∀ r : ℝ, R₀ ≤ |r| → ‖g r‖ ≤ 256 * (A + B) * |r| ^ (-3 : ℝ) := by
    intro r hr
    have hr_ge_one : 1 ≤ |r| := le_trans hR₀_ge_one hr
    have hr_pos : 0 < |r| := lt_of_lt_of_le zero_lt_one hr_ge_one
    have hk := hlin r
    have hp := norm_poleEval_modulatedTent_le hL hr
    have hp2 :
        ‖poleEval (fun x => (modulatedTent L ω x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2 ≤
          256 / r ^ 4 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hp 2
      have hrew : (16 / r ^ 2) ^ 2 = 256 / r ^ 4 := by ring
      linarith
    have hlin_r : A + B * |r| ≤ (A + B) * |r| := by
      have hA_le : A ≤ A * |r| := by nlinarith
      linarith
    have hr4 : r ^ 4 = |r| ^ 4 := by
      have : r ^ 4 = (r ^ 2) ^ 2 := by ring
      rw [this, ← sq_abs r]
      ring
    have hrpow : |r| ^ (-3 : ℝ) = 1 / |r| ^ 3 := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_pos.le,
        Real.rpow_natCast, one_div]
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sq_nonneg ‖poleEval (fun x => (modulatedTent L ω x : ℂ)) (-(r : ℂ) * Complex.I)‖)]
    calc
      |archKernZeta r| *
          ‖poleEval (fun x => (modulatedTent L ω x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2
        ≤ (A + B * |r|) * (256 / r ^ 4) :=
          mul_le_mul hk hp2 (sq_nonneg _) (by positivity)
      _ ≤ ((A + B) * |r|) * (256 / |r| ^ 4) := by
          rw [hr4]
          exact mul_le_mul_of_nonneg_right hlin_r (by positivity)
      _ = 256 * (A + B) * (1 / |r| ^ 3) := by
          field_simp [hr_pos.ne']
      _ = 256 * (A + B) * |r| ^ (-3 : ℝ) := by rw [hrpow]
  have hint_pos_tail : IntegrableOn g (Set.Ioi R₀) volume := by
    have hdom : IntegrableOn (fun r : ℝ => 256 * (A + B) * r ^ (-3 : ℝ)) (Set.Ioi R₀) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hR₀_pos).const_mul _
    refine hdom.mono' hg_cont.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with r hr
    simp only [Set.mem_Ioi] at hr
    have hr_abs : |r| = r := abs_of_pos (lt_trans hR₀_pos hr)
    have hle := htail_bound r (by rw [hr_abs]; exact hr.le)
    rwa [hr_abs] at hle
  -- Integrability on `(-∞, -R₀)` by symmetry `r ↦ -r`:
  have hint_neg_tail : IntegrableOn g (Set.Iio (-R₀)) volume := by
    have hdom_pos : IntegrableOn (fun r : ℝ => 256 * (A + B) * r ^ (-3 : ℝ)) (Set.Ioi R₀) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hR₀_pos).const_mul _
    have hdom_neg :
        IntegrableOn (fun r : ℝ => 256 * (A + B) * (-r) ^ (-3 : ℝ)) (Set.Iio (-R₀)) volume := by
      have hind_pos :
          Integrable ((Set.Ioi R₀).indicator (fun r : ℝ => 256 * (A + B) * r ^ (-3 : ℝ))) volume :=
        hdom_pos.integrable_indicator measurableSet_Ioi
      have hind_neg :
          Integrable (fun r : ℝ =>
            (Set.Ioi R₀).indicator (fun t : ℝ => 256 * (A + B) * t ^ (-3 : ℝ)) (-r)) volume :=
        hind_pos.comp_neg
      have hEq :
          (fun r : ℝ => (Set.Ioi R₀).indicator (fun t : ℝ => 256 * (A + B) * t ^ (-3 : ℝ)) (-r)) =
            (Set.Iio (-R₀)).indicator (fun r : ℝ => 256 * (A + B) * (-r) ^ (-3 : ℝ)) := by
        ext r
        by_cases hr : r < -R₀
        · have h1 : -r ∈ Set.Ioi R₀ := by simp only [Set.mem_Ioi]; linarith
          have h2 : r ∈ Set.Iio (-R₀) := hr
          simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        · have h1 : -r ∉ Set.Ioi R₀ := by simp only [Set.mem_Ioi]; linarith
          have h2 : r ∉ Set.Iio (-R₀) := hr
          simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      rw [hEq, integrable_indicator_iff measurableSet_Iio] at hind_neg
      exact hind_neg
    refine hdom_neg.mono' hg_cont.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Iio]
    filter_upwards with r hr
    simp only [Set.mem_Iio] at hr
    have hr_abs : |r| = -r := abs_of_neg (by linarith)
    have hle := htail_bound r (by rw [hr_abs]; linarith)
    rwa [hr_abs] at hle
  -- Combine `(-∞, -R₀) ∪ [-R₀, R₀] ∪ (R₀, ∞) = ℝ`:
  have hunion : Set.Iio (-R₀) ∪ Set.Icc (-R₀) R₀ ∪ Set.Ioi R₀ = Set.univ := by
    ext r
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    by_cases h1 : r < -R₀
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : r ≤ R₀
      · exact Or.inl (Or.inr ⟨not_lt.mp h1, h2⟩)
      · exact Or.inr (not_le.mp h2)
  rw [← integrableOn_univ, ← hunion]
  exact (hint_neg_tail.union hint_mid).union hint_pos_tail

end TentFourierDecay

section UnconditionalWeilFormZeta

/-- **General Unconditional High-Frequency Positivity Directly on `HilbertPolya.weilFormZeta`**:
for EVERY prime cutoff `M : ℕ` and EVERY support radius `L > 0`, there exists a concrete
continuous, even, compactly supported nonzero function `f : ℝ → ℝ` on `[-L, L]` (namely
`modulatedTent L ω` for a sufficiently large modulation frequency `ω`) such that
`0 ≤ (weilFormZeta M f_ℂ f_ℂ).re` unconditionally, with ZERO abstract kernel, Plancherel, or
integrability hypotheses.

*Scope note:* this proves existence of a nonzero even high-frequency witness at every `(M, L)`;
it does NOT claim positivity for all `f ∈ L²([-L, L])` and does NOT imply the Riemann Hypothesis. -/
theorem exists_even_nonzero_weilFormZeta_nonneg (M : ℕ) {L : ℝ} (hL : 0 < L) :
    ∃ f : ℝ → ℝ,
      Continuous f ∧
      (∀ x, f (-x) = f x) ∧
      (∀ x, x ∉ Set.Icc (-L) L → f x = 0) ∧
      0 < ∫ x in Set.Icc (-L) L, (f x) ^ 2 ∧
      0 ≤ (weilFormZeta M (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re := by
  let c_lo : ℝ := archKernZeta 0
  let c_hi : ℝ := max c_lo (constSchurBoundZeta M L) + 1
  have hc_lt : c_lo < c_hi := by
    dsimp [c_hi]
    linarith [le_max_left c_lo (constSchurBoundZeta M L)]
  have hc_le : c_lo ≤ c_hi := hc_lt.le
  obtain ⟨R, hR_nonneg, hR_ge⟩ := exists_archKernZeta_ge c_hi
  let η : ℝ := 1 / (c_hi - c_lo)
  have hη_pos : 0 < η := div_pos zero_lt_one (sub_pos.mpr hc_lt)
  have hdom : constSchurBoundZeta M L ≤ c_hi - (c_hi - c_lo) * η := by
    have hmul : (c_hi - c_lo) * η = 1 := mul_one_div_cancel (sub_ne_zero.mpr hc_lt.ne')
    rw [hmul]
    dsimp [c_hi]
    linarith [le_max_right c_lo (constSchurBoundZeta M L)]
  obtain ⟨ω, hcont, heven, hsupp, hpos, hconc⟩ :=
    exists_even_nonzero_band_concentrated hL hR_nonneg hη_pos
  refine ⟨modulatedTent L ω, hcont, heven, hsupp, hpos, ?_⟩
  have hlo : ∀ r ∈ Set.Icc (-R) R, c_lo ≤ archKernZeta r := fun r _ => archKernZeta_ge_zero r
  have hhi : ∀ r, r ∉ Set.Icc (-R) R → c_hi ≤ archKernZeta r := fun r hr => by
    have hgt : R < |r| := lt_of_not_ge fun hle => hr (abs_le.mp hle)
    exact hR_ge r hgt.le
  exact weilFormZeta_re_nonneg_of_even_band_concentration M hc_le hlo hhi hdom
    (modulatedTent L ω) heven hsupp hcont.aestronglyMeasurable
    ((hcont.pow 2).continuousOn.integrableOn_Icc)
    (integrable_archKernZeta_mul_norm_poleEval_modulatedTent_sq hL.le ω) hconc

/-- **Headline Theorem — Unconditional Prime-Engaging Positivity Directly on
`HilbertPolya.weilFormZeta 2`**:
at `L = 9 / 25 > (log 2) / 2` and `M = 2`, where the prime `p = 2` is strictly active
(`0 < constSchurBoundZeta 2 (9 / 25) = 2 log 2 / √2 < 1`), there exists a continuous, even,
compactly supported nonzero function `f : ℝ → ℝ` on `[-(9 / 25), 9 / 25]` whose actual Riemann
zeta Weil quadratic form `(weilFormZeta 2 f_ℂ f_ℂ).re` is unconditionally nonnegative, with
ZERO abstract kernel, Plancherel, or integrability hypotheses.

*Scope note:* this proves existence of a prime-engaging nonzero even high-frequency witness on
`weilFormZeta 2`; it does NOT prove positivity for all `f ∈ L²([-(9/25), 9/25])` and does NOT
imply the Riemann Hypothesis. -/
theorem exists_prime_active_even_nonzero_weilFormZeta_nonneg :
    ∃ f : ℝ → ℝ,
      Continuous f ∧
      (∀ x, f (-x) = f x) ∧
      (∀ x, x ∉ Set.Icc (-(9 / 25 : ℝ)) (9 / 25) → f x = 0) ∧
      0 < ∫ x in Set.Icc (-(9 / 25 : ℝ)) (9 / 25), (f x) ^ 2 ∧
      0 ≤ (weilFormZeta 2 (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re :=
  exists_even_nonzero_weilFormZeta_nonneg 2 (by norm_num)

end UnconditionalWeilFormZeta

end HilbertPolya
