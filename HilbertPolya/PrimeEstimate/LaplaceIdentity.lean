import Challenge
import HilbertPolya.Analytic.RectResidue
import HilbertPolya.PrimeEstimate.PrimeRamp
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# `HilbertPolya.PrimeEstimate.LaplaceIdentity`

Laplace transform identity connecting the centered prime sum to the logarithmic derivative of the completed zeta function.
-/

open Complex MeasureTheory Filter Topology Set
open scoped ArithmeticFunction.vonMangoldt BigOperators LSeries.notation

namespace HilbertPolya.PrimeEstimateLaplace

/-- Prime ramp `G(y) = ∑_{1 ≤ n ≤ ⌊y⌋} Λ(n)(y/n - 1) - y log y + (1 + γ_E) y`,
definitionally identical to `HilbertPolya.primeRampG` (`HilbertPolya/PrimeEstimate/PrimeRamp.lean`)
and `c592e91e`'s `Formalism.StatementOC.Gz`. -/
noncomputable def rampG (y : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, Λ n * (y / (n : ℝ) - 1)) -
    y * Real.log y + (1 + Real.eulerMascheroniConstant) * y

/-- Auxiliary meromorphic multiplier `a(s) = s⁻¹ - 1 + (1 + γ_E) s + (1/2)(ψ(s/2) - log π)`
from `PrimeJacobi §3.1`. -/
noncomputable def primeAuxA (s : ℂ) : ℂ :=
  s⁻¹ - 1 + (1 + (Real.eulerMascheroniConstant : ℂ)) * s +
    (1 / 2 : ℂ) * (Complex.digamma (s / 2) - (Real.log Real.pi : ℂ))

/-- Laplace transform `I(s) = ∫_{t > 0} G(e^t) e^{-st} dt` (`PrimeJacobi §3.1`). -/
noncomputable def rampLaplace (s : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (rampG (Real.exp t) : ℂ) * Complex.exp (-s * (t : ℂ))

/-! ### Part 1: Elementary Exponential & Ramp Laplace Integrals -/

lemma integral_exp_sub_Ioi {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Ioi (0 : ℝ), ((Real.exp t : ℝ) : ℂ) * Complex.exp (-s * (t : ℂ)) = 1 / (s - 1) := by
  have ha : (-(s - 1)).re < 0 := by simp; linarith
  have heq : (fun t : ℝ => ((Real.exp t : ℝ) : ℂ) * Complex.exp (-s * (t : ℂ))) =
      fun t : ℝ => Complex.exp (-(s - 1) * (t : ℂ)) := by
    ext t
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; ring
  rw [heq, integral_exp_mul_complex_Ioi ha 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]

lemma integral_t_mul_exp_sub_Ioi {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Ioi (0 : ℝ), ((t * Real.exp t : ℝ) : ℂ) * Complex.exp (-s * (t : ℂ)) =
      1 / (s - 1) ^ 2 := by
  set a : ℂ := s - 1
  have ha_re : 0 < a.re := by simp [a]; linarith
  have ha_ne : a ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at ha_re; linarith
  let F : ℝ → ℂ := fun t => -((t : ℂ) / a + 1 / a ^ 2) * Complex.exp (-a * (t : ℂ))
  let f : ℝ → ℂ := fun t => (t : ℂ) * Complex.exp (-a * (t : ℂ))
  have hf_eq : (fun t : ℝ => ((t * Real.exp t : ℝ) : ℂ) * Complex.exp (-s * (t : ℂ))) = f := by
    ext t
    simp only [f, a, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc]
    congr 1
    rw [← Complex.exp_add]
    congr 1; ring
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (f t) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -((x : ℂ) / a + 1 / a ^ 2)) (-(1 / a)) t := by
      have hof : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      exact ((hof.div_const a).add_const (1 / a ^ 2)).neg
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (-a * (x : ℂ)))
        (Complex.exp (-a * (t : ℂ)) * (-a)) t := by
      have hof : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have hlin : HasDerivAt (fun x : ℝ => -a * (x : ℂ)) (-a * 1) t := hof.const_mul (-a)
      simpa [mul_one] using hlin.cexp
    have hprod := h1.mul h2
    convert hprod using 1
    dsimp [f]
    field_simp [ha_ne]
    ring
  have hnorm_bound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ Real.exp (-(a.re / 2) * t) * (2 / a.re) := by
    intro t ht
    have hnf : ‖f t‖ = t * Real.exp (-a.re * t) := by
      simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht,
        Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hnf]
    have hstep : (a.re / 2) * t ≤ Real.exp ((a.re / 2) * t) := by
      linarith [Real.add_one_le_exp ((a.re / 2) * t)]
    have hmul : t ≤ (2 / a.re) * Real.exp ((a.re / 2) * t) := by
      calc
        t = (2 / a.re) * ((a.re / 2) * t) := by field_simp [ha_re.ne']
        _ ≤ (2 / a.re) * Real.exp ((a.re / 2) * t) := mul_le_mul_of_nonneg_left hstep (by positivity)
    calc
      t * Real.exp (-a.re * t)
          ≤ ((2 / a.re) * Real.exp ((a.re / 2) * t)) * Real.exp (-a.re * t) :=
            mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = Real.exp (-(a.re / 2) * t) * (2 / a.re) := by
            rw [mul_assoc, ← Real.exp_add, mul_comm (2 / a.re)]
            congr 2; ring
  have hint : IntegrableOn f (Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (-(a.re / 2) * t) * (2 / a.re)) (Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(a.re / 2) < 0) 0).mul_const (2 / a.re)
    have hmeas : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))) := by
      refine Continuous.aestronglyMeasurable ?_
      dsimp [f]
      fun_prop
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hnorm_bound t (le_of_lt ht)
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun t : ℝ => (2 / (a.re * ‖a‖) + 1 / ‖a‖ ^ 2) * Real.exp (-(a.re / 2) * t))
        atTop (𝓝 0) := by
      have he : Tendsto (fun t : ℝ => Real.exp (-(a.re / 2) * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -(a.re / 2) < 0))
      have he' := he.const_mul (2 / (a.re * ‖a‖) + 1 / ‖a‖ ^ 2)
      rwa [mul_zero] at he'
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hexp : ‖Complex.exp (-a * (t : ℂ))‖ = Real.exp (-a.re * t) := by
      simp [Complex.norm_exp]
    have htri : ‖-((t : ℂ) / a + 1 / a ^ 2)‖ ≤ t / ‖a‖ + 1 / ‖a‖ ^ 2 := by
      rw [norm_neg]
      calc
        ‖(t : ℂ) / a + 1 / a ^ 2‖ ≤ ‖(t : ℂ) / a‖ + ‖1 / a ^ 2‖ := norm_add_le _ _
        _ = t / ‖a‖ + 1 / ‖a‖ ^ 2 := by
              simp [abs_of_nonneg ht]
    have hstep : (a.re / 2) * t ≤ Real.exp ((a.re / 2) * t) := by
      linarith [Real.add_one_le_exp ((a.re / 2) * t)]
    have ht_le : t * Real.exp (-a.re * t) ≤ (2 / a.re) * Real.exp (-(a.re / 2) * t) := by
      have hm : t ≤ (2 / a.re) * Real.exp ((a.re / 2) * t) := by
        calc
          t = (2 / a.re) * ((a.re / 2) * t) := by field_simp [ha_re.ne']
          _ ≤ (2 / a.re) * Real.exp ((a.re / 2) * t) := mul_le_mul_of_nonneg_left hstep (by positivity)
      calc
        t * Real.exp (-a.re * t)
            ≤ ((2 / a.re) * Real.exp ((a.re / 2) * t)) * Real.exp (-a.re * t) :=
              mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
        _ = (2 / a.re) * Real.exp (-(a.re / 2) * t) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have he_le : Real.exp (-a.re * t) ≤ Real.exp (-(a.re / 2) * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hnormF : ‖F t‖ = ‖-((t : ℂ) / a + 1 / a ^ 2)‖ * Real.exp (-a.re * t) := by
      simp only [F, norm_mul, hexp]
    rw [hnormF]
    calc
      ‖-((t : ℂ) / a + 1 / a ^ 2)‖ * Real.exp (-a.re * t)
          ≤ (t / ‖a‖ + 1 / ‖a‖ ^ 2) * Real.exp (-a.re * t) :=
            mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
      _ = (t * Real.exp (-a.re * t)) / ‖a‖ + (1 / ‖a‖ ^ 2) * Real.exp (-a.re * t) := by ring
      _ ≤ ((2 / a.re) * Real.exp (-(a.re / 2) * t)) / ‖a‖ +
            (1 / ‖a‖ ^ 2) * Real.exp (-(a.re / 2) * t) := by
            have ha_norm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
            gcongr
      _ = (2 / (a.re * ‖a‖) + 1 / ‖a‖ ^ 2) * Real.exp (-(a.re / 2) * t) := by
            field_simp [ha_re.ne', (norm_pos_iff.mpr ha_ne).ne']
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [hf_eq, hI]
  simp [F, a]

/-- Single prime-ramp Laplace integral for `n ≥ 1` and `1 < s.re`:
`∫_{t > 0} max(e^t / n - 1, 0) e^{-st} dt = n^{-s} / (s (s - 1))`. -/
lemma integral_single_ramp_Ioi {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Ioi (0 : ℝ), ((max (Real.exp t / (n : ℝ) - 1) 0 : ℝ) : ℂ) *
        Complex.exp (-s * (t : ℂ)) =
      (n : ℂ) ^ (-s) / (s * (s - 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  -- On `(0, ∞)`, `max(e^t/n - 1, 0)` vanishes for `t ≤ log n` and equals `e^t/n - 1` for `t > log n`.
  have hzero : ∀ t ∈ Ioi (0 : ℝ), t ∉ Ioi (Real.log (n : ℝ)) →
      ((max (Real.exp t / (n : ℝ) - 1) 0 : ℝ) : ℂ) * Complex.exp (-s * (t : ℂ)) = 0 := by
    intro t _ ht
    rw [mem_Ioi, not_lt] at ht
    have hle : Real.exp t ≤ (n : ℝ) := by
      rw [← Real.exp_log hn_pos]
      exact Real.exp_le_exp.mpr ht
    have hsub : Real.exp t / (n : ℝ) - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_iff₀ hn_pos, one_mul]; exact hle
    simp [max_eq_right hsub]
  have hsub_set : Ioi (Real.log (n : ℝ)) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hlog_nonneg
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub_set
    (fun t ht => hzero t ht.1 ht.2)]
  have hcongr : EqOn
      (fun t : ℝ => ((max (Real.exp t / (n : ℝ) - 1) 0 : ℝ) : ℂ) * Complex.exp (-s * (t : ℂ)))
      (fun t : ℝ => ((n : ℂ)⁻¹ * Complex.exp (-(s - 1) * (t : ℂ))) - Complex.exp (-s * (t : ℂ)))
      (Ioi (Real.log (n : ℝ))) := by
    intro t ht
    rw [mem_Ioi] at ht
    have hge : (n : ℝ) ≤ Real.exp t := by
      rw [← Real.exp_log hn_pos]
      exact Real.exp_le_exp.mpr ht.le
    have hnonneg : 0 ≤ Real.exp t / (n : ℝ) - 1 := by
      rw [sub_nonneg, le_div_iff₀ hn_pos, one_mul]; exact hge
    dsimp only
    rw [max_eq_left hnonneg, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_exp,
      Complex.ofReal_natCast, Complex.ofReal_one, sub_mul, one_mul, div_eq_inv_mul, mul_assoc]
    congr 2
    rw [← Complex.exp_add]
    congr 1; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hint1 : IntegrableOn (fun t : ℝ => (n : ℂ)⁻¹ * Complex.exp (-(s - 1) * (t : ℂ)))
      (Ioi (Real.log (n : ℝ))) :=
    (integrableOn_exp_mul_complex_Ioi (by simp; linarith : (-(s - 1)).re < 0) _).const_mul _
  have hint2 : IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ))) (Ioi (Real.log (n : ℝ))) :=
    integrableOn_exp_mul_complex_Ioi (by simp; linarith : (-s).re < 0) _
  rw [integral_sub hint1 hint2, integral_const_mul,
    integral_exp_mul_complex_Ioi (by simp; linarith : (-(s - 1)).re < 0),
    integral_exp_mul_complex_Ioi (by simp; linarith : (-s).re < 0)]
  have hexp_s : Complex.exp (-s * ((Real.log (n : ℝ) : ℝ) : ℂ)) = (n : ℂ) ^ (-s) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne' : (n : ℂ) ≠ 0),
      ← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le, mul_comm]
  have hexp_s1 : Complex.exp (-(s - 1) * ((Real.log (n : ℝ) : ℝ) : ℂ)) =
      (n : ℂ) * (n : ℂ) ^ (-s) := by
    rw [show -(s - 1) * ((Real.log (n : ℝ) : ℝ) : ℂ) =
      ((Real.log (n : ℝ) : ℝ) : ℂ) + (-s * ((Real.log (n : ℝ) : ℝ) : ℂ)) by ring,
      Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hn_pos, Complex.ofReal_natCast, hexp_s]
  rw [hexp_s, hexp_s1]
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  field_simp [hs0, hs1, hn_ne]
  ring

/-! ### Part 2: Full Prime-Ramp Laplace Identity on `Re s > 1` -/

/-- Exact prime-ramp Laplace transform on `Re s > 1`:
`∫_{t > 0} G(e^t) e^{-st} dt = -(ζ'(s)/ζ(s)) / (s(s-1)) - 1/(s-1)^2 + (1+γ_E)/(s-1)`. -/
theorem laplace_primeRampLog_eq {s : ℂ} (hs : 1 < s.re) :
    rampLaplace s =
      -(deriv riemannZeta s / riemannZeta s) / (s * (s - 1)) -
        1 / (s - 1) ^ 2 + (1 + (Real.eulerMascheroniConstant : ℂ)) / (s - 1) := by
  have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  -- Define each summand `f n t = Λ(n) * max(e^t/n - 1, 0) * e^{-st}` for `n : ℕ`.
  let f : ℕ → ℝ → ℂ := fun n t =>
    if n = 0 then 0
    else ((Λ n * max (Real.exp t / (n : ℝ) - 1) 0 : ℝ) : ℂ) * Complex.exp (-s * (t : ℂ))
  -- Pointwise equality on `Ioi 0`: the `tsum` over `n` equals the finite ramp sum `Sz(e^t)`.
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      (∑' n : ℕ, f n t) =
        ((∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, Λ n * (Real.exp t / (n : ℝ) - 1) : ℝ) : ℂ) *
          Complex.exp (-s * (t : ℂ)) := by
    intro t ht
    have hy0 : 0 ≤ Real.exp t := (Real.exp_pos t).le
    rw [tsum_eq_sum (s := Finset.Icc 1 ⌊Real.exp t⌋₊)]
    · rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn.1)
      have hny : (n : ℝ) ≤ Real.exp t := le_trans (by exact_mod_cast hn.2) (Nat.floor_le hy0)
      have hnonneg : 0 ≤ Real.exp t / (n : ℝ) - 1 := by
        rw [sub_nonneg, le_div_iff₀ hn_pos, one_mul]; exact hny
      simp [f, hn0, max_eq_left hnonneg]
    · intro n hn
      by_cases hn0 : n = 0
      · simp [f, hn0]
      · rw [Finset.mem_Icc, not_and_or] at hn
        have hgt : ⌊Real.exp t⌋₊ < n := by omega
        have hyn : Real.exp t < (n : ℝ) := (Nat.floor_lt hy0).mp hgt
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
        have hnonpos : Real.exp t / (n : ℝ) - 1 ≤ 0 := by
          rw [sub_nonpos, div_le_iff₀ hn_pos, one_mul]; exact hyn.le
        simp [f, hn0, max_eq_right hnonpos]
  -- Integrability & `L¹` norm bound of each term `f n` on `Ioi 0`:
  have hf_int : ∀ n : ℕ, IntegrableOn (f n) (Ioi (0 : ℝ)) := by
    intro n
    by_cases hn0 : n = 0
    · simp [f, hn0]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
      have hdom : IntegrableOn (fun t : ℝ => (Λ n / (n : ℝ)) * Real.exp (-(s.re - 1) * t)) (Ioi (0 : ℝ)) :=
        (integrableOn_exp_mul_Ioi (by linarith : -(s.re - 1) < 0) 0).const_mul _
      have hmeas : AEStronglyMeasurable (f n) (volume.restrict (Ioi (0 : ℝ))) := by
        have hcont : Continuous (f n) := by
          simp only [f, hn0, ↓reduceIte]
          fun_prop
        exact hcont.aestronglyMeasurable
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      simp only [f, hn0, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero]
      have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
      have hm_le : max (Real.exp t / (n : ℝ) - 1) 0 ≤ Real.exp t / (n : ℝ) :=
        max_le (by linarith) (by positivity)
      rw [abs_of_nonneg hΛ, abs_of_nonneg (le_max_right _ _)]
      have hexp : Real.exp t * Real.exp (-s.re * t) = Real.exp (-(s.re - 1) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        Λ n * max (Real.exp t / (n : ℝ) - 1) 0 * Real.exp (-s.re * t)
            ≤ Λ n * (Real.exp t / (n : ℝ)) * Real.exp (-s.re * t) := by
              gcongr
        _ = (Λ n / (n : ℝ)) * (Real.exp t * Real.exp (-s.re * t)) := by ring
        _ = (Λ n / (n : ℝ)) * Real.exp (-(s.re - 1) * t) := by rw [hexp]
  -- Integral of `‖f n t‖` over `Ioi 0` is bounded by `Λ(n) * n^{-s.re} / (s.re - 1)`:
  have hf_norm_le : ∀ n : ℕ, ∫ t in Ioi (0 : ℝ), ‖f n t‖ ≤
      if n = 0 then 0 else Λ n * (n : ℝ) ^ (-s.re) / (s.re - 1) := by
    intro n
    by_cases hn0 : n = 0
    · simp [f, hn0]
    · simp only [hn0, ↓reduceIte]
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
      have hzero : ∀ t ∈ Ioi (0 : ℝ), t ∉ Ioi (Real.log (n : ℝ)) → ‖f n t‖ = 0 := by
        intro t _ ht
        rw [mem_Ioi, not_lt] at ht
        have hle : Real.exp t ≤ (n : ℝ) := by
          rw [← Real.exp_log hn_pos]; exact Real.exp_le_exp.mpr ht
        have hsub : Real.exp t / (n : ℝ) - 1 ≤ 0 := by
          rw [sub_nonpos, div_le_iff₀ hn_pos, one_mul]; exact hle
        simp [f, hn0, max_eq_right hsub]
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (Ioi_subset_Ioi hlog_nonneg) (fun t ht => hzero t ht.1 ht.2)]
      have hdom : IntegrableOn (fun t : ℝ => (Λ n / (n : ℝ)) * Real.exp (-(s.re - 1) * t))
          (Ioi (Real.log (n : ℝ))) :=
        (integrableOn_exp_mul_Ioi (by linarith : -(s.re - 1) < 0) _).const_mul _
      have hle_int : ∫ t in Ioi (Real.log (n : ℝ)), ‖f n t‖ ≤
          ∫ t in Ioi (Real.log (n : ℝ)), (Λ n / (n : ℝ)) * Real.exp (-(s.re - 1) * t) := by
        refine setIntegral_mono_on (IntegrableOn.mono_set (hf_int n).norm (Ioi_subset_Ioi hlog_nonneg)) hdom
          measurableSet_Ioi fun t _ => ?_
        simp only [f, hn0, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
          Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero]
        have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
        have hm_le : max (Real.exp t / (n : ℝ) - 1) 0 ≤ Real.exp t / (n : ℝ) :=
          max_le (by linarith) (by positivity)
        rw [abs_of_nonneg hΛ, abs_of_nonneg (le_max_right _ _)]
        have hexp : Real.exp t * Real.exp (-s.re * t) = Real.exp (-(s.re - 1) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          Λ n * max (Real.exp t / (n : ℝ) - 1) 0 * Real.exp (-s.re * t)
              ≤ Λ n * (Real.exp t / (n : ℝ)) * Real.exp (-s.re * t) := by gcongr
          _ = (Λ n / (n : ℝ)) * (Real.exp t * Real.exp (-s.re * t)) := by ring
          _ = (Λ n / (n : ℝ)) * Real.exp (-(s.re - 1) * t) := by rw [hexp]
      refine le_trans hle_int ?_
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(s.re - 1) < 0)]
      have hexp : Real.exp (-(s.re - 1) * Real.log (n : ℝ)) = (n : ℝ) * (n : ℝ) ^ (-s.re) := by
        rw [show -(s.re - 1) * Real.log (n : ℝ) = Real.log (n : ℝ) + (-s.re) * Real.log (n : ℝ) by ring,
          Real.exp_add, Real.exp_log hn_pos, Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
      rw [hexp, neg_div_neg_eq]
      have hsr : s.re - 1 ≠ 0 := by linarith
      exact le_of_eq (by field_simp [hn_pos.ne', hsr])
  have hsum_norm : Summable (fun n : ℕ => ∫ t in Ioi (0 : ℝ), ‖f n t‖) := by
    have hLS : LSeriesSummable ↗Λ s := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
    have hLS_norm : Summable (fun n : ℕ => ‖LSeries.term ↗Λ s n‖) := hLS.norm
    have hdom_sum : Summable (fun n : ℕ => ‖LSeries.term ↗Λ s n‖ / (s.re - 1)) :=
      hLS_norm.div_const (s.re - 1)
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => le_trans (hf_norm_le n) ?_) hdom_sum
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp only [hn0, ↓reduceIte, LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
      rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  -- Interchange integral and `tsum` via `hasSum_integral_of_summable_integral_norm`:
  have hSz_eq : ∫ t in Ioi (0 : ℝ),
      ((∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, Λ n * (Real.exp t / (n : ℝ) - 1) : ℝ) : ℂ) *
        Complex.exp (-s * (t : ℂ)) =
      -(deriv riemannZeta s / riemannZeta s) / (s * (s - 1)) := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hpt]
    rw [(hasSum_integral_of_summable_integral_norm hf_int hsum_norm).tsum_eq.symm]
    have hterm : ∀ n : ℕ, ∫ t in Ioi (0 : ℝ), f n t = LSeries.term ↗Λ s n / (s * (s - 1)) := by
      intro n
      by_cases hn0 : n = 0
      · simp [f, hn0]
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        have heq : f n = fun t => ((Λ n : ℝ) : ℂ) *
            (((max (Real.exp t / (n : ℝ) - 1) 0 : ℝ) : ℂ) * Complex.exp (-s * (t : ℂ))) := by
          ext t; simp [f, hn0, Complex.ofReal_mul, mul_assoc]
        rw [heq, integral_const_mul, integral_single_ramp_Ioi hn1 hs,
          LSeries.term_of_ne_zero hn0, Complex.cpow_neg]
        ring
    simp_rw [hterm, tsum_div_const]
    change LSeries ↗Λ s / (s * (s - 1)) = -(deriv riemannZeta s / riemannZeta s) / (s * (s - 1))
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, neg_div]
  -- Combine with the two centering terms `-t e^t` and `+(1 + γ_E) e^t`:
  have htlin_int : IntegrableOn (fun t : ℝ =>
      ((t * Real.exp t : ℝ) : ℂ) * Complex.exp (-s * (t : ℂ))) (Ioi (0 : ℝ)) := by
    set a : ℂ := s - 1
    have ha_re : 0 < a.re := by simp [a]; linarith
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (-(a.re / 2) * t) * (2 / a.re)) (Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(a.re / 2) < 0) 0).mul_const (2 / a.re)
    refine hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hnf : ‖((t * Real.exp t : ℝ) : ℂ) * Complex.exp (-s * (t : ℂ))‖ =
        t * Real.exp (-a.re * t) := by
      rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add,
        show (t : ℂ) + -s * (t : ℂ) = -a * (t : ℂ) by dsimp [a]; ring]
      simp [abs_of_nonneg ht0, Complex.norm_exp]
    rw [hnf]
    have hstep : (a.re / 2) * t ≤ Real.exp ((a.re / 2) * t) := by
      linarith [Real.add_one_le_exp ((a.re / 2) * t)]
    have hm : t ≤ (2 / a.re) * Real.exp ((a.re / 2) * t) := by
      calc
        t = (2 / a.re) * ((a.re / 2) * t) := by field_simp [ha_re.ne']
        _ ≤ (2 / a.re) * Real.exp ((a.re / 2) * t) := mul_le_mul_of_nonneg_left hstep (by positivity)
    calc
      t * Real.exp (-a.re * t)
          ≤ ((2 / a.re) * Real.exp ((a.re / 2) * t)) * Real.exp (-a.re * t) :=
            mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
      _ = Real.exp (-(a.re / 2) * t) * (2 / a.re) := by
            rw [mul_assoc, ← Real.exp_add, mul_comm (2 / a.re)]; congr 2; ring
  have hSz_int' : IntegrableOn (fun t : ℝ =>
      ((∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, Λ n * (Real.exp t / (n : ℝ) - 1) : ℝ) : ℂ) *
        Complex.exp (-s * (t : ℂ))) (Ioi (0 : ℝ)) := by
    set a : ℂ := s - 1
    have ha_re : 0 < a.re := by simp [a]; linarith
    have hcont : ContinuousOn (fun t : ℝ =>
        ((primeRampSz (Real.exp t) : ℝ) : ℂ) * Complex.exp (-s * (t : ℂ))) (Ioi (0 : ℝ)) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_primeRampSz.comp Real.continuous_exp.continuousOn fun t _ => (Real.exp_pos t).le)).mul
        (by fun_prop : Continuous fun t : ℝ => Complex.exp (-s * (t : ℂ))).continuousOn
    set C : ℝ := 2 / a.re + 16 / a.re ^ 2
    have hdom : IntegrableOn (fun t : ℝ => C * Real.exp (-(a.re / 2) * t)) (Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(a.re / 2) < 0) 0).const_mul C
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hSz_nn : 0 ≤ primeRampSz (Real.exp t) := by
      unfold primeRampSz
      refine Finset.sum_nonneg fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn.1)
      have hny : (n : ℝ) ≤ Real.exp t := le_trans (by exact_mod_cast hn.2) (Nat.floor_le (Real.exp_pos t).le)
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (sub_nonneg.mpr ((one_le_div hn_pos).mpr hny))
    have hSz_le : primeRampSz (Real.exp t) ≤ Real.exp t * (t + t ^ 2) := by
      have h1 := primeRampSz_le (Real.one_le_exp ht0)
      rw [Real.log_exp] at h1
      linarith
    have ht1 : t ≤ (2 / a.re) * Real.exp ((a.re / 2) * t) := by
      have h1 : (a.re / 2) * t ≤ Real.exp ((a.re / 2) * t) := by
        linarith [Real.add_one_le_exp ((a.re / 2) * t)]
      calc
        t = (2 / a.re) * ((a.re / 2) * t) := by field_simp [ha_re.ne']
        _ ≤ (2 / a.re) * Real.exp ((a.re / 2) * t) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have ht2 : t ^ 2 ≤ (16 / a.re ^ 2) * Real.exp ((a.re / 2) * t) := by
      have h1 : (a.re / 4) * t ≤ Real.exp ((a.re / 4) * t) := by
        linarith [Real.add_one_le_exp ((a.re / 4) * t)]
      have hsq : ((a.re / 4) * t) ^ 2 ≤ Real.exp ((a.re / 4) * t) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have hexp2 : Real.exp ((a.re / 4) * t) ^ 2 = Real.exp ((a.re / 2) * t) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hexp2] at hsq
      calc
        t ^ 2 = (16 / a.re ^ 2) * ((a.re / 4) * t) ^ 2 := by field_simp [ha_re.ne']; ring
        _ ≤ (16 / a.re ^ 2) * Real.exp ((a.re / 2) * t) := mul_le_mul_of_nonneg_left hsq (by positivity)
    have hpoly : t + t ^ 2 ≤ C * Real.exp ((a.re / 2) * t) := by dsimp [C]; linarith
    change ‖((primeRampSz (Real.exp t) : ℝ) : ℂ) * Complex.exp (-s * (t : ℂ))‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hSz_nn,
      Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero]
    have ha_eq : Real.exp t * Real.exp (-s.re * t) = Real.exp (-a.re * t) := by
      rw [← Real.exp_add]; congr 1; simp [a]; ring
    calc
      primeRampSz (Real.exp t) * Real.exp (-s.re * t)
          ≤ (Real.exp t * (t + t ^ 2)) * Real.exp (-s.re * t) :=
            mul_le_mul_of_nonneg_right hSz_le (Real.exp_pos _).le
      _ = (t + t ^ 2) * (Real.exp t * Real.exp (-s.re * t)) := by ring
      _ = (t + t ^ 2) * Real.exp (-a.re * t) := by rw [ha_eq]
      _ ≤ (C * Real.exp ((a.re / 2) * t)) * Real.exp (-a.re * t) :=
            mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = C * Real.exp (-(a.re / 2) * t) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hlin_int : IntegrableOn (fun t : ℝ =>
      ((Real.exp t : ℝ) : ℂ) * Complex.exp (-s * (t : ℂ))) (Ioi (0 : ℝ)) := by
    have heq : (fun t : ℝ => ((Real.exp t : ℝ) : ℂ) * Complex.exp (-s * (t : ℂ))) =
        fun t : ℝ => Complex.exp (-(s - 1) * (t : ℂ)) := by
      ext t; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; ring
    rw [heq]
    exact integrableOn_exp_mul_complex_Ioi (by simp; linarith) 0
  have hsplit : EqOn
      (fun t : ℝ => (rampG (Real.exp t) : ℂ) * Complex.exp (-s * (t : ℂ)))
      (fun t : ℝ =>
        (((∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, Λ n * (Real.exp t / (n : ℝ) - 1) : ℝ) : ℂ) *
            Complex.exp (-s * (t : ℂ)) -
          ((t * Real.exp t : ℝ) : ℂ) * Complex.exp (-s * (t : ℂ))) +
        (1 + (Real.eulerMascheroniConstant : ℂ)) *
          (((Real.exp t : ℝ) : ℂ) * Complex.exp (-s * (t : ℂ))))
      (Ioi (0 : ℝ)) := by
    intro t _
    dsimp only
    unfold rampG
    rw [Real.log_exp]
    push_cast
    ring
  unfold rampLaplace
  have hsub_int : IntegrableOn (fun t : ℝ =>
      ((∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, Λ n * (Real.exp t / (n : ℝ) - 1) : ℝ) : ℂ) *
          Complex.exp (-s * (t : ℂ)) -
        ((t * Real.exp t : ℝ) : ℂ) * Complex.exp (-s * (t : ℂ))) (Ioi (0 : ℝ)) :=
    hSz_int'.sub htlin_int
  have hmul_int : IntegrableOn (fun t : ℝ =>
      (1 + (Real.eulerMascheroniConstant : ℂ)) *
        (((Real.exp t : ℝ) : ℂ) * Complex.exp (-s * (t : ℂ)))) (Ioi (0 : ℝ)) :=
    hlin_int.const_mul _
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit,
    integral_add hsub_int hmul_int,
    integral_sub hSz_int' htlin_int, integral_const_mul,
    hSz_eq, integral_t_mul_exp_sub_Ioi hs, integral_exp_sub_Ioi hs]
  ring

/-! ### Part 3: Completed-Xi Differential Identity (`PrimeEstimate (4)`) -/

/-- Logarithmic derivative of `xiEntire s = s * (s - 1) * π^{-s/2} * Γ(s/2) * ζ(s)` on `Re s > 1`. -/
theorem deriv_xiEntire_div_xiEntire {s : ℂ} (hs : 1 < s.re) :
    deriv xiEntire s / xiEntire s =
      s⁻¹ + (s - 1)⁻¹ - (1 / 2 : ℂ) * (Real.log Real.pi : ℂ) +
        (1 / 2 : ℂ) * Complex.digamma (s / 2) + deriv riemannZeta s / riemannZeta s := by
  have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; linarith
  have hs1 : s ≠ 1 := by intro h; rw [h, Complex.one_re] at hs; linarith
  have hs1_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hΓ_ne : Complex.Gamma (s / 2) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm => ?_
    have := congrArg Complex.re hm
    simp at this
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hpi_ne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    intro h; exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp h.1)
  have hΓ_diff : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s := by
    have hd : DifferentiableAt ℂ Complex.Gamma (s / 2) := by
      refine Complex.differentiableAt_Gamma (s / 2) fun m hm => ?_
      have := congrArg Complex.re hm
      simp at this
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    exact hd.comp s (differentiableAt_id.div_const 2)
  have hpi_diff : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s := by
    have harg : DifferentiableAt ℂ (fun z : ℂ => -z / 2) s :=
      differentiableAt_id.neg.div_const 2
    exact harg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hζ_diff : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hev : xiEntire =ᶠ[𝓝 s]
      fun z : ℂ => z * (z - 1) * (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) * riemannZeta z := by
    have hU : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    filter_upwards [hU] with z hz
    have hz0 : z ≠ 0 := by intro h; rw [h, Complex.zero_re] at hz; linarith
    have hz1 : z ≠ 1 := by intro h; rw [h, Complex.one_re] at hz; linarith
    have hΓℝ_ne : z.Gammaℝ ≠ 0 := by
      rw [Complex.Gammaℝ_def]
      refine mul_ne_zero ?_ ?_
      · rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp h.1)
      · refine Complex.Gamma_ne_zero fun m hm => ?_
        have := congrArg Complex.re hm; simp at this
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
    have hΛ : completedRiemannZeta z = z.Gammaℝ * riemannZeta z := by
      rw [riemannZeta_def_of_ne_zero hz0, mul_div_cancel₀ _ hΓℝ_ne]
    rw [xiEntire_eq_mul_completedRiemannZeta hz0 hz1, hΛ, Complex.Gammaℝ_def]
    ring
  have hlog : deriv xiEntire s / xiEntire s =
      logDeriv (((fun z : ℂ => z) * (fun z : ℂ => z - 1)) * (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) *
        (fun z : ℂ => Complex.Gamma (z / 2)) * riemannZeta) s := by
    rw [logDeriv_apply, hev.deriv_eq, hev.self_of_nhds]
    rfl
  rw [hlog]
  have hf1 : DifferentiableAt ℂ (((fun z : ℂ => z) * (fun z : ℂ => z - 1)) *
      (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) * (fun z : ℂ => Complex.Gamma (z / 2))) s :=
    ((differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1))).mul hpi_diff).mul hΓ_diff
  have hf1_ne : (((fun z : ℂ => z) * (fun z : ℂ => z - 1)) *
      (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) * (fun z : ℂ => Complex.Gamma (z / 2))) s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 hs1_sub) hpi_ne) hΓ_ne
  rw [logDeriv_mul s hf1_ne hζ_ne hf1 hζ_diff]
  have hf2 : DifferentiableAt ℂ (((fun z : ℂ => z) * (fun z : ℂ => z - 1)) *
      (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))) s :=
    (differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1))).mul hpi_diff
  have hf2_ne : (((fun z : ℂ => z) * (fun z : ℂ => z - 1)) *
      (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))) s ≠ 0 :=
    mul_ne_zero (mul_ne_zero hs0 hs1_sub) hpi_ne
  rw [logDeriv_mul s hf2_ne hΓ_ne hf2 hΓ_diff]
  have hf3 : DifferentiableAt ℂ ((fun z : ℂ => z) * (fun z : ℂ => z - 1)) s :=
    differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1))
  have hf3_ne : ((fun z : ℂ => z) * (fun z : ℂ => z - 1)) s ≠ 0 := mul_ne_zero hs0 hs1_sub
  rw [logDeriv_mul s hf3_ne hpi_ne hf3 hpi_diff]
  have hid_diff : DifferentiableAt ℂ (fun z : ℂ => z) s := differentiableAt_id
  have hsub_diff : DifferentiableAt ℂ (fun z : ℂ => z - 1) s :=
    differentiableAt_id.sub (differentiableAt_const 1)
  rw [logDeriv_mul s hs0 hs1_sub hid_diff hsub_diff]
  have hld_id : logDeriv (fun z : ℂ => z) s = s⁻¹ := by simp [logDeriv_apply]
  have hld_sub : logDeriv (fun z : ℂ => z - 1) s = (s - 1)⁻¹ := by simp [logDeriv_apply]
  have hld_pi : logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s =
      -(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) := by
    have harg : HasDerivAt (fun z : ℂ => -z / 2) (-1 / 2 : ℂ) s :=
      (hasDerivAt_id s).neg.div_const (2 : ℂ)
    have hhd : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
        ((Real.pi : ℂ) ^ (-s / 2) * Complex.log (Real.pi : ℂ) * (-1 / 2 : ℂ)) s :=
      harg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    rw [logDeriv_apply, hhd.deriv, Complex.ofReal_log Real.pi_pos.le]
    field_simp [hpi_ne]
  have hld_Γ : logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) s =
      (1 / 2 : ℂ) * Complex.digamma (s / 2) := by
    have hd : DifferentiableAt ℂ Complex.Gamma (s / 2) := by
      refine Complex.differentiableAt_Gamma (s / 2) fun m hm => ?_
      have := congrArg Complex.re hm; simp at this
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
    have hcomp := logDeriv_comp (f := Complex.Gamma) (g := fun z : ℂ => z / 2) (x := s)
      hd (differentiableAt_id.div_const 2)
    have hderiv_half : deriv (fun z : ℂ => z / 2) s = (1 / 2 : ℂ) := by
      simp
    change logDeriv (Complex.Gamma ∘ fun z : ℂ => z / 2) s = (1 / 2 : ℂ) * Complex.digamma (s / 2)
    rw [hcomp, hderiv_half, ← Complex.digamma_def, mul_comm]
  rw [hld_id, hld_sub, hld_pi, hld_Γ, logDeriv_apply]
  ring

/-- **Euler–Laplace Identity (PrimeJacobi §3.1, proof of Lemma 3.1):**
For every `s : ℂ` with `1 < s.re`,
`s * (s - 1) * xiEntire s * rampLaplace s = primeAuxA s * xiEntire s - deriv xiEntire s`. -/
theorem xiEntire_laplace_identity {s : ℂ} (hs : 1 < s.re) :
    s * (s - 1) * xiEntire s * rampLaplace s =
      primeAuxA s * xiEntire s - deriv xiEntire s := by
  have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hξ_ne : xiEntire s ≠ 0 := by
    intro h0
    have hnt := xiEntire_eq_zero_iff.mp h0
    linarith [hnt.2.2]
  have hI := laplace_primeRampLog_eq hs
  have hlog := deriv_xiEntire_div_xiEntire hs
  have hderiv : deriv xiEntire s =
      (s⁻¹ + (s - 1)⁻¹ - (1 / 2 : ℂ) * (Real.log Real.pi : ℂ) +
        (1 / 2 : ℂ) * Complex.digamma (s / 2) + deriv riemannZeta s / riemannZeta s) * xiEntire s := by
    rw [← hlog, div_mul_cancel₀ _ hξ_ne]
  rw [hI, hderiv, primeAuxA]
  field_simp [hs0, hs1]
  ring

#print axioms laplace_primeRampLog_eq
#print axioms xiEntire_laplace_identity

end HilbertPolya.PrimeEstimateLaplace
