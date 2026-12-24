import HilbertPolya.PrimeEstimate.PrimeRamp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# `HilbertPolya.PrimeEstimate.Commutator`

Gaussian-cutoff convolution estimates supplying locally uniform holomorphic approximants for the `(P) → RH` proof.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Real

namespace HilbertPolya.PrimeEstimate

/-- The value at the cut of the convolution with the centered, signed ramp. -/
noncomputable def signedValue (k : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), k (u - r) * (exp (-r / 2) * primeRampLog r)

/-- Absolute mass of the same convolution at the cut. -/
noncomputable def mass (k : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), k (u - r) * (exp (-r / 2) * |primeRampLog r|)

/-- Properties of the nonnegative half of the normalized, even kernel.
Evenness is used when one writes the crossing in the coordinates below. -/
structure Kernel (k : ℝ → ℝ) : Prop where
  cont : Continuous k
  even : ∀ t, k (-t) = k t
  nonneg : ∀ t, 0 ≤ k t
  gauss : ∀ t, k t ≤ exp (-16 * t ^ 2)

/-- A one-sided bound for the excess distance, uniform in the
distance d from the input to the cut. -/
def TailBound (k : ℝ → ℝ) (M A : ℝ) : Prop :=
  ∀ d h : ℝ, 0 ≤ d → 0 ≤ h →
    k (d + h) * exp (M * h) ≤ A * k d * exp (-h)

noncomputable def growth : ℝ := 2 + |Real.eulerMascheroniConstant|

theorem growth_pos : 0 < growth := by
  unfold growth
  positivity

private noncomputable def band (u : ℝ) : Set ℝ := Ioc (4 * u / 5) (6 * u / 5)

private noncomputable def upper (u : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (band u).indicator (fun t => gaussianWeight u t * exp (-t / 2) * f t) r +
    growth * exp (-u) * exp (-r)

private theorem band_pos {u : ℝ} (hu : 10 ≤ u) : band u ⊆ Ioi (0 : ℝ) := by
  intro t ht
  have : 4 * u / 5 < t := ht.1
  exact show 0 < t by linarith

private theorem band_integrable {u : ℝ} (hu : 10 ≤ u) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici (0 : ℝ))) :
    Integrable (fun r => (band u).indicator
      (fun t => gaussianWeight u t * exp (-t / 2) * f t) r) volume := by
  apply (integrable_indicator_iff (show MeasurableSet (band u) from measurableSet_Ioc)).mpr
  have hs : Icc (4 * u / 5) (6 * u / 5) ⊆ Ici (0 : ℝ) := by
    intro t ht
    exact le_trans (by linarith : 0 ≤ 4 * u / 5) ht.1
  have hw : Continuous (fun t => gaussianWeight u t * exp (-t / 2)) := by
    unfold gaussianWeight
    fun_prop
  exact ((hw.continuousOn.mul (hf.mono hs)).integrableOn_Icc).mono_set Ioc_subset_Icc_self

private theorem upper_integrable {u : ℝ} (hu : 10 ≤ u) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici (0 : ℝ))) :
    IntegrableOn (upper u f) (Ioi 0) := by
  exact (band_integrable hu hf).integrableOn.add
    ((integrableOn_exp_neg_Ioi 0).const_mul (growth * exp (-u)))

private theorem upper_integral {u : ℝ} (hu : 10 ≤ u) :
    (∫ r in Ioi (0 : ℝ), upper u (fun t => max (primeRampLog t) 0) r) =
      gaussianPosRamp u + growth * exp (-u) := by
  have hi := band_integrable hu (continuousOn_primeRampLog.sup continuousOn_const :
    ContinuousOn (fun t => max (primeRampLog t) 0) (Ici (0 : ℝ)))
  unfold upper gaussianPosRamp
  rw [integral_add hi.integrableOn ((integrableOn_exp_neg_Ioi 0).const_mul _),
    setIntegral_indicator (show MeasurableSet (band u) from measurableSet_Ioc),
    inter_eq_self_of_subset_right (band_pos hu), integral_const_mul, integral_exp_neg_Ioi_zero,
    mul_one, intervalIntegral.integral_of_le (by linarith)]
  rfl

private theorem growth_exp {r : ℝ} (hr : 0 ≤ r) :
    |primeRampLog r| ≤ growth * exp (3 * r) := by
  have he : 1 + r ≤ exp r := by linarith [Real.add_one_le_exp r]
  have hs : 1 + r ^ 2 ≤ exp r ^ 2 := by
    have hl := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + r) he 2
    nlinarith
  apply (abs_primeRampLog_le hr).trans
  calc
    growth * (1 + r ^ 2) * exp r ≤ growth * (exp r ^ 2) * exp r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs growth_pos.le) (exp_pos _).le
    _ = growth * exp (3 * r) := by
      rw [show 3 * r = r + r + r by ring, exp_add, exp_add, sq]
      ring

private theorem outer_exp {u r : ℝ} (hu : 10 ≤ u) (ho : r ∉ band u) :
    -16 * (u - r) ^ 2 + (-r / 2) + 3 * r ≤ -u + -r := by
  have hd : u / 5 ≤ |u - r| := by
    by_cases h : r ≤ 4 * u / 5
    · linarith [le_abs_self (u-r)]
    · have hr : 6 * u / 5 < r :=
        lt_of_not_ge (fun h' => ho ⟨lt_of_not_ge h, h'⟩)
      linarith [neg_le_abs (u-r)]
  have hd2 : 2 ≤ |u - r| := by linarith
  have hsq : 2 * |u-r| ≤ (u-r)^2 := by
    simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_right hd2 (abs_nonneg (u-r))
  linarith [neg_le_abs (u-r)]

private theorem mul_le_upper {k : ℝ → ℝ} (hk : Kernel k) {u r : ℝ}
    (hu : 10 ≤ u) (hr : 0 ≤ r) {f : ℝ → ℝ} (hf : 0 ≤ f r)
    (hle : f r ≤ |primeRampLog r|) :
    k (u - r) * (exp (-r / 2) * f r) ≤ upper u f r := by
  unfold upper
  by_cases hin : r ∈ band u
  · rw [indicator_of_mem hin]
    have he : k (u-r) ≤ gaussianWeight u r := by
      apply (hk.gauss _).trans
      unfold gaussianWeight
      apply Real.exp_le_exp.mpr
      rw [sub_sq_comm u r, le_div_iff₀ (by linarith : 0 < u)]
      nlinarith [mul_nonneg (sq_nonneg (r-u)) (show 0 ≤ u - 1 by linarith)]
    have htail := mul_nonneg (mul_nonneg growth_pos.le (exp_pos (-u)).le) (exp_pos (-r)).le
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he (exp_pos _).le) hf).trans (le_add_of_nonneg_right htail)
  · rw [indicator_of_notMem hin, zero_add]
    calc
      _ ≤ exp (-16 * (u-r)^2) * (exp (-r / 2) * (growth * exp (3*r))) :=
        mul_le_mul (hk.gauss _) (mul_le_mul_of_nonneg_left (hle.trans (growth_exp hr))
          (exp_pos _).le) (mul_nonneg (exp_pos _).le hf) (exp_pos _).le
      _ = growth * exp (-16 * (u-r)^2 + (-r / 2) + 3*r) := by
        rw [exp_add, exp_add]
        ring
      _ ≤ growth * exp (-u + -r) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (outer_exp hu hin)) growth_pos.le
      _ = _ := by rw [exp_add, mul_assoc]

private theorem integ_abs {k : ℝ → ℝ} (hk : Kernel k) {u : ℝ} (hu : 10 ≤ u) :
    IntegrableOn (fun r => k (u-r) * (exp (-r / 2) * |primeRampLog r|)) (Ioi 0) := by
  have hc : ContinuousOn (fun r => k (u-r) * (exp (-r / 2) * |primeRampLog r|))
      (Ioi (0 : ℝ)) := by
    exact (hk.cont.comp (continuous_const.sub continuous_id)).continuousOn.mul
      ((show Continuous (fun r : ℝ => exp (-r / 2)) by fun_prop).continuousOn.mul
       (continuousOn_primeRampLog.abs.mono Ioi_subset_Ici_self))
  apply (upper_integrable hu continuousOn_primeRampLog.abs).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk.nonneg _)
    (mul_nonneg (exp_pos _).le (abs_nonneg _)))]
  exact mul_le_upper (f := fun t => |primeRampLog t|) hk hu (le_of_lt hr)
    (abs_nonneg (primeRampLog r)) le_rfl

/-- A uniform lower bound for the signed convolution suffices. The
positive part is estimated by the actual prime-window integral. -/
theorem mass_le {k : ℝ → ℝ} (hk : Kernel k) {u B : ℝ} (hu : 10 ≤ u)
    (hb : -B ≤ signedValue k u) :
    mass k u ≤ 2 * (gaussianPosRamp u + growth * exp (-u)) + B := by
  let f : ℝ → ℝ := fun r => k (u-r) * (exp (-r / 2) * primeRampLog r)
  let g : ℝ → ℝ := fun r => k (u-r) * (exp (-r / 2) * |primeRampLog r|)
  have hg : IntegrableOn g (Ioi 0) := integ_abs hk hu
  have hf : IntegrableOn f (Ioi 0) := by
    have hc : ContinuousOn f (Ioi (0 : ℝ)) := by
      exact (hk.cont.comp (continuous_const.sub continuous_id)).continuousOn.mul
        ((show Continuous (fun r : ℝ => exp (-r / 2)) by fun_prop).continuousOn.mul
         (continuousOn_primeRampLog.mono Ioi_subset_Ici_self))
    apply (integrable_norm_iff (hc.aestronglyMeasurable measurableSet_Ioi)).mp
    have he : (fun r => ‖f r‖) = g := by
      funext r
      dsimp only [f, g]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk.nonneg _), abs_mul,
        abs_of_pos (exp_pos _)]
    rw [he]
    exact hg
  let p : ℝ → ℝ := fun r => max (primeRampLog r) 0
  have hp : ContinuousOn p (Ici (0 : ℝ)) :=
    continuousOn_primeRampLog.sup continuousOn_const
  have hcomp : ∀ r ∈ Ioi (0 : ℝ), g r + f r ≤ 2 * upper u p r := by
    intro r hr
    have h₁ : 0 ≤ p r := le_max_right _ _
    have h₂ : p r ≤ |primeRampLog r| := max_le (le_abs_self _) (abs_nonneg _)
    have h₃ : |primeRampLog r| + primeRampLog r = 2 * p r := by
      dsimp [p]
      rcases le_total 0 (primeRampLog r) with h | h
      · rw [abs_of_nonneg h, max_eq_left h, two_mul]
      · rw [abs_of_nonpos h, max_eq_right h]
        ring
    calc
      g r + f r = 2 * (k (u-r) * (exp (-r / 2) * p r)) := by
        dsimp only [g, f]
        rw [← mul_add, ← mul_add, h₃]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_upper hk hu (le_of_lt hr) h₁ h₂)
        (by norm_num)
  have hh := setIntegral_mono_on (hg.add hf) ((upper_integrable hu hp).const_mul 2)
    measurableSet_Ioi hcomp
  simp only [Pi.add_apply] at hh
  rw [integral_add hg hf, integral_const_mul] at hh
  have hpi : (∫ r in Ioi (0 : ℝ), upper u p r) = gaussianPosRamp u + growth * exp (-u) :=
    upper_integral hu
  rw [hpi] at hh
  change mass k u + signedValue k u ≤ _ at hh
  linarith

theorem mass_nonneg {k : ℝ → ℝ} (hk : Kernel k) (u : ℝ) : 0 ≤ mass k u :=
  integral_nonneg fun _ => mul_nonneg (hk.nonneg _) (mul_nonneg (exp_pos _).le (abs_nonneg _))

/-- A single sequence chosen from the positive prime ramp. This choice
does not depend on the kernel, the compact set, or the strip width. -/
def GoodCuts (u : ℕ → ℝ) : Prop :=
  Tendsto u atTop atTop ∧
    ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => exp (-δ * u n) * (1 + gaussianPosRamp (u n))) atTop (𝓝 0)

theorem exists_goodCuts (h : GaussianPosRampZero) : ∃ u, GoodCuts u := by
  have hsel (n : ℕ) := h (1 / ((n : ℝ) + 1)) (by positivity) ((n : ℝ) + 10)
  choose u hu hp hlog using hsel
  have htop : Tendsto u atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro n
    linarith [hu n]
  refine ⟨u, htop, ?_⟩
  intro δ hδ
  have he : Tendsto (fun n => exp (-(δ / 2) * u n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (htop.const_mul_atTop_of_neg (by linarith))
  apply squeeze_zero' _ _ he
  · exact Eventually.of_forall fun n => mul_nonneg (exp_pos _).le
      (add_nonneg zero_le_one (gaussianPosRamp_nonneg (hp n).le))
  · have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < δ / 2 :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (gt_mem_nhds (by linarith))
    filter_upwards [hsmall] with n hn
    have hln := (div_lt_iff₀ (hp n)).mp ((hlog n).trans hn)
    have hpos : 0 < 1 + gaussianPosRamp (u n) :=
      add_pos_of_pos_of_nonneg zero_lt_one (gaussianPosRamp_nonneg (hp n).le)
    calc
      _ = exp (-δ * u n + log (1 + gaussianPosRamp (u n))) := by
        rw [exp_add, exp_log hpos]
      _ ≤ _ := exp_le_exp.mpr (by linarith)

theorem GoodCuts.mass_tendsto {k : ℝ → ℝ} (hk : Kernel k) {u : ℕ → ℝ}
    (hu : GoodCuts u) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᶠ t in atTop, -B ≤ signedValue k t) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => exp (-δ * u n) * (1 + mass k (u n))) atTop (𝓝 0) := by
  let C := 3 + 2 * growth + B
  have he : Tendsto (fun n => C * (exp (-δ * u n) * (1 + gaussianPosRamp (u n))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (hu.2 δ hδ).const_mul C
  apply squeeze_zero' _ _ he
  · exact Eventually.of_forall fun n => mul_nonneg (exp_pos _).le
      (add_nonneg zero_le_one (mass_nonneg hk _))
  · filter_upwards [hu.1.eventually (eventually_ge_atTop 10), hu.1.eventually hb] with n hn hbn
    have h1 := mass_le hk hn hbn
    have h2 : growth * exp (-(u n)) ≤ growth :=
      mul_le_of_le_one_right growth_pos.le (exp_le_one_iff.mpr (by linarith))
    have h3 := gaussianPosRamp_nonneg (show 0 ≤ u n by linarith)
    rw [mul_left_comm C]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    dsimp [C]
    nlinarith [mul_nonneg h3 hB, mul_nonneg h3 growth_pos.le]

/-- Oriented inner kernel at a crossing. The integrand uses the half-plane
coordinate z itself. On r ≤ u the output is u + h, and otherwise u - h. -/
noncomputable def crossTerm (k : ℝ → ℝ) (z : ℂ) (u r h : ℝ) : ℂ :=
  let q : ℂ := (1 / 2 : ℂ) - z
  let K : ℂ := ↑(k (|u - r| + h))
  if r ≤ u then K * Complex.exp (q * ↑(u + h))
  else -(K * Complex.exp (q * ↑(u - h)))

/-- Cutoff commutator in excess-distance coordinates. -/
noncomputable def crossing (k : ℝ → ℝ) (u : ℝ) (z : ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), (↑(exp (-r / 2) * primeRampLog r) : ℂ) *
    ∫ h in Ioi (0 : ℝ), crossTerm k z u r h

/-- Tail of the centered signed convolution. -/
noncomputable def remainder (k : ℝ → ℝ) (u : ℝ) (z : ℂ) : ℂ :=
  ∫ t in Ioi u, (↑(signedValue k t) : ℂ) * Complex.exp ((1 / 2 - z) * ↑t)

private theorem crossTerm_le {k : ℝ → ℝ} (hk : Kernel k)
    {A M : ℝ} (htail : TailBound k M A) {δ u h : ℝ} {z : ℂ}
    (hδ : 0 < δ) (hz : 1/2 + δ ≤ z.re) (hzM : z.re ≤ 1/2 + M)
    (hu : 0 ≤ u) (hh : 0 ≤ h) (r : ℝ) :
    ‖crossTerm k z u r h‖ ≤ (A * exp (-δ * u) * k (u - r)) * exp (-h) := by
  have haux : k |u - r| = k (u - r) := by
    rcases le_total 0 (u - r) with hp | hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn, hk.even]
  have hk₁ := htail |u-r| h (abs_nonneg _) hh
  rw [haux] at hk₁
  have hδu := mul_le_mul_of_nonneg_right hz hu
  have hMh := mul_le_mul_of_nonneg_right hzM hh
  have hzh := mul_le_mul_of_nonneg_right hz hh
  have hph := mul_nonneg hδ.le hh
  calc
    ‖crossTerm k z u r h‖ ≤
        k (|u-r| + h) * exp (-δ * u + M * h) := by
      unfold crossTerm
      dsimp only
      split
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hk.nonneg _),
          Complex.norm_exp, Complex.mul_re]
        apply mul_le_mul_of_nonneg_left _ (hk.nonneg _)
        apply Real.exp_le_exp.mpr
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        norm_num
        nlinarith
      · rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hk.nonneg _),
          Complex.norm_exp, Complex.mul_re]
        apply mul_le_mul_of_nonneg_left _ (hk.nonneg _)
        apply Real.exp_le_exp.mpr
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        norm_num
        nlinarith
    _ = (k (|u-r| + h) * exp (M * h)) * exp (-δ * u) := by rw [exp_add]; ring
    _ ≤ (A * k (u-r) * exp (-h)) * exp (-δ * u) :=
      mul_le_mul_of_nonneg_right hk₁ (exp_pos _).le
    _ = _ := by ring

/-- The absolute bound depends only on the positive real strip distances.
In particular there is no factor depending on the imaginary part of z. -/
theorem crossing_le {k : ℝ → ℝ} (hk : Kernel k)
    {A M : ℝ} (htail : TailBound k M A) {δ u : ℝ} {z : ℂ}
    (hδ : 0 < δ) (hz : 1/2 + δ ≤ z.re) (hzM : z.re ≤ 1/2 + M)
    (hu : 10 ≤ u) :
    ‖crossing k u z‖ ≤ A * exp (-δ * u) * mass k u := by
  have hinner (r : ℝ) :
      ‖∫ h in Ioi (0 : ℝ), crossTerm k z u r h‖ ≤ A * exp (-δ * u) * k (u-r) := by
    let C := A * exp (-δ * u) * k (u-r)
    have h := (integrableOn_exp_neg_Ioi 0).const_mul C
    have he : (∫ h in Ioi (0 : ℝ), C * exp (-h)) = C := by
      rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
    refine le_trans ?_ he.le
    apply norm_integral_le_of_norm_le h
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact crossTerm_le hk htail hδ hz hzM (by linarith) (le_of_lt ht) r
  unfold crossing mass
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((integ_abs hk hu).const_mul _)
  filter_upwards with r
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (hinner r) (mul_nonneg (exp_pos _).le (abs_nonneg _))).trans
    (le_of_eq (by ring))

theorem remainder_le {k : ℝ → ℝ} {B δ u : ℝ} {z : ℂ} (hB : 0 ≤ B)
    (hδ : 0 < δ) (hz : 1/2 + δ ≤ z.re) (hu : 0 ≤ u)
    (hb : ∀ t > u, |signedValue k t| ≤ B) :
    ‖remainder k u z‖ ≤ (B / δ) * exp (-δ * u) := by
  unfold remainder
  have he : (∫ t in Ioi u, B * exp (-δ * t)) = (B / δ) * exp (-δ * u) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hδ)]
    ring
  refine le_trans ?_ he.le
  apply norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hδ) u).const_mul B)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, Complex.mul_re]
  refine mul_le_mul (hb t ht) (Real.exp_le_exp.mpr ?_) (exp_pos _).le hB
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_right hz (hu.trans (le_of_lt ht))]

/-- Once the transform identity is proved, the uniform approximation
uses a single sequence for *all* compact subsets of the right half-plane.
The signed convolution bound and the decay of the kernel are analytic
hypotheses, independent of the prime-window estimate. -/
theorem GoodCuts.uniform_of_crossing {k : ℝ → ℝ} (hk : Kernel k)
    (htail : ∀ M : ℝ, 0 < M → ∃ A : ℝ, 0 ≤ A ∧ TailBound k M A)
    (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, |signedValue k t| ≤ B)
    {u : ℕ → ℝ} (hu : GoodCuts u)
    {U V c : ℂ → ℂ} {P : ℝ → ℂ → ℂ}
    (hc : ContinuousOn c {z : ℂ | 1/2 < z.re})
    (hid : ∀ t : ℝ, 10 ≤ t → ∀ z : ℂ, 1/2 < z.re →
      V z - U z * P t z = c z * (crossing k t z - remainder k t z))
    (K : Set ℂ) (hs : K ⊆ {z : ℂ | 1/2 < z.re}) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n z => U z * P (u n) z) V atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases K.eq_empty_or_nonempty with he | hne
  · simp [he]
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
  obtain ⟨b, hbb, hmax⟩ := hK.exists_isMaxOn hne Complex.continuous_re.continuousOn
  let δ := a.re - 1/2
  let M := b.re - 1/2
  have hδ : 0 < δ := sub_pos.mpr (hs ha)
  have hM : 0 < M := sub_pos.mpr (hs hbb)
  obtain ⟨A, hA, htailA⟩ := htail M hM
  obtain ⟨B, hB, hbd⟩ := hb
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hs)
  have hCpos : 0 ≤ C := (norm_nonneg _).trans (hC a ha)
  have hBδ := div_nonneg hB hδ.le
  have hlim := hu.mass_tendsto hk hB (hbd.mono fun t ht => (abs_le.mp ht).1) hδ
  have hlim' : Tendsto (fun n =>
      C * ((A+B/δ) * (exp (-δ * u n) * (1 + mass k (u n))))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hlim.const_mul (A+B/δ)).const_mul C
  obtain ⟨T, hT⟩ := eventually_atTop.1 hbd
  filter_upwards [hu.1.eventually (eventually_ge_atTop T),
    hu.1.eventually (eventually_ge_atTop 10), hlim'.eventually (gt_mem_nhds hε)]
    with n hnT hn10 hn
  intro z hz
  have hzδ : 1/2 + δ ≤ z.re := by
    have h : a.re ≤ z.re := hmin hz
    dsimp [δ]
    linarith
  have hzM : z.re ≤ 1/2 + M := by
    have h : z.re ≤ b.re := hmax hz
    dsimp [M]
    linarith
  have hcro := crossing_le hk htailA hδ hzδ hzM hn10
  have hrem := remainder_le (k := k) hB hδ hzδ (show 0 ≤ u n by linarith)
    (fun t ht => hT t (hnT.trans ht.le))
  have hbound : ‖crossing k (u n) z - remainder k (u n) z‖ ≤
      (A+B/δ) * (exp (-δ * u n) * (1 + mass k (u n))) := by
    apply (norm_sub_le _ _).trans
    apply (add_le_add hcro hrem).trans
    have h1 := mul_nonneg hA (exp_pos (-δ * u n)).le
    have h2 := mul_nonneg (mul_nonneg hBδ (exp_pos (-δ * u n)).le)
      (mass_nonneg hk (u n))
    linarith
  rw [dist_eq_norm, hid _ hn10 _ (hs hz), norm_mul]
  exact lt_of_le_of_lt (mul_le_mul (hC z hz) hbound (norm_nonneg _) hCpos) hn

/-- Window form of the bridge. All remaining hypotheses are on the
kernel, its convolution with the signed input and the transform identity. -/
theorem exists_uniform_of_window (hw : PrimeRampWindow)
    {k : ℝ → ℝ} (hk : Kernel k)
    (htail : ∀ M : ℝ, 0 < M → ∃ A : ℝ, 0 ≤ A ∧ TailBound k M A)
    (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, |signedValue k t| ≤ B)
    {U V c : ℂ → ℂ} {P : ℝ → ℂ → ℂ}
    (hc : ContinuousOn c {z : ℂ | 1/2 < z.re})
    (hid : ∀ t : ℝ, 10 ≤ t → ∀ z : ℂ, 1/2 < z.re →
      V z - U z * P t z = c z * (crossing k t z - remainder k t z)) :
    ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧
      ∀ K ⊆ {z : ℂ | 1/2 < z.re}, IsCompact K →
        TendstoUniformlyOn (fun n z => U z * P (u n) z) V atTop K := by
  obtain ⟨u, hu⟩ := exists_goodCuts (gaussianPosRampZero_of_primeRampWindow hw)
  exact ⟨u, hu.1, hu.uniform_of_crossing hk htail hb hc hid⟩

#hp_natural exists_uniform_of_window
#print axioms exists_uniform_of_window

end HilbertPolya.PrimeEstimate
