import HilbertPolya.PrimeEstimate.ThetaPositive
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Group.Integral

/-!
# `HilbertPolya.PrimeEstimate.CrossingIdentity`

Fubini and contour-crossing identities for smoothed prime-ramp convolutions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Real

namespace HilbertPolya.PrimeEstimate

/-- No normalization of the Gaussian constant is needed in this file. -/
structure EvenDecay (k : ℝ → ℝ) : Prop where
  cont : Continuous k
  even : ∀ t, k (-t) = k t
  bound : ∃ C : ℝ, 0 < C ∧ ∀ t, |k t| ≤ C * exp (-16 * t^2)

namespace FubiniCut

noncomputable def input (r : ℝ) : ℝ := exp (-r/2) * primeRampLog r

noncomputable def shifted (k : ℝ → ℝ) (z : ℂ) (r t : ℝ) : ℂ :=
  (k (t-r) : ℂ) * Complex.exp ((1/2-z) * (t : ℂ))

noncomputable def joint (k : ℝ → ℝ) (z : ℂ) (r t : ℝ) : ℂ :=
  (input r : ℂ) * shifted k z r t

noncomputable def output (k : ℝ → ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (signedValue k t : ℂ) * Complex.exp ((1/2-z) * (t : ℂ))

noncomputable def trans (k : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, (k t : ℂ) * Complex.exp ((1/2-z) * (t : ℂ))

noncomputable def truncTerm (z : ℂ) (r : ℝ) : ℂ :=
  (primeRampLog r : ℂ) * Complex.exp (-z * (r : ℂ))

theorem input_cont : ContinuousOn input (Ici (0 : ℝ)) :=
  (show Continuous (fun r : ℝ => exp (-r/2)) by fun_prop).continuousOn.mul
    continuousOn_primeRampLog

theorem input_le {r : ℝ} (hr : 0 ≤ r) : |input r| ≤ growth * exp (3*r) := by
  have he : 1 + r ≤ exp r := by linarith [Real.add_one_le_exp r]
  have hs : 1 + r ^ 2 ≤ exp r ^ 2 := by
    have hl := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + r) he 2
    nlinarith
  rw [input, abs_mul, abs_of_pos (exp_pos _)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (by linarith))).trans
  apply (abs_primeRampLog_le hr).trans
  calc
    growth * (1 + r ^ 2) * exp r ≤ growth * (exp r ^ 2) * exp r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs growth_pos.le) (exp_pos _).le
    _ = growth * exp (3*r) := by
      rw [show 3*r = r+r+r by ring, exp_add, exp_add, sq]
      ring

/-- Any one-sided exponential is an upper envelope for the Gaussian,
with an explicit constant from the square completion. -/
theorem exp_bound {k : ℝ → ℝ} (hk : EvenDecay k) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |k t| ≤ C * exp (A*t) := by
  obtain ⟨B, hB, he⟩ := hk.bound
  refine ⟨B * exp (A^2/64), by positivity, fun t => ?_⟩
  apply (he t).trans
  rw [mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ hB.le
  apply exp_le_exp.mpr
  linarith [sq_nonneg (A+32*t)]

theorem norm_cexp (z : ℂ) (t : ℝ) :
    ‖Complex.exp ((1/2-z) * (t : ℂ))‖ = exp ((1/2-z.re)*t) := by
  rw [Complex.norm_exp, Complex.mul_re]
  norm_num

theorem joint_cont {k : ℝ → ℝ} (hk : EvenDecay k) (z : ℂ) (s : Set ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => joint k z p.1 p.2) ((Ioi (0:ℝ)) ×ˢ s) := by
  have hi : ContinuousOn (fun p : ℝ × ℝ => input p.1) ((Ioi (0:ℝ)) ×ˢ s) :=
    input_cont.comp continuous_fst.continuousOn (fun p h => show (0:ℝ) ≤ p.1 from (show (0:ℝ) < p.1 from h.1).le)
  have hc : Continuous (fun p : ℝ × ℝ => shifted k z p.1 p.2) := by
    have hk' := hk.cont
    unfold shifted
    fun_prop
  exact (Complex.continuous_ofReal.comp_continuousOn hi).mul hc.continuousOn

/-- For every upper cutoff, including negative ones. The Gaussian
absorbs arbitrary positive growth in the input variable. -/
theorem joint_integrable {k : ℝ → ℝ} (hk : EvenDecay k) (z : ℂ) (u : ℝ) :
    Integrable (Function.uncurry (joint k z))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Iic u))) := by
  let A : ℝ := 4 + |z.re|
  have ha : 3-A < 0 := by dsimp [A]; linarith [abs_nonneg z.re]
  have hb : 0 < A+(1/2-z.re) := by dsimp [A]; linarith [le_abs_self z.re]
  obtain ⟨C, hC, he⟩ := exp_bound hk A
  have hmaj := ((integrableOn_exp_mul_Ioi ha 0).const_mul (growth*C)).mul_prod
    (integrableOn_exp_mul_Iic hb u)
  rw [Measure.prod_restrict] at hmaj ⊢
  have hm : MeasurableSet ((Ioi (0:ℝ)) ×ˢ Iic u) := measurableSet_Ioi.prod measurableSet_Iic
  refine hmaj.mono' ((joint_cont hk z (Iic u)).aestronglyMeasurable hm) ?_
  filter_upwards [ae_restrict_mem (μ := volume.prod volume) hm] with p hp
  rcases p with ⟨r,t⟩
  change ‖joint k z r t‖ ≤ (growth*C * exp ((3-A)*r)) * exp ((A+(1/2-z.re))*t)
  rw [joint, shifted, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, norm_cexp]
  calc
    _ ≤ (growth * exp (3*r)) * (C * exp (A*(t-r)) * exp ((1/2-z.re)*t)) :=
      mul_le_mul (input_le (le_of_lt hp.1))
        (mul_le_mul_of_nonneg_right (he _) (exp_pos _).le)
        (mul_nonneg (abs_nonneg _) (exp_pos _).le) (mul_nonneg growth_pos.le (exp_pos _).le)
    _ = _ := by
      rw [show (3-A)*r = 3*r + -(A*r) by ring,
        show (A+(1/2-z.re))*t = A*t + (1/2-z.re)*t by ring,
        show A*(t-r) = A*t + -(A*r) by ring]
      simp only [exp_add]
      ring

theorem output_as_integral (k : ℝ → ℝ) (z : ℂ) (t : ℝ) :
    (∫ r in Ioi (0 : ℝ), joint k z r t) = output k z t := by
  unfold output signedValue
  rw [← integral_complex_ofReal, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with r
  simp only [joint, input, shifted, Complex.ofReal_mul]
  ring

theorem output_integrable_left {k : ℝ → ℝ} (hk : EvenDecay k) (z : ℂ) (u : ℝ) :
    IntegrableOn (output k z) (Iic u) := by
  have h := (joint_integrable hk z u).integral_prod_right
  change IntegrableOn (fun t => ∫ r in Ioi (0:ℝ), joint k z r t) (Iic u) at h
  simp only [output_as_integral] at h
  exact h

theorem output_integrable {k : ℝ → ℝ} (hk : EvenDecay k)
    (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, |signedValue k t| ≤ B)
    {z : ℂ} (hz : 1/2 < z.re) :
    Integrable (output k z) := by
  obtain ⟨B, hB, hb⟩ := hb
  obtain ⟨u, hu⟩ := eventually_atTop.1 hb
  have hleft := output_integrable_left hk z u
  have hright : IntegrableOn (output k z) (Ioi u) := by
    have hm : MeasurableSet ((Ioi (0:ℝ)) ×ˢ Ioi u) := measurableSet_Ioi.prod measurableSet_Ioi
    have hm' : AEStronglyMeasurable (Function.uncurry (joint k z))
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi u))) := by
      rw [Measure.prod_restrict]
      exact (joint_cont hk z (Ioi u)).aestronglyMeasurable hm
    have meas := hm'.prod_swap.integral_prod_right'
    change AEStronglyMeasurable (fun t => ∫ r in Ioi (0:ℝ), joint k z r t)
      (volume.restrict (Ioi u)) at meas
    simp only [output_as_integral] at meas
    apply ((integrableOn_exp_mul_Ioi (sub_neg.mpr hz) u).const_mul B).mono' meas
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [output, norm_mul, norm_cexp, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hu t (le_of_lt ht)) (exp_pos _).le
  have h := hleft.union hright
  rw [Iic_union_Ioi, integrableOn_univ] at h
  exact h

/-- The full line at a fixed input, obtained without exchanging two integrals. -/
theorem joint_fixed_integrable {k : ℝ → ℝ} (hk : EvenDecay k)
    {z : ℂ} (hz : 1/2 < z.re) (r : ℝ) :
    Integrable (joint k z r) := by
  have hc : Continuous (shifted k z r) := by
    have hk' := hk.cont
    unfold shifted
    fun_prop
  have hl : IntegrableOn (shifted k z r) (Iic 0) := by
    let A := 1/2 + z.re
    obtain ⟨C, _, he⟩ := exp_bound hk A
    apply ((integrableOn_exp_Iic 0).const_mul (C * exp (-A*r))).mono'
      hc.aestronglyMeasurable
    filter_upwards with t
    rw [shifted, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp]
    apply (mul_le_mul_of_nonneg_right (he (t-r)) (exp_pos _).le).trans
    refine le_of_eq ?_
    rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]
    rw [show A*(t-r) + (1/2-z.re)*t = -A*r + t by dsimp [A]; ring]
  have hr : IntegrableOn (shifted k z r) (Ioi 0) := by
    obtain ⟨C, _, he⟩ := exp_bound hk 0
    apply ((integrableOn_exp_mul_Ioi (sub_neg.mpr hz) 0).const_mul C).mono'
      hc.aestronglyMeasurable
    filter_upwards with t
    rw [shifted, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp]
    exact mul_le_mul_of_nonneg_right (by simpa using he (t-r)) (exp_pos _).le
  have h := hl.union hr
  rw [Iic_union_Ioi, integrableOn_univ] at h
  exact h.const_mul _

theorem total_fixed (k : ℝ → ℝ) (z : ℂ) (r : ℝ) :
    (∫ t : ℝ, joint k z r t) = trans k z * truncTerm z r := by
  unfold trans
  rw [← integral_sub_right_eq_self (μ := volume)
    (fun t : ℝ => (k t : ℂ) * Complex.exp ((1/2-z) * (t : ℂ))) r, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  unfold joint shifted input truncTerm
  rw [Complex.ofReal_mul, Complex.ofReal_exp]
  push_cast
  have h : Complex.exp (-(r : ℂ) / 2) * Complex.exp ((1/2-z)*t) =
        Complex.exp ((1/2-z)*((t:ℂ)-r)) * Complex.exp (-z*r) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  calc
    _ = (primeRampLog r : ℂ) * (k (t-r) : ℂ) *
        (Complex.exp (-(r : ℂ) / 2) * Complex.exp ((1/2-z)*t)) := by ring
    _ = _ := by rw [h]; ring

theorem shift_right (F : ℝ → ℂ) (u : ℝ) :
    (∫ h in Ioi (0:ℝ), F (u+h)) = ∫ t in Ioi u, F t := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self (μ := volume) ((Ioi u).indicator F) u]
  apply integral_congr_ae
  filter_upwards with h
  simp only [indicator, mem_Ioi, lt_add_iff_pos_right]

theorem shift_left (F : ℝ → ℂ) (u : ℝ) :
    (∫ h in Ioi (0:ℝ), F (u-h)) = ∫ t in Iic u, F t := by
  have h := integral_comp_neg_Ioi (-u) F
  rw [neg_neg, ← shift_right (fun t => F (-t)) (-u)] at h
  simpa only [neg_add, neg_neg, sub_eq_add_neg] using h

theorem pointwise {k : ℝ → ℝ} (hk : EvenDecay k) {z : ℂ} (hz : 1/2 < z.re)
    (u : ℝ) {r : ℝ} (hr : 0 < r) :
    trans k z * (Ioc 0 u).indicator (truncTerm z) r -
        (∫ t in Iic u, joint k z r t) =
      (input r : ℂ) * ∫ h in Ioi (0:ℝ), crossTerm k z u r h := by
  by_cases hu : r ≤ u
  · rw [indicator_of_mem (show r ∈ Ioc 0 u from ⟨hr,hu⟩), ← total_fixed,
      ← setIntegral_compl measurableSet_Iic (joint_fixed_integrable hk hz r),
      compl_Iic, ← shift_right (joint k z r) u, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with h
    simp only [joint, shifted, crossTerm, ite_eq_left hu, abs_of_nonneg (sub_nonneg.mpr hu),
      show u+h-r = u-r+h by ring]
  · rw [indicator_of_notMem (show r ∉ Ioc 0 u from fun h => hu h.2), mul_zero, zero_sub,
      ← shift_left (joint k z r) u, ← integral_neg, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with h
    have hh : u-r ≤ 0 := sub_nonpos.mpr (le_of_not_ge hu)
    simp only [joint, shifted, crossTerm, ite_eq_right hu, abs_of_nonpos hh, mul_neg,
      show u-h-r = -(-(u-r)+h) by ring, hk.even]

theorem left_fubini {k : ℝ → ℝ} (hk : EvenDecay k) (z : ℂ) (u : ℝ) :
    (∫ r in Ioi (0:ℝ), ∫ t in Iic u, joint k z r t) =
      ∫ t in Iic u, output k z t := by
  rw [integral_integral_swap (f := joint k z) (joint_integrable hk z u)]
  simp only [output_as_integral]

theorem trunc_integrable (z : ℂ) (u : ℝ) :
    IntegrableOn (truncTerm z) (Ioc 0 u) := by
  have h : ContinuousOn (truncTerm z) (Ici 0) := by
    unfold truncTerm
    apply (Complex.continuous_ofReal.comp_continuousOn continuousOn_primeRampLog).mul
    exact (show Continuous (fun r : ℝ => Complex.exp (-z * (r:ℂ))) by fun_prop).continuousOn
  exact ((h.mono (show Icc 0 u ⊆ Ici 0 from fun _ h' => h'.1)).integrableOn_Icc).mono_set
    Ioc_subset_Icc_self

theorem truncated_minus_left {k : ℝ → ℝ} (hk : EvenDecay k)
    {z : ℂ} (hz : 1/2 < z.re) (u : ℝ) :
    trans k z * (∫ r in Ioc 0 u, truncTerm z r) -
        (∫ t in Iic u, output k z t) = crossing k u z := by
  have hi := (integrable_indicator_iff measurableSet_Ioc).mpr (trunc_integrable z u)
  have hf : IntegrableOn (fun r => ∫ t in Iic u, joint k z r t) (Ioi (0:ℝ)) :=
    (joint_integrable hk z u).integral_prod_left
  have hw : (∫ r in Ioi (0:ℝ), (Ioc 0 u).indicator (truncTerm z) r) =
      ∫ r in Ioc 0 u, truncTerm z r := by
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right (show Ioc 0 u ⊆ Ioi 0 from fun _ h => h.1)]
  rw [← hw, ← left_fubini hk, ← integral_const_mul,
    ← integral_sub (hi.integrableOn.const_mul (trans k z)) hf]
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ hr => pointwise hk hz u hr)

end FubiniCut

open FubiniCut

/-- signed convolution (10). The bound on the signed convolution is only used to
identify the whole-line integral after restoring its right tail. -/
theorem crossing_identity {k : ℝ → ℝ} (hk : EvenDecay k)
    (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, |signedValue k t| ≤ B)
    (u : ℝ) {z : ℂ} (hz : 1/2 < z.re) :
    (∫ t : ℝ, (k t : ℂ) * Complex.exp ((1/2 - z) * (t : ℂ))) *
      (∫ r in Ioc 0 u, (primeRampLog r : ℂ) * Complex.exp (-z * (r : ℂ))) -
      (∫ t : ℝ, (signedValue k t : ℂ) * Complex.exp ((1/2-z) * (t : ℂ))) =
        crossing k u z - remainder k u z := by
  have h := integral_add_compl (show MeasurableSet (Iic u) from measurableSet_Iic) (output_integrable hk hb hz)
  rw [compl_Iic] at h
  change trans k z * (∫ r in Ioc 0 u, truncTerm z r) - (∫ t : ℝ, output k z t) =
    crossing k u z - ∫ t in Ioi u, output k z t
  rw [← h, ← truncated_minus_left hk hz]
  ring

theorem theta_evenDecay : EvenDecay thetaKtilde where
  cont := thetaKtilde_continuous
  even := thetaKtilde_even
  bound := ⟨thetaProfileNorm, thetaProfileNorm_pos, fun t => by
    rw [abs_of_pos (thetaKtilde_pos t)]
    exact thetaProfileBound t⟩

/-- The requested instance for the original, unscaled positive kernel. -/
theorem theta_crossing_identity
    (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, |signedValue thetaKtilde t| ≤ B)
    {u : ℝ} (_hu : 10 ≤ u) {z : ℂ} (hz : 1/2 < z.re) :
    (∫ t : ℝ, (thetaKtilde t : ℂ) * Complex.exp ((1/2 - z) * (t : ℂ))) *
      (∫ r in Ioc 0 u, (primeRampLog r : ℂ) * Complex.exp (-z * (r : ℂ))) -
      (∫ t : ℝ, (signedValue thetaKtilde t : ℂ) * Complex.exp ((1/2-z) * (t : ℂ))) =
        crossing thetaKtilde u z - remainder thetaKtilde u z :=
  crossing_identity theta_evenDecay hb u hz

#hp_natural theta_crossing_identity
#print axioms theta_crossing_identity

end HilbertPolya.PrimeEstimate
