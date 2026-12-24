import HilbertPolya.PrimeEstimate.Commutator
import HilbertPolya.PrimeEstimate.ThetaKernel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# `HilbertPolya.PrimeEstimate.ThetaPositive`

Strict positivity and symmetry of the Gaussian theta kernel.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Real Filter Topology

namespace HilbertPolya.PrimeEstimate

theorem thetaKtilde_continuous : Continuous thetaKtilde := by
  have he : Continuous (fun t : ℝ => exp (|t| / 2)) := by fun_prop
  refine he.mul (continuous_tsum (f := fun n t => thetaTerm t n) ?_
    ((summable_geometric_of_lt_one (exp_pos _).le
      (exp_lt_one_iff.mpr (show -(3 / 2 : ℝ) < 0 by norm_num))).mul_left 64) ?_)
  · intro n
    unfold thetaTerm
    fun_prop
  · intro n t
    rw [Real.norm_eq_abs, abs_of_pos (thetaTerm_pos t n)]
    apply (thetaTerm_le_geom t n).trans
    have h : exp (-(π / 2) * exp (2 * |t|)) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) (exp_pos _).le)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) h) (by positivity)

private theorem shift_le {d h : ℝ} (hd : 0 ≤ d) (hh : 0 ≤ h) :
    thetaKtilde (d+h) ≤
      2 * thetaKtilde d * exp (9*h/2 - 3*(exp (2*h)-1)) := by
  apply (thetaKtilde_shift_ratio hd hh).trans
  have hstep : 9*h/2 - π * (exp (2*h)-1) ≤ 9*h/2 - 3*(exp (2*h)-1) := by
    have he : 1 ≤ exp (2*h) := one_le_exp (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr pi_gt_three.le) (sub_nonneg.mpr he)]
  rw [mul_right_comm 2]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hstep)
    (mul_nonneg (by norm_num) (thetaKtilde_pos _).le)

private theorem exponent_le {h : ℝ} (hh : 0 ≤ h) :
    9*h/2 - 3*(exp (2*h)-1) ≤ -3*h^2 - 3*h/2 := by
  have h₁ : 1+h ≤ exp h := by linarith [Real.add_one_le_exp h]
  have h₂ := pow_le_pow_left₀ (by linarith : 0 ≤ 1+h) h₁ 2
  rw [show 2*h = h+h by ring, exp_add]
  nlinarith

private theorem gauss_exponent_le {h : ℝ} (hh : 0 ≤ h) :
    9*h/2 - 3*(exp (2*h)-1) ≤ 342 + -16*h^2 := by
  have h₁ : 1+h/2 ≤ exp (h/2) := by linarith [Real.add_one_le_exp (h/2)]
  have h₂ := pow_le_pow_left₀ (by linarith : 0 ≤ 1+h/2) h₁ 4
  have h₃ : exp (2*h) = exp (h/2)^4 := by
    rw [← Real.exp_nat_mul]
    norm_num
    ring_nf
  rw [h₃]
  linarith [sq_nonneg (3*h^2-128), sq_nonneg h, pow_nonneg hh 3]


/-- One constant for the entire real line. Its size is not optimized. -/
noncomputable def thetaProfileNorm : ℝ :=
  1 + 2 * thetaKtilde 0 * exp 342

theorem one_le_thetaProfileNorm : 1 ≤ thetaProfileNorm :=
  le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (by norm_num) (thetaKtilde_pos _).le) (exp_pos _).le)

theorem thetaProfileNorm_pos : 0 < thetaProfileNorm :=
  zero_lt_one.trans_le one_le_thetaProfileNorm

theorem thetaProfileBound (t : ℝ) :
    thetaKtilde t ≤ thetaProfileNorm * exp (-16 * t^2) := by
  have he : thetaKtilde |t| = thetaKtilde t := by
    rcases le_total 0 t with hp | hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn, thetaKtilde_even]
  have h := shift_le (d := 0) le_rfl (abs_nonneg t)
  rw [zero_add, he] at h
  apply h.trans
  have hg := gauss_exponent_le (abs_nonneg t)
  rw [sq_abs] at hg
  have he' := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hg)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (thetaKtilde_pos 0).le)
  rw [exp_add, ← mul_assoc] at he'
  exact he'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (exp_pos _).le)

theorem theta_kernel : Kernel (fun t => thetaProfileNorm⁻¹ * thetaKtilde t) where
  cont := continuous_const.mul thetaKtilde_continuous
  even t := by rw [thetaKtilde_even]
  nonneg t := mul_nonneg (inv_nonneg.mpr thetaProfileNorm_pos.le) (thetaKtilde_pos t).le
  gauss t := (inv_mul_le_iff₀ thetaProfileNorm_pos).mpr (thetaProfileBound t)

/-- No cost depending on d or the height of the strip. -/
theorem theta_tail (M : ℝ) :
    TailBound (fun t => thetaProfileNorm⁻¹ * thetaKtilde t) M (2 * exp (M^2/12)) := by
  intro d h hd hh
  have h₁ : 9*h/2 - 3*(exp (2*h)-1) + M*h ≤ M^2/12 + -h := by
    linarith [exponent_le hh, sq_nonneg (M-6*h)]
  have hn : 0 ≤ thetaProfileNorm⁻¹ := inv_nonneg.mpr thetaProfileNorm_pos.le
  have h₂ := shift_le hd hh
  calc
    _ ≤ thetaProfileNorm⁻¹ *
        (2 * thetaKtilde d * exp (9*h/2 - 3*(exp (2*h)-1))) * exp (M*h) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hn) (exp_pos _).le
    _ = (thetaProfileNorm⁻¹ * (2 * thetaKtilde d)) *
        exp (9*h/2 - 3*(exp (2*h)-1) + M*h) := by rw [exp_add]; ring
    _ ≤ (thetaProfileNorm⁻¹ * (2 * thetaKtilde d)) * exp (M^2/12 + -h) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₁)
        (mul_nonneg hn (mul_nonneg (by norm_num) (thetaKtilde_pos d).le))
    _ = _ := by rw [exp_add]; ring

theorem theta_tail_all : ∀ M : ℝ, 0 < M → ∃ A : ℝ, 0 ≤ A ∧
    TailBound (fun t => thetaProfileNorm⁻¹ * thetaKtilde t) M A :=
  fun M _ => ⟨_, mul_nonneg (by norm_num) (exp_pos _).le, theta_tail M⟩

section Scaling

open MeasureTheory Set

theorem signedValue_scale (a : ℝ) (k : ℝ → ℝ) (t : ℝ) :
    signedValue (fun x => a * k x) t = a * signedValue k t := by
  unfold signedValue
  simp only [mul_assoc, integral_const_mul]

theorem crossTerm_scale (a : ℝ) (k : ℝ → ℝ) (z : ℂ) (u r l : ℝ) :
    crossTerm (fun x => a * k x) z u r l = ↑a * crossTerm k z u r l := by
  unfold crossTerm
  dsimp only
  split <;> simp only [Complex.ofReal_mul, mul_neg, mul_assoc]

theorem crossing_scale (a : ℝ) (k : ℝ → ℝ) (u : ℝ) (z : ℂ) :
    crossing (fun x => a * k x) u z = ↑a * crossing k u z := by
  unfold crossing
  simp_rw [crossTerm_scale, integral_const_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  ring

theorem remainder_scale (a : ℝ) (k : ℝ → ℝ) (u : ℝ) (z : ℂ) :
    remainder (fun x => a * k x) u z = ↑a * remainder k u z := by
  unfold remainder
  simp only [signedValue_scale, Complex.ofReal_mul, mul_assoc, integral_const_mul]

end Scaling

/-- Unscaled form for the theta transform. The multiplier for the
project's doubled completion is `fun z => 2*z*(z-1)`. The quantities in
this statement use exactly the unnormalized series in signed convolution. -/
theorem exists_theta_uniform (hw : PrimeRampWindow)
    (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, |signedValue thetaKtilde t| ≤ B)
    {U V c : ℂ → ℂ} {P : ℝ → ℂ → ℂ}
    (hc : ContinuousOn c {z : ℂ | 1/2 < z.re})
    (hid : ∀ t : ℝ, 10 ≤ t → ∀ z : ℂ, 1/2 < z.re →
      V z - U z * P t z = c z * (crossing thetaKtilde t z - remainder thetaKtilde t z)) :
    ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧
      ∀ K ⊆ {z : ℂ | 1/2 < z.re}, IsCompact K →
        TendstoUniformlyOn (fun n z => U z * P (u n) z) V atTop K := by
  refine exists_uniform_of_window hw theta_kernel theta_tail_all ?_
    (c := fun z => (thetaProfileNorm : ℂ) * c z) (continuousOn_const.mul hc) ?_
  · obtain ⟨B, hB, hb'⟩ := hb
    have ha := inv_nonneg.mpr thetaProfileNorm_pos.le
    refine ⟨thetaProfileNorm⁻¹ * B, mul_nonneg ha hB, ?_⟩
    filter_upwards [hb'] with t ht
    rw [signedValue_scale, abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left ht ha
  · intro t ht z hz
    have hn : (thetaProfileNorm : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr thetaProfileNorm_pos.ne'
    rw [hid t ht z hz, crossing_scale, remainder_scale, ← mul_sub,
      Complex.ofReal_inv, mul_mul_mul_comm, mul_inv_cancel₀ hn, one_mul]

#hp_natural theta_kernel
#hp_natural theta_tail_all
#hp_natural exists_theta_uniform
#print axioms exists_theta_uniform
#print axioms theta_kernel
#print axioms theta_tail_all

end HilbertPolya.PrimeEstimate
