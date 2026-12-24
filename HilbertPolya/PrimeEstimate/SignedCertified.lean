import HilbertPolya.PrimeEstimate.PrimeRamp
import HilbertPolya.PrimeEstimate.ThetaKernel
import HilbertPolya.Analytic.RectResidue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# `HilbertPolya.PrimeEstimate.SignedCertified`

Signed real-variable convolution identities and explicit prime-sum bounds.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Real
open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace HilbertPolya.PrimeEstimateSigned

/-! ### Part 1: Theta Primitives, Termwise Derivatives, and Modularity -/

/-- `thetaF t v = exp(-π v² e^{-2t})`, the Gaussian theta-kernel profile. -/
noncomputable def thetaF (t v : ℝ) : ℝ :=
  Real.exp (-Real.pi * v ^ 2 * Real.exp (-2 * t))

/-- `Q(t) = ∑'_{n ≥ 0} exp(-π (n+1)² e^{-2t})`. -/
noncomputable def thetaQ (t : ℝ) : ℝ :=
  ∑' n : ℕ, thetaF t ((n : ℝ) + 1)

/-- First derivative `Q'(t) = ∑'_{n ≥ 0} 2 v_n(t) exp(-v_n(t))`. -/
noncomputable def thetaQDeriv (t : ℝ) : ℝ :=
  ∑' n : ℕ,
    2 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * t)) *
      Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * t)))

/-- Second derivative `Q''(t) = ∑'_{n ≥ 0} (4 v_n(t)² - 4 v_n(t)) exp(-v_n(t))`. -/
noncomputable def thetaQDeriv2 (t : ℝ) : ℝ :=
  ∑' n : ℕ,
    (4 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * t)) ^ 2 -
      4 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * t))) *
      Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * t)))

/-- Third derivative `Q'''(t)` for termwise differentiation of `Q''` if needed;
here we only differentiate `Q` and `Q'`, using `thetaQDeriv2` directly. -/
noncomputable def thetaK (t : ℝ) : ℝ :=
  thetaQDeriv2 t - thetaQDeriv t

/-- Elementary bound `x * exp(-x) ≤ 2 * exp(-x/2)` for `x ≥ 0`. -/
private lemma mul_exp_neg_le {x : ℝ} :
    x * Real.exp (-x) ≤ 2 * Real.exp (-x / 2) := by
  have h1 : x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
  calc
    x * Real.exp (-x)
        ≤ (2 * Real.exp (x / 2)) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = 2 * Real.exp (-x / 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma harmonic_nonneg_real (n : ℕ) : (0 : ℝ) ≤ (harmonic n : ℝ) := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ n ih =>
    rw [harmonic_succ]; push_cast; positivity

private lemma thetaF_pos (t v : ℝ) : 0 < thetaF t v := Real.exp_pos _

/-- Elementary bound `x^2 * exp(-x) ≤ 16 * exp(-x/2)` for `x ≥ 0`. -/
private lemma sq_mul_exp_neg_le' {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-x) ≤ 16 * Real.exp (-x / 2) := by
  have h1 : x / 4 ≤ Real.exp (x / 4) := by linarith [Real.add_one_le_exp (x / 4)]
  have hsq : (x / 4) ^ 2 ≤ Real.exp (x / 4) ^ 2 := by nlinarith
  have hexp2 : Real.exp (x / 4) ^ 2 = Real.exp (x / 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp2] at hsq
  calc
    x ^ 2 * Real.exp (-x)
        ≤ (16 * Real.exp (x / 2)) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = 16 * Real.exp (-x / 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Geometric summability of `exp(-c * (n+1)^2)` for any `c > 0`. -/
private lemma summable_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => Real.exp (-c * ((n : ℝ) + 1) ^ 2)) := by
  have hr_lt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ => Real.exp (-c) * (Real.exp (-c)) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hgeom
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsq : (1 : ℝ) + (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  nlinarith

private lemma summable_thetaQ (t : ℝ) :
    Summable (fun n : ℕ => thetaF t ((n : ℝ) + 1)) := by
  have hc : 0 < Real.pi * Real.exp (-2 * t) := mul_pos Real.pi_pos (Real.exp_pos _)
  convert summable_exp_neg_mul_sq hc using 1
  ext n; unfold thetaF; congr 1; ring

private lemma summable_thetaQDeriv (t : ℝ) :
    Summable (fun n : ℕ =>
      2 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * t)) *
        Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * t)))) := by
  have hc : 0 < (Real.pi * Real.exp (-2 * t)) / 2 := by positivity
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_exp_neg_mul_sq hc).mul_left 4)
  set v : ℝ := Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * t)
  have hv : 0 ≤ v := by positivity
  calc
    2 * v * Real.exp (-v) = 2 * (v * Real.exp (-v)) := by ring
    _ ≤ 2 * (2 * Real.exp (-v / 2)) := mul_le_mul_of_nonneg_left mul_exp_neg_le (by norm_num)
    _ = 4 * Real.exp (-v / 2) := by ring
    _ = 4 * Real.exp (-(Real.pi * Real.exp (-2 * t) / 2) * ((n : ℝ) + 1) ^ 2) := by
          dsimp [v]; congr 2; ring

private lemma summable_thetaQDeriv2 (t : ℝ) :
    Summable (fun n : ℕ =>
      (4 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * t)) ^ 2 -
        4 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * t))) *
        Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * t)))) := by
  have hc : 0 < (Real.pi * Real.exp (-2 * t)) / 2 := by positivity
  refine Summable.of_norm_bounded ((summable_exp_neg_mul_sq hc).mul_left 72) fun n => ?_
  set v : ℝ := Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * t)
  have hv : 0 ≤ v := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : |4 * v ^ 2 - 4 * v| ≤ 4 * v ^ 2 + 4 * v := by
    calc |4 * v ^ 2 - 4 * v| ≤ |4 * v ^ 2| + |4 * v| := abs_sub _ _
      _ = 4 * v ^ 2 + 4 * v := by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have h2 := sq_mul_exp_neg_le' hv
  have h3 := mul_exp_neg_le (x := v)
  have heq : Real.exp (-v / 2) = Real.exp (-(Real.pi * Real.exp (-2 * t) / 2) * ((n : ℝ) + 1) ^ 2) := by
    dsimp [v]; congr 1; ring
  calc
    |4 * v ^ 2 - 4 * v| * Real.exp (-v)
        ≤ (4 * v ^ 2 + 4 * v) * Real.exp (-v) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 4 * (v ^ 2 * Real.exp (-v)) + 4 * (v * Real.exp (-v)) := by ring
    _ ≤ 4 * (16 * Real.exp (-v / 2)) + 4 * (2 * Real.exp (-v / 2)) := by linarith
    _ = 72 * Real.exp (-(Real.pi * Real.exp (-2 * t) / 2) * ((n : ℝ) + 1) ^ 2) := by rw [heq]; ring

private lemma hasDerivAt_thetaQ_term (n : ℕ) (y : ℝ) :
    HasDerivAt (fun x : ℝ => thetaF x ((n : ℝ) + 1))
      (2 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * y)) *
        Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * y)))) y := by
  have hlin : HasDerivAt (fun x : ℝ => -2 * x) (-2) y := by
    have := (hasDerivAt_id y).const_mul (-2 : ℝ)
    simpa [mul_one] using this
  have harg : HasDerivAt (fun x : ℝ => -Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * x))
      (-Real.pi * ((n : ℝ) + 1) ^ 2 * (Real.exp (-2 * y) * (-2))) y :=
    hlin.exp.const_mul _
  have hexp : Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * y)) =
      Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * y))) := by congr 1; ring
  have hval' : Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * y)) *
      (-Real.pi * ((n : ℝ) + 1) ^ 2 * (Real.exp (-2 * y) * (-2))) =
      2 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * y)) *
        Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * y))) := by
    rw [hexp]; ring
  have hd := harg.exp
  rw [hval'] at hd
  exact hd

/-- Termwise derivative of `thetaQ`. -/
theorem hasDerivAt_thetaQ (t : ℝ) : HasDerivAt thetaQ (thetaQDeriv t) t := by
  set c : ℝ := (Real.pi * Real.exp (-2 * (t + 1))) / 2
  have hc : 0 < c := by positivity
  change HasDerivAt (fun x : ℝ => ∑' n : ℕ, thetaF x ((n : ℝ) + 1))
    (∑' n : ℕ, 2 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * t)) *
      Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * t)))) t
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n x => thetaF x ((n : ℝ) + 1))
    (g' := fun n y => 2 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * y)) *
      Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * y))))
    (u := fun n : ℕ => 4 * Real.exp (-c * ((n : ℝ) + 1) ^ 2))
    (t := Ioo (t - 1) (t + 1)) (y₀ := t)
    ((summable_exp_neg_mul_sq hc).mul_left 4) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => hasDerivAt_thetaQ_term n y) (fun n y hy => ?_)
    ⟨by linarith, by linarith⟩ (summable_thetaQ t) ⟨by linarith, by linarith⟩
  set v : ℝ := Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * y)
  have hv : 0 ≤ v := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hle : Real.exp (-2 * (t + 1)) ≤ Real.exp (-2 * y) :=
    Real.exp_le_exp.mpr (by linarith [hy.2])
  have hv_lb : c * ((n : ℝ) + 1) ^ 2 ≤ v / 2 := by
    dsimp [c, v]
    have hnn : 0 ≤ Real.pi * ((n : ℝ) + 1) ^ 2 := by positivity
    linarith only [mul_le_mul_of_nonneg_left hle hnn]
  calc
    2 * v * Real.exp (-v) = 2 * (v * Real.exp (-v)) := by ring
    _ ≤ 2 * (2 * Real.exp (-v / 2)) := mul_le_mul_of_nonneg_left mul_exp_neg_le (by norm_num)
    _ = 4 * Real.exp (-v / 2) := by ring
    _ ≤ 4 * Real.exp (-c * ((n : ℝ) + 1) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          linarith

private lemma hasDerivAt_thetaQDeriv_term (n : ℕ) (y : ℝ) :
    HasDerivAt
      (fun x : ℝ =>
        2 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * x)) *
          Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * x))))
      ((4 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * y)) ^ 2 -
          4 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * y))) *
        Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * y)))) y := by
  have hlin : HasDerivAt (fun x : ℝ => -2 * x) (-2) y := by
    have := (hasDerivAt_id y).const_mul (-2 : ℝ)
    simpa [mul_one] using this
  have hv : HasDerivAt (fun x : ℝ => Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * x))
      (Real.pi * ((n : ℝ) + 1) ^ 2 * (Real.exp (-2 * y) * (-2))) y :=
    hlin.exp.const_mul _
  have hprod := (hv.const_mul 2).mul (hv.neg.exp)
  have hval : 2 * (Real.pi * ((n : ℝ) + 1) ^ 2 * (Real.exp (-2 * y) * (-2))) *
        Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * y))) +
      2 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * y)) *
        (Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * y))) *
          -(Real.pi * ((n : ℝ) + 1) ^ 2 * (Real.exp (-2 * y) * (-2)))) =
      (4 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * y)) ^ 2 -
        4 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * y))) *
      Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * y))) := by ring
  rw [← hval]
  exact hprod

/-- Termwise derivative of `thetaQDeriv`. -/
theorem hasDerivAt_thetaQDeriv (t : ℝ) : HasDerivAt thetaQDeriv (thetaQDeriv2 t) t := by
  set c : ℝ := (Real.pi * Real.exp (-2 * (t + 1))) / 2
  have hc : 0 < c := by positivity
  change HasDerivAt
    (fun x : ℝ => ∑' n : ℕ, 2 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * x)) *
      Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * x))))
    (∑' n : ℕ, (4 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * t)) ^ 2 -
      4 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * t))) *
      Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * t)))) t
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n x => 2 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * x)) *
      Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * x))))
    (g' := fun n y => (4 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * y)) ^ 2 -
      4 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * y))) *
      Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * y))))
    (u := fun n : ℕ => 72 * Real.exp (-c * ((n : ℝ) + 1) ^ 2))
    (t := Ioo (t - 1) (t + 1)) (y₀ := t)
    ((summable_exp_neg_mul_sq hc).mul_left 72) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => hasDerivAt_thetaQDeriv_term n y) (fun n y hy => ?_)
    ⟨by linarith, by linarith⟩ (summable_thetaQDeriv t) ⟨by linarith, by linarith⟩
  set v : ℝ := Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * y)
  have hv : 0 ≤ v := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : |4 * v ^ 2 - 4 * v| ≤ 4 * v ^ 2 + 4 * v := by
    calc |4 * v ^ 2 - 4 * v| ≤ |4 * v ^ 2| + |4 * v| := abs_sub _ _
      _ = 4 * v ^ 2 + 4 * v := by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hle : Real.exp (-2 * (t + 1)) ≤ Real.exp (-2 * y) :=
    Real.exp_le_exp.mpr (by linarith [hy.2])
  have hv_lb : c * ((n : ℝ) + 1) ^ 2 ≤ v / 2 := by
    dsimp [c, v]
    have hnn : 0 ≤ Real.pi * ((n : ℝ) + 1) ^ 2 := by positivity
    linarith only [mul_le_mul_of_nonneg_left hle hnn]
  calc
    |4 * v ^ 2 - 4 * v| * Real.exp (-v)
        ≤ (4 * v ^ 2 + 4 * v) * Real.exp (-v) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 4 * (v ^ 2 * Real.exp (-v)) + 4 * (v * Real.exp (-v)) := by ring
    _ ≤ 4 * (16 * Real.exp (-v / 2)) + 4 * (2 * Real.exp (-v / 2)) := by
          linarith [sq_mul_exp_neg_le' hv, mul_exp_neg_le (x := v)]
    _ = 72 * Real.exp (-v / 2) := by ring
    _ ≤ 72 * Real.exp (-c * ((n : ℝ) + 1) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          linarith

/-- Identification with Mathlib's `HurwitzZeta.evenKernel 0`. -/
lemma thetaQ_eq_evenKernel (t : ℝ) :
    1 + 2 * thetaQ t = HurwitzZeta.evenKernel 0 (Real.exp (-2 * t)) := by
  have h := HurwitzZeta.hasSum_nat_cosKernel₀ (0 : ℝ) (Real.exp_pos (-2 * t))
  have h0 : ((0 : ℝ) : UnitAddCircle) = 0 := by norm_cast
  rw [h0, ← HurwitzZeta.evenKernel_eq_cosKernel_of_zero] at h
  have hsum : HasSum (fun n : ℕ => 2 * thetaF t ((n : ℝ) + 1))
      (HurwitzZeta.evenKernel 0 (Real.exp (-2 * t)) - 1) := by
    refine h.congr_fun fun n => ?_
    unfold thetaF
    simp only [Real.cos_zero, mul_one, mul_zero, zero_mul]
  have hts : 2 * thetaQ t = HurwitzZeta.evenKernel 0 (Real.exp (-2 * t)) - 1 := by
    unfold thetaQ
    rw [← tsum_mul_left]
    exact hsum.tsum_eq
  linarith

/-- Jacobi theta functional equation for `thetaQ`:
`Q(t) = (e^t - 1) / 2 + e^t Q(-t)`. -/
theorem thetaQ_functional_eq (t : ℝ) :
    thetaQ t = (Real.exp t - 1) / 2 + Real.exp t * thetaQ (-t) := by
  have hfe := HurwitzZeta.evenKernel_functional_equation 0 (Real.exp (-2 * t))
  rw [← HurwitzZeta.evenKernel_eq_cosKernel_of_zero] at hfe
  have hinv : 1 / Real.exp (-2 * t) = Real.exp (-2 * (-t)) := by
    rw [one_div, ← Real.exp_neg]; congr 1; ring
  have hrpow : 1 / (Real.exp (-2 * t)) ^ (1 / 2 : ℝ) = Real.exp t := by
    rw [← Real.exp_mul, one_div, ← Real.exp_neg]; congr 1; ring
  rw [hinv, hrpow, ← thetaQ_eq_evenKernel t, ← thetaQ_eq_evenKernel (-t)] at hfe
  linarith

/-- Differentiated theta functional equation:
`Q'(t) = e^t / 2 + e^t (Q(-t) - Q'(-t))`. -/
theorem thetaQDeriv_functional_eq (t : ℝ) :
    thetaQDeriv t = Real.exp t / 2 + Real.exp t * (thetaQ (-t) - thetaQDeriv (-t)) := by
  have ha : HasDerivAt (fun x : ℝ => (Real.exp x - 1) / 2) (Real.exp t / 2) t := by
    simpa using ((Real.hasDerivAt_exp t).sub_const 1).div_const 2
  have hqneg : HasDerivAt (fun x : ℝ => thetaQ (-x)) (thetaQDeriv (-t) * (-1)) t := by
    simpa [Function.comp_def] using (hasDerivAt_thetaQ (-t)).comp t (hasDerivAt_id t).neg
  have hb := (Real.hasDerivAt_exp t).mul hqneg
  have h1 : HasDerivAt (fun x : ℝ => (Real.exp x - 1) / 2 + Real.exp x * thetaQ (-x))
      (Real.exp t / 2 + (Real.exp t * thetaQ (-t) + Real.exp t * (thetaQDeriv (-t) * (-1)))) t :=
    ha.add hb
  have h2 : HasDerivAt thetaQ
      (Real.exp t / 2 + (Real.exp t * thetaQ (-t) + Real.exp t * (thetaQDeriv (-t) * (-1)))) t :=
    h1.congr_of_eventuallyEq (Eventually.of_forall thetaQ_functional_eq)
  have hu := (hasDerivAt_thetaQ t).unique h2
  linarith

/-- Exact theta identity `Q'(t) - Q(t) = 1/2 - e^t Q'(-t)`. -/
theorem thetaQDeriv_sub_thetaQ (t : ℝ) :
    thetaQDeriv t - thetaQ t = 1 / 2 - Real.exp t * thetaQDeriv (-t) := by
  have h1 := thetaQ_functional_eq t
  have h2 := thetaQDeriv_functional_eq t
  linarith

/-- Second differentiated theta functional equation: `thetaK t = e^t * thetaK (-t)`. -/
theorem thetaK_functional_eq (t : ℝ) :
    thetaK t = Real.exp t * thetaK (-t) := by
  have ha : HasDerivAt (fun x : ℝ => Real.exp x / 2) (Real.exp t / 2) t := by
    simpa using (Real.hasDerivAt_exp t).div_const 2
  have hqneg : HasDerivAt (fun x : ℝ => thetaQ (-x)) (thetaQDeriv (-t) * (-1)) t := by
    simpa [Function.comp_def] using (hasDerivAt_thetaQ (-t)).comp t (hasDerivAt_id t).neg
  have hqdneg : HasDerivAt (fun x : ℝ => thetaQDeriv (-x)) (thetaQDeriv2 (-t) * (-1)) t := by
    simpa [Function.comp_def] using (hasDerivAt_thetaQDeriv (-t)).comp t (hasDerivAt_id t).neg
  have hb := (Real.hasDerivAt_exp t).mul (hqneg.sub hqdneg)
  have h1 : HasDerivAt (fun x : ℝ => Real.exp x / 2 + Real.exp x * (thetaQ (-x) - thetaQDeriv (-x)))
      (Real.exp t / 2 + (Real.exp t * (thetaQ (-t) - thetaQDeriv (-t)) +
        Real.exp t * (thetaQDeriv (-t) * (-1) - thetaQDeriv2 (-t) * (-1)))) t :=
    ha.add hb
  have h2 : HasDerivAt thetaQDeriv
      (Real.exp t / 2 + (Real.exp t * (thetaQ (-t) - thetaQDeriv (-t)) +
        Real.exp t * (thetaQDeriv (-t) * (-1) - thetaQDeriv2 (-t) * (-1)))) t :=
    h1.congr_of_eventuallyEq (Eventually.of_forall thetaQDeriv_functional_eq)
  have hQ2 := (hasDerivAt_thetaQDeriv t).unique h2
  have hQ1 := thetaQDeriv_functional_eq t
  unfold thetaK
  linarith

/-- Exact identity connecting `thetaK` and `HilbertPolya.thetaKtilde`:
`exp(-t/2) * thetaK t = thetaKtilde t` for ALL `t : ℝ`. -/
theorem exp_mul_thetaK_eq_thetaKtilde (t : ℝ) :
    Real.exp (-t / 2) * thetaK t = thetaKtilde t := by
  have hnonpos : ∀ s : ℝ, s ≤ 0 → Real.exp (-s / 2) * thetaK s = thetaKtilde s := by
    intro s hs
    have habs : |s| = -s := abs_of_nonpos hs
    unfold thetaK thetaQDeriv2 thetaQDeriv thetaKtilde
    rw [← (summable_thetaQDeriv2 s).tsum_sub (summable_thetaQDeriv s), habs]
    have hterm : ∀ n : ℕ,
        (4 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * s)) ^ 2 -
          4 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * s))) *
            Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * s))) -
          2 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * s)) *
            Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * s))) =
          thetaTerm s n := by
      intro n
      unfold thetaTerm
      dsimp only
      rw [habs]
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      have hexp : 2 * (-s) = -2 * s := by ring
      rw [hcast, hexp]
      ring
    simp_rw [hterm]
  rcases le_or_gt t 0 with ht | ht
  · exact hnonpos t ht
  · have hneg : -t ≤ 0 := by linarith
    have h1 := hnonpos (-t) hneg
    rw [thetaKtilde_even] at h1
    rw [thetaK_functional_eq t, ← mul_assoc, ← Real.exp_add,
      show -t / 2 + t = -(-t) / 2 by ring]
    exact h1

lemma thetaK_pos (t : ℝ) : 0 < thetaK t := by
  have h := exp_mul_thetaK_eq_thetaKtilde t
  have hp := thetaKtilde_pos t
  have he := Real.exp_pos (-t / 2)
  nlinarith

/-! ### Part 2: Double-Exponential Decay Bounds for `Q`, `Q'`, `K` at Negative Arguments -/

/-- Double-exponential bound on `thetaQ t` for `t ≤ 0`. -/
lemma thetaQ_le_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    thetaQ t ≤ 2 * Real.exp (-Real.pi * Real.exp (-2 * t)) := by
  set a : ℝ := Real.pi * Real.exp (-2 * t)
  have ha : 3 < a := by
    have h1 : (1 : ℝ) ≤ Real.exp (-2 * t) := Real.one_le_exp (by linarith)
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    dsimp [a]; nlinarith
  have hr_lt : Real.exp (-3) < 1 / 2 := by
    have h1 : (2 : ℝ) < Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
    have hmul : Real.exp (-3) * Real.exp 3 = 1 := by rw [← Real.exp_add]; norm_num
    have hpos : 0 < Real.exp (-3) := Real.exp_pos _
    nlinarith
  have hterm : ∀ n : ℕ, thetaF t ((n : ℝ) + 1) ≤ Real.exp (-a) * (Real.exp (-3)) ^ n := by
    intro n
    unfold thetaF
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hsq : (1 : ℝ) + (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have ha_eq : -Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * t) = -a * ((n : ℝ) + 1) ^ 2 := by
      dsimp [a]; ring
    rw [ha_eq]
    nlinarith
  have hsum := (summable_thetaQ t).tsum_le_tsum hterm
    ((summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)).mul_left _)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith)] at hsum
  have hinv : (1 - Real.exp (-3))⁻¹ ≤ 2 := by
    have hmul : (1 - Real.exp (-3)) * (1 - Real.exp (-3))⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    nlinarith
  calc
    thetaQ t ≤ Real.exp (-a) * (1 - Real.exp (-3))⁻¹ := hsum
    _ ≤ Real.exp (-a) * 2 := mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le
    _ = 2 * Real.exp (-Real.pi * Real.exp (-2 * t)) := by dsimp [a]; ring

/-- Double-exponential bound on `thetaQDeriv t` for `t ≤ 0`. -/
lemma thetaQDeriv_le_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    thetaQDeriv t ≤ 8 * Real.exp (-(Real.pi / 2) * Real.exp (-2 * t)) := by
  set a : ℝ := (Real.pi / 2) * Real.exp (-2 * t)
  have ha : 3 / 2 < a := by
    have h1 : (1 : ℝ) ≤ Real.exp (-2 * t) := Real.one_le_exp (by linarith)
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    dsimp [a]; nlinarith
  have hr_lt : Real.exp (-(3 / 2 : ℝ)) < 1 / 2 := by
    have h1 : (2 : ℝ) < Real.exp (3 / 2 : ℝ) := by linarith [Real.add_one_le_exp (3 / 2 : ℝ)]
    have hmul : Real.exp (-(3 / 2 : ℝ)) * Real.exp (3 / 2 : ℝ) = 1 := by rw [← Real.exp_add]; norm_num
    have hpos : 0 < Real.exp (-(3 / 2 : ℝ)) := Real.exp_pos _
    nlinarith
  have hterm : ∀ n : ℕ,
      2 * (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * t)) *
        Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * t))) ≤
      (4 * Real.exp (-a)) * (Real.exp (-(3 / 2 : ℝ))) ^ n := by
    intro n
    set v : ℝ := Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * t)
    have hv : 0 ≤ v := by positivity
    have h1 : 2 * v * Real.exp (-v) ≤ 4 * Real.exp (-v / 2) := by
      have := mul_exp_neg_le (x := v); linarith
    have h2 : Real.exp (-v / 2) ≤ Real.exp (-a) * (Real.exp (-(3 / 2 : ℝ))) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hsq : (1 : ℝ) + (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      have hveq : v / 2 = a * ((n : ℝ) + 1) ^ 2 := by dsimp [v, a]; ring
      nlinarith
    calc
      2 * v * Real.exp (-v) ≤ 4 * Real.exp (-v / 2) := h1
      _ ≤ 4 * (Real.exp (-a) * (Real.exp (-(3 / 2 : ℝ))) ^ n) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = (4 * Real.exp (-a)) * (Real.exp (-(3 / 2 : ℝ))) ^ n := by ring
  have hsum := (summable_thetaQDeriv t).tsum_le_tsum hterm
    ((summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)).mul_left _)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith)] at hsum
  have hinv : (1 - Real.exp (-(3 / 2 : ℝ)))⁻¹ ≤ 2 := by
    have hmul : (1 - Real.exp (-(3 / 2 : ℝ))) * (1 - Real.exp (-(3 / 2 : ℝ)))⁻¹ = 1 :=
      mul_inv_cancel₀ (by linarith)
    nlinarith
  calc
    thetaQDeriv t ≤ (4 * Real.exp (-a)) * (1 - Real.exp (-(3 / 2 : ℝ)))⁻¹ := hsum
    _ ≤ (4 * Real.exp (-a)) * 2 := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 8 * Real.exp (-(Real.pi / 2) * Real.exp (-2 * t)) := by dsimp [a]; ring

lemma thetaQ_nonneg (t : ℝ) : 0 ≤ thetaQ t :=
  tsum_nonneg fun _ => (Real.exp_pos _).le

lemma thetaQDeriv_nonneg (t : ℝ) : 0 ≤ thetaQDeriv t :=
  tsum_nonneg fun _ => by positivity

/-- Bound on `|Q'(t) - Q(t)|` for `t ≥ 0`: bounded by `9`! -/
lemma abs_thetaQDeriv_sub_thetaQ_le {t : ℝ} (ht : 0 ≤ t) :
    |thetaQDeriv t - thetaQ t| ≤ 9 := by
  rw [thetaQDeriv_sub_thetaQ t]
  have hqd := thetaQDeriv_le_of_nonpos (show -t ≤ 0 by linarith)
  have hqd0 : 0 ≤ thetaQDeriv (-t) := thetaQDeriv_nonneg (-t)
  have hexp_bound : Real.exp t * Real.exp (-(Real.pi / 2) * Real.exp (2 * t)) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have hprod : Real.exp t * thetaQDeriv (-t) ≤ 8 := by
    have h2 : -2 * (-t) = 2 * t := by ring
    rw [h2] at hqd
    calc
      Real.exp t * thetaQDeriv (-t)
          ≤ Real.exp t * (8 * Real.exp (-(Real.pi / 2) * Real.exp (2 * t))) :=
            mul_le_mul_of_nonneg_left hqd (Real.exp_pos _).le
      _ = 8 * (Real.exp t * Real.exp (-(Real.pi / 2) * Real.exp (2 * t))) := by ring
      _ ≤ 8 * 1 := mul_le_mul_of_nonneg_left hexp_bound (by norm_num)
      _ = 8 := mul_one 8
  have hprod0 : 0 ≤ Real.exp t * thetaQDeriv (-t) := mul_nonneg (Real.exp_pos _).le hqd0
  rw [abs_le]
  constructor <;> linarith

/-- Bound on `e^{-t} Q(t)` for `t ≥ 0`: `e^{-t} Q(t) ≤ 3`. -/
lemma exp_neg_mul_thetaQ_le {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) * thetaQ t ≤ 3 := by
  rw [thetaQ_functional_eq t]
  have hq := thetaQ_le_of_nonpos (show -t ≤ 0 by linarith)
  have hq1 : thetaQ (-t) ≤ 2 := by
    refine le_trans hq ?_
    have hneg : -Real.pi * Real.exp (-2 * -t) ≤ 0 := by
      linarith [mul_nonneg Real.pi_pos.le (Real.exp_pos (-2 * -t)).le]
    have : Real.exp (-Real.pi * Real.exp (-2 * -t)) ≤ 1 := Real.exp_le_one_iff.mpr hneg
    linarith
  have h1 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; norm_num
  have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h3 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  nlinarith

/-! ### Part 3: Exact FTC / IBP Convolution Formulas (`signed convolution (5)`) -/

/-- Continuity of `thetaQDeriv2` via uniform geometric domination on `(t - 1, t + 1)`. -/
lemma continuous_thetaQDeriv2 : Continuous thetaQDeriv2 := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  set c : ℝ := (Real.pi * Real.exp (-2 * (t + 1))) / 2
  have hc : 0 < c := by positivity
  have hcontOn : ContinuousOn thetaQDeriv2 (Ioo (t - 1) (t + 1)) := by
    refine continuousOn_tsum (u := fun n : ℕ => 72 * Real.exp (-c * ((n : ℝ) + 1) ^ 2))
      (fun n => by fun_prop) ((summable_exp_neg_mul_sq hc).mul_left 72) fun n y hy => ?_
    set v : ℝ := Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * y)
    have hv : 0 ≤ v := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |4 * v ^ 2 - 4 * v| ≤ 4 * v ^ 2 + 4 * v := by
      calc |4 * v ^ 2 - 4 * v| ≤ |4 * v ^ 2| + |4 * v| := abs_sub _ _
        _ = 4 * v ^ 2 + 4 * v := by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hle : Real.exp (-2 * (t + 1)) ≤ Real.exp (-2 * y) :=
      Real.exp_le_exp.mpr (by linarith [hy.2])
    have hv_lb : c * ((n : ℝ) + 1) ^ 2 ≤ v / 2 := by
      dsimp [c, v]
      have hnn : 0 ≤ Real.pi * ((n : ℝ) + 1) ^ 2 := by positivity
      nlinarith
    calc
      |4 * v ^ 2 - 4 * v| * Real.exp (-v)
          ≤ (4 * v ^ 2 + 4 * v) * Real.exp (-v) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 4 * (v ^ 2 * Real.exp (-v)) + 4 * (v * Real.exp (-v)) := by ring
      _ ≤ 4 * (16 * Real.exp (-v / 2)) + 4 * (2 * Real.exp (-v / 2)) := by
            linarith [sq_mul_exp_neg_le' hv, mul_exp_neg_le (x := v)]
      _ = 72 * Real.exp (-v / 2) := by ring
      _ ≤ 72 * Real.exp (-c * ((n : ℝ) + 1) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            linarith
  exact hcontOn.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)

lemma continuous_thetaQ : Continuous thetaQ :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_thetaQ t).continuousAt

lemma continuous_thetaQDeriv : Continuous thetaQDeriv :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_thetaQDeriv t).continuousAt

lemma continuous_thetaK : Continuous thetaK :=
  continuous_thetaQDeriv2.sub continuous_thetaQDeriv

/-- Rapid decay of `thetaK (t - r)` for `r ≥ t`:
`thetaK (t - r) ≤ 128 * exp(-(π/2) * exp(2(r - t)))`. -/
lemma thetaK_le_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    thetaK s ≤ 128 * Real.exp (-(Real.pi / 2) * Real.exp (-2 * s)) := by
  have h1 := exp_mul_thetaK_eq_thetaKtilde s
  have h2 := thetaKtilde_double_exp_decay s
  have habs : |s| = -s := abs_of_nonpos hs
  rw [habs] at h2
  have h3 : Real.exp (-s / 2) * thetaK s ≤
      Real.exp (-s / 2) * (128 * Real.exp (-(Real.pi / 2) * Real.exp (-2 * s))) := by
    rw [h1]
    calc
      thetaKtilde s ≤ 128 * Real.exp (-s / 2 - (Real.pi / 2) * Real.exp (2 * -s)) := h2
      _ = Real.exp (-s / 2) * (128 * Real.exp (-(Real.pi / 2) * Real.exp (-2 * s))) := by
            rw [show -s / 2 - (Real.pi / 2) * Real.exp (2 * -s) =
              -s / 2 + -(Real.pi / 2) * Real.exp (-2 * s) by ring, Real.exp_add]
            ring
  exact le_of_mul_le_mul_left h3 (Real.exp_pos _)

/-- Double-exponential domination: for `r ≥ max (2 * t) 0 + 2`,
`exp(-(π/2) * exp(2(r - t))) ≤ exp(-3 * r)`. -/
private lemma double_exp_le_exp_neg_three {t r : ℝ} (hr : max (2 * t) 0 + 2 ≤ r) :
    Real.exp (-(Real.pi / 2) * Real.exp (2 * (r - t))) ≤ Real.exp (-3 * r) := by
  refine Real.exp_le_exp.mpr ?_
  have h1 : 2 * t + 2 ≤ r := by linarith [le_max_left (2 * t) 0]
  have hr2 : 2 ≤ r := by linarith [le_max_right (2 * t) 0]
  have hdiff : r ≤ 2 * (r - t) := by linarith
  have hexp1 : 1 + 2 * (r - t) + (2 * (r - t)) ^ 2 / 2 ≤ Real.exp (2 * (r - t)) := by
    have hq := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * (r - t) by linarith) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hq
    linarith
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

/-- Exact single-ramp integral:
For `m ≥ 1`, `∫ r in Ioi 0, thetaK (t - r) * max (exp r / m - 1) 0 = thetaQ (t - log m)`. -/
theorem integral_thetaK_single_ramp (t : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∫ r in Ioi (0 : ℝ), thetaK (t - r) * max (Real.exp r / (m : ℝ) - 1) 0 =
      thetaQ (t - Real.log (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge1
  set ℓ : ℝ := Real.log (m : ℝ)
  have hzero : ∀ r ∈ Ioi (0 : ℝ), r ∉ Ioi ℓ →
      thetaK (t - r) * max (Real.exp r / (m : ℝ) - 1) 0 = 0 := by
    intro r _ hr
    rw [mem_Ioi, not_lt] at hr
    have hle : Real.exp r ≤ (m : ℝ) := by
      rw [← Real.exp_log hm_pos]; exact Real.exp_le_exp.mpr hr
    have hsub : Real.exp r / (m : ℝ) - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_iff₀ hm_pos, one_mul]; exact hle
    simp [max_eq_right hsub]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioi_subset_Ioi hlog0) (fun r hr => hzero r hr.1 hr.2)]
  have hcongr : EqOn
      (fun r : ℝ => thetaK (t - r) * max (Real.exp r / (m : ℝ) - 1) 0)
      (fun r : ℝ => thetaK (t - r) * (Real.exp r / (m : ℝ) - 1))
      (Ioi ℓ) := by
    intro r hr
    rw [mem_Ioi] at hr
    have hge : (m : ℝ) ≤ Real.exp r := by
      rw [← Real.exp_log hm_pos]; exact Real.exp_le_exp.mpr hr.le
    have hnn : 0 ≤ Real.exp r / (m : ℝ) - 1 := by
      rw [sub_nonneg, le_div_iff₀ hm_pos, one_mul]; exact hge
    dsimp only
    rw [max_eq_left hnn]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  -- Exact antiderivative `H(r) = (-Q'(t-r) + Q(t-r)) * (e^r/m - 1) - (e^r/m) * Q(t-r)`:
  let H : ℝ → ℝ := fun r =>
    (-thetaQDeriv (t - r) + thetaQ (t - r)) * (Real.exp r / (m : ℝ) - 1) -
      (Real.exp r / (m : ℝ)) * thetaQ (t - r)
  have hderiv : ∀ r ∈ Ici ℓ, HasDerivAt H (thetaK (t - r) * (Real.exp r / (m : ℝ) - 1)) r := by
    intro r _
    have hsub : HasDerivAt (fun x : ℝ => t - x) (-1) r := by
      simpa using (hasDerivAt_id r).const_sub t
    have hQ : HasDerivAt (fun x : ℝ => thetaQ (t - x)) (-thetaQDeriv (t - r)) r := by
      simpa [Function.comp_def] using (hasDerivAt_thetaQ (t - r)).comp r hsub
    have hQd : HasDerivAt (fun x : ℝ => thetaQDeriv (t - x)) (-thetaQDeriv2 (t - r)) r := by
      simpa [Function.comp_def] using (hasDerivAt_thetaQDeriv (t - r)).comp r hsub
    have hexp : HasDerivAt (fun x : ℝ => Real.exp x / (m : ℝ)) (Real.exp r / (m : ℝ)) r :=
      (Real.hasDerivAt_exp r).div_const (m : ℝ)
    have h1 := ((hQd.neg.add hQ).mul (hexp.sub_const 1)).sub (hexp.mul hQ)
    have hval : (- -thetaQDeriv2 (t - r) + -thetaQDeriv (t - r)) * (Real.exp r / (m : ℝ) - 1) +
        (-thetaQDeriv (t - r) + thetaQ (t - r)) * (Real.exp r / (m : ℝ)) -
        (Real.exp r / (m : ℝ) * thetaQ (t - r) + Real.exp r / (m : ℝ) * -thetaQDeriv (t - r)) =
        thetaK (t - r) * (Real.exp r / (m : ℝ) - 1) := by unfold thetaK; ring
    rw [← hval]
    exact h1
  have hcont : Continuous (fun r : ℝ => thetaK (t - r) * (Real.exp r / (m : ℝ) - 1)) :=
    (continuous_thetaK.comp (continuous_const.sub continuous_id)).mul (by fun_prop)
  set R₀ : ℝ := max (max (2 * t) 0 + 2) (max ℓ (t + 1))
  have htail_int : IntegrableOn (fun r : ℝ => thetaK (t - r) * (Real.exp r / (m : ℝ) - 1)) (Ioi R₀) := by
    have hdom : IntegrableOn (fun r : ℝ => 128 * Real.exp (-2 * r)) (Ioi R₀) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) R₀).const_mul 128
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [mem_Ioi] at hr
    have hrR : max (2 * t) 0 + 2 ≤ r := le_trans (le_max_left _ _) hr.le
    have htr : t - r ≤ 0 := by linarith [le_trans (le_max_right (max (2 * t) 0 + 2) (max ℓ (t + 1))) hr.le, le_max_right ℓ (t + 1)]
    have hge : (m : ℝ) ≤ Real.exp r := by
      have hℓr : ℓ ≤ r := le_trans (le_trans (le_max_left ℓ (t + 1)) (le_max_right _ _)) hr.le
      rw [← Real.exp_log hm_pos]; exact Real.exp_le_exp.mpr hℓr
    have hnn : 0 ≤ Real.exp r / (m : ℝ) - 1 := by
      rw [sub_nonneg, le_div_iff₀ hm_pos, one_mul]; exact hge
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (thetaK_pos _).le hnn)]
    have hK := thetaK_le_of_nonpos htr
    rw [show -2 * (t - r) = 2 * (r - t) by ring] at hK
    have hde := double_exp_le_exp_neg_three hrR
    have hrm : Real.exp r / (m : ℝ) - 1 ≤ Real.exp r := by
      have h1 : Real.exp r / (m : ℝ) ≤ Real.exp r := div_le_self (Real.exp_pos _).le hm_ge1
      linarith
    calc
      thetaK (t - r) * (Real.exp r / (m : ℝ) - 1)
          ≤ (128 * Real.exp (-3 * r)) * Real.exp r :=
            mul_le_mul (le_trans hK (mul_le_mul_of_nonneg_left hde (by norm_num))) hrm hnn (by positivity)
      _ = 128 * Real.exp (-2 * r) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hint : IntegrableOn (fun r : ℝ => thetaK (t - r) * (Real.exp r / (m : ℝ) - 1)) (Ioi ℓ) := by
    have hℓR : ℓ ≤ R₀ := le_trans (le_max_left ℓ (t + 1)) (le_max_right _ _)
    have h1 : IntegrableOn (fun r : ℝ => thetaK (t - r) * (Real.exp r / (m : ℝ) - 1)) (Ioc ℓ R₀) :=
      hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hunion : Ioi ℓ = Ioc ℓ R₀ ∪ Ioi R₀ := (Ioc_union_Ioi_eq_Ioi hℓR).symm
    rw [hunion]
    exact h1.union htail_int
  have htend : Tendsto H atTop (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ => 12 * Real.exp (-2 * r)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).const_mul 12
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop R₀] with r hr
    have hrR : max (2 * t) 0 + 2 ≤ r := le_trans (le_max_left _ _) hr
    have htr : t - r ≤ 0 := by
      have : t + 1 ≤ r := le_trans (le_trans (le_max_right ℓ (t + 1)) (le_max_right _ _)) hr
      linarith
    have hQ := thetaQ_le_of_nonpos htr
    have hQd := thetaQDeriv_le_of_nonpos htr
    have hde := double_exp_le_exp_neg_three hrR
    have hQ_le : thetaQ (t - r) ≤ 2 * Real.exp (-3 * r) := by
      refine le_trans hQ ?_
      refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.mpr ?_) hde) (by norm_num)
      have hpos : 0 ≤ Real.exp (2 * (r - t)) := (Real.exp_pos _).le
      have hpi : 0 < Real.pi := Real.pi_pos
      have heq : -2 * (t - r) = 2 * (r - t) := by ring
      rw [heq]; nlinarith
    have hQd_le : thetaQDeriv (t - r) ≤ 8 * Real.exp (-3 * r) := by
      refine le_trans hQd ?_
      rw [show -2 * (t - r) = 2 * (r - t) by ring]
      exact mul_le_mul_of_nonneg_left hde (by norm_num)
    have hrm_le : |Real.exp r / (m : ℝ) - 1| ≤ Real.exp r := by
      have hge : 1 ≤ Real.exp r := Real.one_le_exp (by linarith [le_max_right (2 * t) 0])
      have h1 : Real.exp r / (m : ℝ) ≤ Real.exp r := div_le_self (Real.exp_pos _).le hm_ge1
      rw [abs_le]
      constructor <;> linarith [div_nonneg (Real.exp_pos r).le hm_pos.le]
    have hexpm_le : Real.exp r / (m : ℝ) ≤ Real.exp r := div_le_self (Real.exp_pos _).le hm_ge1
    rw [Real.norm_eq_abs]
    dsimp [H]
    have hQ0 : 0 ≤ thetaQ (t - r) := thetaQ_nonneg _
    have hQd0 : 0 ≤ thetaQDeriv (t - r) := thetaQDeriv_nonneg _
    have h1 : |(-thetaQDeriv (t - r) + thetaQ (t - r)) * (Real.exp r / (m : ℝ) - 1)| ≤
        (thetaQDeriv (t - r) + thetaQ (t - r)) * Real.exp r := by
      rw [abs_mul]
      refine mul_le_mul ?_ hrm_le (abs_nonneg _) (by linarith)
      rw [abs_le]; constructor <;> linarith
    have h2 : |(Real.exp r / (m : ℝ)) * thetaQ (t - r)| ≤ Real.exp r * thetaQ (t - r) := by
      rw [abs_of_nonneg (mul_nonneg (div_nonneg (Real.exp_pos _).le hm_pos.le) hQ0)]
      exact mul_le_mul_of_nonneg_right hexpm_le hQ0
    calc
      |(-thetaQDeriv (t - r) + thetaQ (t - r)) * (Real.exp r / (m : ℝ) - 1) -
          (Real.exp r / (m : ℝ)) * thetaQ (t - r)|
          ≤ |(-thetaQDeriv (t - r) + thetaQ (t - r)) * (Real.exp r / (m : ℝ) - 1)| +
              |(Real.exp r / (m : ℝ)) * thetaQ (t - r)| := abs_sub _ _
      _ ≤ (thetaQDeriv (t - r) + thetaQ (t - r)) * Real.exp r + Real.exp r * thetaQ (t - r) :=
            add_le_add h1 h2
      _ ≤ (8 * Real.exp (-3 * r) + 2 * Real.exp (-3 * r)) * Real.exp r +
            Real.exp r * (2 * Real.exp (-3 * r)) := by nlinarith [Real.exp_pos r]
      _ = 12 * (Real.exp (-3 * r) * Real.exp r) := by ring
      _ = 12 * Real.exp (-2 * r) := by rw [← Real.exp_add]; congr 2; ring
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [hI]
  dsimp [H, ℓ]
  rw [Real.exp_log hm_pos, div_self hm_pos.ne']
  ring

/-- Integrability of `r ↦ exp r * thetaQ (t - r)` on `Ioi 0`. -/
lemma integrableOn_exp_mul_thetaQ (t : ℝ) :
    IntegrableOn (fun r : ℝ => Real.exp r * thetaQ (t - r)) (Ioi (0 : ℝ)) := by
  have hcont : Continuous (fun r : ℝ => Real.exp r * thetaQ (t - r)) :=
    Real.continuous_exp.mul (continuous_thetaQ.comp (continuous_const.sub continuous_id))
  set R₀ : ℝ := max (max (2 * t) 0 + 2) (t + 1)
  have hR0 : 0 ≤ R₀ := by linarith [le_max_right (2 * t) 0, le_max_left (max (2 * t) 0 + 2) (t + 1)]
  have htail : IntegrableOn (fun r : ℝ => Real.exp r * thetaQ (t - r)) (Ioi R₀) := by
    have hdom : IntegrableOn (fun r : ℝ => 2 * Real.exp (-2 * r)) (Ioi R₀) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) R₀).const_mul 2
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [mem_Ioi] at hr
    have hrR : max (2 * t) 0 + 2 ≤ r := le_trans (le_max_left _ _) hr.le
    have htr : t - r ≤ 0 := by linarith [le_trans (le_max_right _ _) hr.le]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (thetaQ_nonneg _))]
    have hQ := thetaQ_le_of_nonpos htr
    have hde := double_exp_le_exp_neg_three hrR
    have hQ_le : thetaQ (t - r) ≤ 2 * Real.exp (-3 * r) := by
      refine le_trans hQ ?_
      refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.mpr ?_) hde) (by norm_num)
      have hpos : 0 ≤ Real.exp (2 * (r - t)) := (Real.exp_pos _).le
      have hpi : 0 < Real.pi := Real.pi_pos
      have heq : -2 * (t - r) = 2 * (r - t) := by ring
      rw [heq]; nlinarith
    calc
      Real.exp r * thetaQ (t - r) ≤ Real.exp r * (2 * Real.exp (-3 * r)) :=
        mul_le_mul_of_nonneg_left hQ_le (Real.exp_pos _).le
      _ = 2 * Real.exp (-2 * r) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hhead : IntegrableOn (fun r : ℝ => Real.exp r * thetaQ (t - r)) (Ioc 0 R₀) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← Ioc_union_Ioi_eq_Ioi hR0]
  exact hhead.union htail

/-- Integrability of `r ↦ thetaK (t - r) * ((1 + γ_E - r) * exp r)` on `Ioi 0`. -/
lemma integrableOn_thetaK_centering (t : ℝ) :
    IntegrableOn
      (fun r : ℝ => thetaK (t - r) * ((1 + Real.eulerMascheroniConstant - r) * Real.exp r))
      (Ioi (0 : ℝ)) := by
  have hcont : Continuous
      (fun r : ℝ => thetaK (t - r) * ((1 + Real.eulerMascheroniConstant - r) * Real.exp r)) :=
    (continuous_thetaK.comp (continuous_const.sub continuous_id)).mul (by fun_prop)
  set R₀ : ℝ := max (max (2 * t) 0 + 2) (t + 1)
  have hR0 : 0 ≤ R₀ := by linarith [le_max_right (2 * t) 0, le_max_left (max (2 * t) 0 + 2) (t + 1)]
  have htail : IntegrableOn
      (fun r : ℝ => thetaK (t - r) * ((1 + Real.eulerMascheroniConstant - r) * Real.exp r))
      (Ioi R₀) := by
    have hdom : IntegrableOn (fun r : ℝ => 256 * Real.exp (-r)) (Ioi R₀) :=
      (integrableOn_exp_neg_Ioi R₀).const_mul 256
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [mem_Ioi] at hr
    have hrR : max (2 * t) 0 + 2 ≤ r := le_trans (le_max_left _ _) hr.le
    have hr2 : 2 ≤ r := by linarith [le_max_right (2 * t) 0]
    have htr : t - r ≤ 0 := by linarith [le_trans (le_max_right _ _) hr.le]
    have hγ1 : 1 / 2 < Real.eulerMascheroniConstant := Real.one_half_lt_eulerMascheroniConstant
    have hγ2 : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
    have hlin : |1 + Real.eulerMascheroniConstant - r| ≤ 2 * Real.exp r := by
      have hexp : 1 + r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
      rw [abs_le]; constructor <;> linarith
    have hK := thetaK_le_of_nonpos htr
    rw [show -2 * (t - r) = 2 * (r - t) by ring] at hK
    have hde := double_exp_le_exp_neg_three hrR
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (thetaK_pos _), abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      thetaK (t - r) * (|1 + Real.eulerMascheroniConstant - r| * Real.exp r)
          ≤ (128 * Real.exp (-3 * r)) * ((2 * Real.exp r) * Real.exp r) :=
            mul_le_mul (le_trans hK (mul_le_mul_of_nonneg_left hde (by norm_num)))
              (mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le)
              (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (by positivity)
      _ = 256 * (Real.exp (-3 * r) * Real.exp r * Real.exp r) := by ring
      _ = 256 * Real.exp (-r) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have hhead : IntegrableOn
      (fun r : ℝ => thetaK (t - r) * ((1 + Real.eulerMascheroniConstant - r) * Real.exp r))
      (Ioc 0 R₀) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← Ioc_union_Ioi_eq_Ioi hR0]
  exact hhead.union htail

/-- Exact centering integral:
`∫ r in Ioi 0, thetaK (t - r) * ((1 + γ_E - r) * exp r) = -(∫ r in Ioi 0, exp r * thetaQ (t - r)) - thetaQ t + (1 + γ_E) * thetaQDeriv t`. -/
theorem integral_thetaK_centering (t : ℝ) :
    ∫ r in Ioi (0 : ℝ),
        thetaK (t - r) * ((1 + Real.eulerMascheroniConstant - r) * Real.exp r) =
      -(∫ r in Ioi (0 : ℝ), Real.exp r * thetaQ (t - r)) - thetaQ t +
        (1 + Real.eulerMascheroniConstant) * thetaQDeriv t := by
  let H : ℝ → ℝ := fun r =>
    (1 + Real.eulerMascheroniConstant - r) * Real.exp r * (-thetaQDeriv (t - r)) +
      Real.exp r * thetaQ (t - r)
  have hderiv : ∀ r ∈ Ici (0 : ℝ),
      HasDerivAt H
        (thetaK (t - r) * ((1 + Real.eulerMascheroniConstant - r) * Real.exp r) +
          Real.exp r * thetaQ (t - r)) r := by
    intro r _
    have hsub : HasDerivAt (fun x : ℝ => t - x) (-1) r := by
      simpa using (hasDerivAt_id r).const_sub t
    have hQ : HasDerivAt (fun x : ℝ => thetaQ (t - x)) (-thetaQDeriv (t - r)) r := by
      simpa [Function.comp_def] using (hasDerivAt_thetaQ (t - r)).comp r hsub
    have hQd : HasDerivAt (fun x : ℝ => thetaQDeriv (t - x)) (-thetaQDeriv2 (t - r)) r := by
      simpa [Function.comp_def] using (hasDerivAt_thetaQDeriv (t - r)).comp r hsub
    have hlin : HasDerivAt (fun x : ℝ => 1 + Real.eulerMascheroniConstant - x) (-1) r := by
      simpa using (hasDerivAt_id r).const_sub (1 + Real.eulerMascheroniConstant)
    have h1 := ((hlin.mul (Real.hasDerivAt_exp r)).mul hQd.neg).add ((Real.hasDerivAt_exp r).mul hQ)
    have hval : (-1 * Real.exp r + (1 + Real.eulerMascheroniConstant - r) * Real.exp r) *
        (-thetaQDeriv (t - r)) +
        ((1 + Real.eulerMascheroniConstant - r) * Real.exp r) * (- -thetaQDeriv2 (t - r)) +
        (Real.exp r * thetaQ (t - r) + Real.exp r * (-thetaQDeriv (t - r))) =
        thetaK (t - r) * ((1 + Real.eulerMascheroniConstant - r) * Real.exp r) +
          Real.exp r * thetaQ (t - r) := by unfold thetaK; ring
    rw [← hval]
    exact h1
  have hint : IntegrableOn
      (fun r : ℝ =>
        thetaK (t - r) * ((1 + Real.eulerMascheroniConstant - r) * Real.exp r) +
          Real.exp r * thetaQ (t - r))
      (Ioi (0 : ℝ)) :=
    (integrableOn_thetaK_centering t).add (integrableOn_exp_mul_thetaQ t)
  set R₀ : ℝ := max (max (2 * t) 0 + 2) (t + 1)
  have htend : Tendsto H atTop (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ => 18 * Real.exp (-r)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0))).const_mul 18
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop R₀] with r hr
    have hrR : max (2 * t) 0 + 2 ≤ r := le_trans (le_max_left _ _) hr
    have hr2 : 2 ≤ r := by linarith [le_max_right (2 * t) 0]
    have htr : t - r ≤ 0 := by linarith [le_trans (le_max_right _ _) hr]
    have hγ1 : 1 / 2 < Real.eulerMascheroniConstant := Real.one_half_lt_eulerMascheroniConstant
    have hγ2 : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
    have hlin : |1 + Real.eulerMascheroniConstant - r| ≤ 2 * Real.exp r := by
      have hexp : 1 + r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
      rw [abs_le]; constructor <;> linarith
    have hde := double_exp_le_exp_neg_three hrR
    have hQ_le : thetaQ (t - r) ≤ 2 * Real.exp (-3 * r) := by
      refine le_trans (thetaQ_le_of_nonpos htr) ?_
      refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.mpr ?_) hde) (by norm_num)
      have hpos : 0 ≤ Real.exp (2 * (r - t)) := (Real.exp_pos _).le
      have hpi : 0 < Real.pi := Real.pi_pos
      have heq : -2 * (t - r) = 2 * (r - t) := by ring
      rw [heq]; nlinarith
    have hQd_le : thetaQDeriv (t - r) ≤ 8 * Real.exp (-3 * r) := by
      refine le_trans (thetaQDeriv_le_of_nonpos htr) ?_
      rw [show -2 * (t - r) = 2 * (r - t) by ring]
      exact mul_le_mul_of_nonneg_left hde (by norm_num)
    rw [Real.norm_eq_abs]
    dsimp [H]
    have h1 : |(1 + Real.eulerMascheroniConstant - r) * Real.exp r * (-thetaQDeriv (t - r))| ≤
        16 * Real.exp (-r) := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg,
        abs_of_nonneg (thetaQDeriv_nonneg _)]
      calc
        |1 + Real.eulerMascheroniConstant - r| * Real.exp r * thetaQDeriv (t - r)
            ≤ (2 * Real.exp r) * Real.exp r * (8 * Real.exp (-3 * r)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le) hQd_le
                (thetaQDeriv_nonneg _) (by positivity)
        _ = 16 * (Real.exp r * Real.exp r * Real.exp (-3 * r)) := by ring
        _ = 16 * Real.exp (-r) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    have h2 : |Real.exp r * thetaQ (t - r)| ≤ 2 * Real.exp (-r) := by
      rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (thetaQ_nonneg _))]
      have he : Real.exp (-2 * r) ≤ Real.exp (-r) := Real.exp_le_exp.mpr (by linarith)
      calc
        Real.exp r * thetaQ (t - r) ≤ Real.exp r * (2 * Real.exp (-3 * r)) :=
          mul_le_mul_of_nonneg_left hQ_le (Real.exp_pos _).le
        _ = 2 * Real.exp (-2 * r) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ 2 * Real.exp (-r) := mul_le_mul_of_nonneg_left he (by norm_num)
    calc
      |(1 + Real.eulerMascheroniConstant - r) * Real.exp r * (-thetaQDeriv (t - r)) +
          Real.exp r * thetaQ (t - r)|
          ≤ |(1 + Real.eulerMascheroniConstant - r) * Real.exp r * (-thetaQDeriv (t - r))| +
              |Real.exp r * thetaQ (t - r)| := abs_add_le _ _
      _ ≤ 16 * Real.exp (-r) + 2 * Real.exp (-r) := add_le_add h1 h2
      _ = 18 * Real.exp (-r) := by ring
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [integral_add (integrableOn_thetaK_centering t) (integrableOn_exp_mul_thetaQ t)] at hI
  dsimp [H] at hI
  simp only [sub_zero, Real.exp_zero, mul_one, one_mul] at hI
  linarith

/-! ### Part 4: Divisor Sum & Harmonic Interval Decomposition (`signed convolution (5)`) -/

/-- Summability of `n ↦ log (n + 1) * thetaF t (n + 1)`. -/
private lemma summable_log_mul_thetaF (t : ℝ) :
    Summable (fun n : ℕ => Real.log ((n : ℝ) + 1) * thetaF t ((n : ℝ) + 1)) := by
  have hc : 0 < (Real.pi * Real.exp (-2 * t)) / 2 := by positivity
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) (Real.exp_pos _).le)
    (fun n => ?_) ((summable_exp_neg_mul_sq hc).mul_left (2 / (Real.pi * Real.exp (-2 * t))))
  set c0 : ℝ := Real.pi * Real.exp (-2 * t)
  have hc0 : 0 < c0 := by positivity
  have hlog : Real.log ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by
    have h1 : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)
      linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  set v : ℝ := c0 * ((n : ℝ) + 1) ^ 2
  have hv : 0 ≤ v := by positivity
  have hmv := mul_exp_neg_le (x := v)
  have htf : thetaF t ((n : ℝ) + 1) = Real.exp (-v) := by unfold thetaF; dsimp [v, c0]; congr 1; ring
  rw [htf]
  calc
    Real.log ((n : ℝ) + 1) * Real.exp (-v)
        ≤ ((n : ℝ) + 1) ^ 2 * Real.exp (-v) := mul_le_mul_of_nonneg_right hlog (Real.exp_pos _).le
    _ = (1 / c0) * (v * Real.exp (-v)) := by dsimp [v]; field_simp [hc0.ne']
    _ ≤ (1 / c0) * (2 * Real.exp (-v / 2)) := mul_le_mul_of_nonneg_left hmv (by positivity)
    _ = (2 / c0) * Real.exp (-(c0 / 2) * ((n : ℝ) + 1) ^ 2) := by
          dsimp [v]; rw [show - (c0 * ((n : ℝ) + 1) ^ 2) / 2 = -(c0 / 2) * ((n : ℝ) + 1) ^ 2 by ring]; ring

/-- Divisor identity:
`∑' m : ℕ, (if m = 0 then 0 else Λ m * thetaQ (t - log m)) = ∑' n : ℕ, log (n + 1) * thetaF t (n + 1)`. -/
theorem tsum_vonMangoldt_thetaQ (t : ℝ) :
    (∑' m : ℕ, if m = 0 then 0 else Λ m * thetaQ (t - Real.log (m : ℝ))) =
      ∑' n : ℕ, Real.log ((n : ℝ) + 1) * thetaF t ((n : ℝ) + 1) := by
  have hshift : ∀ m : ℕ, 1 ≤ m →
      thetaQ (t - Real.log (m : ℝ)) = ∑' j : ℕ, thetaF t (((m * (j + 1) : ℕ) : ℝ)) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
    unfold thetaQ thetaF
    refine tsum_congr fun j => ?_
    congr 1
    rw [show -2 * (t - Real.log (m : ℝ)) = 2 * Real.log (m : ℝ) + (-2 * t) by ring,
      Real.exp_add, show 2 * Real.log (m : ℝ) = Real.log (m : ℝ) + Real.log (m : ℝ) by ring,
      Real.exp_add, Real.exp_log hm_pos]
    push_cast
    ring
  -- Work in `ENNReal` via `ENNReal.ofReal` to freely rearrange nonnegative double sums:
  let g : ℕ × ℕ → ENNReal := fun p =>
    ENNReal.ofReal (Λ (p.1 + 1) * thetaF t ((((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ)))
  have hLHS_enn :
      (∑' p : ℕ × ℕ, g p) =
        ∑' m : ℕ, ENNReal.ofReal (if m = 0 then 0 else Λ m * thetaQ (t - Real.log (m : ℝ))) := by
    rw [tsum_prod']
    rw [tsum_eq_zero_add' (f := fun m : ℕ =>
      ENNReal.ofReal (if m = 0 then 0 else Λ m * thetaQ (t - Real.log (m : ℝ))))
      CompleteLattice.summable]
    simp only [↓reduceIte, ENNReal.ofReal_zero, zero_add]
    refine tsum_congr fun m => ?_
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [hshift (m + 1) hm1, ← tsum_mul_left]
    have hsum_j : Summable (fun j : ℕ => Λ (m + 1) * thetaF t ((((m + 1) * (j + 1) : ℕ) : ℝ))) := by
      have h1 := (summable_thetaQ (t - Real.log ((m + 1 : ℕ) : ℝ))).mul_left (Λ (m + 1))
      refine h1.congr fun j => ?_
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      unfold thetaF
      congr 2
      rw [show -2 * (t - Real.log ((m + 1 : ℕ) : ℝ)) =
        2 * Real.log ((m + 1 : ℕ) : ℝ) + (-2 * t) by ring,
        Real.exp_add, show 2 * Real.log ((m + 1 : ℕ) : ℝ) =
        Real.log ((m + 1 : ℕ) : ℝ) + Real.log ((m + 1 : ℕ) : ℝ) by ring,
        Real.exp_add, Real.exp_log hm_pos]
      push_cast; ring
    exact (ENNReal.ofReal_tsum_of_nonneg
      (fun j => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (thetaF_pos _ _).le) hsum_j).symm
  have hRHS_enn :
      (∑' p : ℕ × ℕ, g p) =
        ∑' n : ℕ, ENNReal.ofReal (Real.log ((n : ℝ) + 1) * thetaF t ((n : ℝ) + 1)) := by
    let φ : ℕ × ℕ → ℕ := fun p => (p.1 + 1) * (p.2 + 1) - 1
    rw [← tsum_fiberwise g φ]
    refine tsum_congr fun n => ?_
    have hfib : (∑' p : ↑(φ ⁻¹' {n}), g p) =
        ∑ d ∈ (n + 1).divisors, ENNReal.ofReal (Λ d * thetaF t ((n : ℝ) + 1)) := by
      let e : {d : ℕ // d ∈ (n + 1).divisors} ≃ ↑(φ ⁻¹' {n}) :=
        { toFun := fun d =>
            ⟨(d.1 - 1, (n + 1) / d.1 - 1), by
              rw [Set.mem_preimage, Set.mem_singleton_iff]
              have hd_pos : 0 < d.1 := Nat.pos_of_mem_divisors d.2
              have hd_dvd : d.1 ∣ n + 1 := Nat.dvd_of_mem_divisors d.2
              have hq_pos : 0 < (n + 1) / d.1 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hd_dvd) hd_pos
              dsimp [φ]
              rw [Nat.sub_add_cancel hd_pos, Nat.sub_add_cancel hq_pos, Nat.mul_div_cancel' hd_dvd]
              omega⟩
          invFun := fun p =>
            ⟨p.1.1 + 1, by
              rw [Nat.mem_divisors]
              refine ⟨⟨p.1.2 + 1, ?_⟩, Nat.succ_ne_zero n⟩
              have h : φ p.1 = n := Set.mem_singleton_iff.mp p.2
              dsimp [φ] at h
              have hpos : 0 < (p.1.1 + 1) * (p.1.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
              omega⟩
          left_inv := fun d => by
            ext
            have hd_pos : 0 < d.1 := Nat.pos_of_mem_divisors d.2
            exact Nat.sub_add_cancel hd_pos
          right_inv := fun p => by
            apply Subtype.ext
            ext
            · simp
            · dsimp
              have h : φ p.1 = n := Set.mem_singleton_iff.mp p.2
              dsimp [φ] at h
              have hpos : 0 < (p.1.1 + 1) * (p.1.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
              have hprod : (p.1.1 + 1) * (p.1.2 + 1) = n + 1 := by omega
              rw [← hprod, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
              omega }
      rw [← Equiv.tsum_eq e, tsum_fintype, ← Finset.sum_attach (n + 1).divisors]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hd_pos : 0 < d.1 := Nat.pos_of_mem_divisors d.2
      have hd_dvd : d.1 ∣ n + 1 := Nat.dvd_of_mem_divisors d.2
      have hq_pos : 0 < (n + 1) / d.1 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hd_dvd) hd_pos
      dsimp [g, e]
      rw [Nat.sub_add_cancel hd_pos, Nat.sub_add_cancel hq_pos, Nat.mul_div_cancel' hd_dvd]
      push_cast; rfl
    rw [hfib, ← ENNReal.ofReal_sum_of_nonneg
      (fun d _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (thetaF_pos _ _).le),
      ← Finset.sum_mul, ArithmeticFunction.vonMangoldt_sum]
    push_cast; rfl
  have hEq : (∑' m : ℕ, ENNReal.ofReal (if m = 0 then 0 else Λ m * thetaQ (t - Real.log (m : ℝ)))) =
      ∑' n : ℕ, ENNReal.ofReal (Real.log ((n : ℝ) + 1) * thetaF t ((n : ℝ) + 1)) :=
    hLHS_enn.symm.trans hRHS_enn
  have hRHS_of : ENNReal.ofReal (∑' n : ℕ, Real.log ((n : ℝ) + 1) * thetaF t ((n : ℝ) + 1)) =
      ∑' n : ℕ, ENNReal.ofReal (Real.log ((n : ℝ) + 1) * thetaF t ((n : ℝ) + 1)) :=
    ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) (thetaF_pos _ _).le)
      (summable_log_mul_thetaF t)
  have hRHS_ne_top :
      (∑' n : ℕ, ENNReal.ofReal (Real.log ((n : ℝ) + 1) * thetaF t ((n : ℝ) + 1))) ≠ ⊤ :=
    hRHS_of ▸ ENNReal.ofReal_ne_top
  have hLHS_ne_top :
      (∑' m : ℕ, ENNReal.ofReal (if m = 0 then 0 else Λ m * thetaQ (t - Real.log (m : ℝ)))) ≠ ⊤ := by
    rw [hEq]; exact hRHS_ne_top
  have hLHS_summable : Summable (fun m : ℕ => if m = 0 then 0 else Λ m * thetaQ (t - Real.log (m : ℝ))) := by
    refine (ENNReal.summable_toReal hLHS_ne_top).congr fun m => ?_
    refine ENNReal.toReal_ofReal ?_
    split_ifs
    · exact le_rfl
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (thetaQ_nonneg _)
  have hLHS_of : ENNReal.ofReal (∑' m : ℕ, if m = 0 then 0 else Λ m * thetaQ (t - Real.log (m : ℝ))) =
      ∑' m : ℕ, ENNReal.ofReal (if m = 0 then 0 else Λ m * thetaQ (t - Real.log (m : ℝ))) :=
    ENNReal.ofReal_tsum_of_nonneg (fun m => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (thetaQ_nonneg _)) hLHS_summable
  have h1 := congrArg ENNReal.toReal (hLHS_of.trans (hEq.trans hRHS_of.symm))
  rw [ENNReal.toReal_ofReal (tsum_nonneg fun m => by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (thetaQ_nonneg _)),
      ENNReal.toReal_ofReal (tsum_nonneg fun n =>
        mul_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) (thetaF_pos _ _).le)] at h1
  exact h1

/-- Antitonicity of `v ↦ thetaF t v` on `Ici 0`. -/
lemma thetaF_antitoneOn (t : ℝ) : AntitoneOn (thetaF t) (Ici (0 : ℝ)) := by
  intro a ha b hb hab
  unfold thetaF
  refine Real.exp_le_exp.mpr ?_
  have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith [mem_Ici.mp ha, mem_Ici.mp hb]
  have hc : 0 ≤ Real.pi * Real.exp (-2 * t) := by positivity
  nlinarith

/-- Generic change of variables `v = m * exp r` on `Ioi 0` for any `g : ℝ → ℝ` and `m > 0`. -/
private lemma integral_comp_mul_exp_Ioi {m : ℝ} (hm : 0 < m) (g : ℝ → ℝ) :
    ∫ v in Ioi m, g v = m * ∫ r in Ioi (0 : ℝ), Real.exp r * g (m * Real.exp r) := by
  let φ : ℝ → ℝ := fun r => m * Real.exp r
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioi m := by
    ext v
    simp only [mem_image, mem_Ioi, φ]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have h1 : 1 < Real.exp r := Real.one_lt_exp_iff.mpr hr
      nlinarith
    · intro hv
      refine ⟨Real.log (v / m), Real.log_pos (by rw [one_lt_div hm]; exact hv), ?_⟩
      rw [Real.exp_log (div_pos (lt_trans hm hv) hm), mul_div_cancel₀ _ hm.ne']
  have hφ_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (m * Real.exp r) (Ioi (0 : ℝ)) r :=
    fun r _ => ((Real.hasDerivAt_exp r).const_mul m).hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := fun r₁ _ r₂ _ h =>
    Real.exp_injective (mul_left_cancel₀ hm.ne' h)
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj g
  rw [hφ_img] at hcv
  rw [hcv, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  dsimp only [φ]
  rw [smul_eq_mul, abs_of_pos (mul_pos hm (Real.exp_pos r)), mul_assoc]

/-- Single-term change of variables `v = (j + 1) * exp r` on `Ioi 0`:
`∫ r in Ioi 0, exp r * thetaF (t - r) (j + 1) = (1 / (j + 1)) * ∫ v in Ioi (j + 1), thetaF t v`. -/
private lemma integral_exp_mul_thetaF_term (t : ℝ) (j : ℕ) :
    ∫ r in Ioi (0 : ℝ), Real.exp r * thetaF (t - r) ((j : ℝ) + 1) =
      (1 / ((j : ℝ) + 1)) * ∫ v in Ioi ((j : ℝ) + 1), thetaF t v := by
  set m : ℝ := (j : ℝ) + 1
  have hm : 0 < m := by positivity
  have hcv := integral_comp_mul_exp_Ioi hm (thetaF t)
  have hcongr : EqOn (fun r : ℝ => Real.exp r * thetaF t (m * Real.exp r))
      (fun r : ℝ => Real.exp r * thetaF (t - r) m) (Ioi (0 : ℝ)) := by
    intro r _
    dsimp only
    refine congrArg (fun x : ℝ => Real.exp r * x) ?_
    unfold thetaF
    refine congrArg Real.exp ?_
    rw [show -2 * (t - r) = 2 * r + (-2 * t) by ring, Real.exp_add,
      show 2 * r = r + r by ring, Real.exp_add]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr] at hcv
  rw [hcv]
  field_simp [hm.ne']

/-- Harmonic interval decomposition:
`∫ r in Ioi 0, exp r * thetaQ (t - r) = ∑' n : ℕ, (harmonic (n + 1) : ℝ) * ∫ v in Ioc (n + 1) (n + 2), thetaF t v`. -/
theorem integral_exp_mul_thetaQ (t : ℝ) :
    ∫ r in Ioi (0 : ℝ), Real.exp r * thetaQ (t - r) =
      ∑' n : ℕ, (harmonic (n + 1) : ℝ) *
        ∫ v in Ioc ((n : ℝ) + 1) ((n : ℝ) + 2), thetaF t v := by
  -- Step 1: Interchange `∫` and `∑' j` via nonnegative `ENNReal` Tonelli (`lintegral_tsum`):
  have hF_meas : ∀ j : ℕ, Measurable (fun r : ℝ => Real.exp r * thetaF (t - r) ((j : ℝ) + 1)) := by
    intro j; unfold thetaF; fun_prop
  have hF_nn : ∀ j : ℕ, ∀ r : ℝ, 0 ≤ Real.exp r * thetaF (t - r) ((j : ℝ) + 1) :=
    fun j r => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hstep1 :
      ∫ r in Ioi (0 : ℝ), Real.exp r * thetaQ (t - r) =
        ∑' j : ℕ, (1 / ((j : ℝ) + 1)) * ∫ v in Ioi ((j : ℝ) + 1), thetaF t v := by
    have hpt : ∀ r : ℝ, Real.exp r * thetaQ (t - r) =
        ∑' j : ℕ, Real.exp r * thetaF (t - r) ((j : ℝ) + 1) := fun r => by
      unfold thetaQ; rw [← tsum_mul_left]
    simp_rw [← integral_exp_mul_thetaF_term t]
    have hlin : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp r * thetaQ (t - r)) =
        ∑' j : ℕ, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp r * thetaF (t - r) ((j : ℝ) + 1)) := by
      have h1 : (fun r : ℝ => ENNReal.ofReal (Real.exp r * thetaQ (t - r))) =
          fun r : ℝ => ∑' j : ℕ, ENNReal.ofReal (Real.exp r * thetaF (t - r) ((j : ℝ) + 1)) := by
        ext r
        rw [hpt r, ENNReal.ofReal_tsum_of_nonneg (fun j => hF_nn j r)
          ((summable_thetaQ (t - r)).mul_left _)]
      rw [h1, lintegral_tsum (fun j => ((hF_meas j).ennreal_ofReal).aemeasurable)]
    have hint_Q := integrableOn_exp_mul_thetaQ t
    have hint_j : ∀ j : ℕ, IntegrableOn (fun r : ℝ => Real.exp r * thetaF (t - r) ((j : ℝ) + 1)) (Ioi (0 : ℝ)) := by
      intro j
      refine hint_Q.mono' (hF_meas j).aestronglyMeasurable ?_
      filter_upwards with r
      rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn j r)]
      exact mul_le_mul_of_nonneg_left
        ((summable_thetaQ (t - r)).le_tsum j fun k _ => (Real.exp_pos _).le) (Real.exp_pos _).le
    have hlhs : ∫ r in Ioi (0 : ℝ), Real.exp r * thetaQ (t - r) =
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp r * thetaQ (t - r))).toReal :=
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun r => mul_nonneg (Real.exp_pos _).le (thetaQ_nonneg _))
        hint_Q.aestronglyMeasurable
    have hrhs_term : ∀ j : ℕ,
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp r * thetaF (t - r) ((j : ℝ) + 1)) =
          ENNReal.ofReal (∫ r in Ioi (0 : ℝ), Real.exp r * thetaF (t - r) ((j : ℝ) + 1)) := fun j =>
      (ofReal_integral_eq_lintegral_ofReal (hint_j j) (Eventually.of_forall fun r => hF_nn j r)).symm
    simp_rw [hrhs_term] at hlin
    have hne_top : (∑' j : ℕ, ENNReal.ofReal
        (∫ r in Ioi (0 : ℝ), Real.exp r * thetaF (t - r) ((j : ℝ) + 1))) ≠ ⊤ := by
      rw [← hlin]
      exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun r =>
        mul_nonneg (Real.exp_pos _).le (thetaQ_nonneg _))).mp hint_Q.hasFiniteIntegral |>.ne
    have hsum_j : Summable (fun j : ℕ => ∫ r in Ioi (0 : ℝ), Real.exp r * thetaF (t - r) ((j : ℝ) + 1)) := by
      refine (ENNReal.summable_toReal hne_top).congr fun j => ?_
      exact ENNReal.toReal_ofReal (integral_nonneg fun r => hF_nn j r)
    rw [hlhs, hlin, ← ENNReal.ofReal_tsum_of_nonneg
      (fun j => integral_nonneg fun r => hF_nn j r) hsum_j,
      ENNReal.toReal_ofReal (tsum_nonneg fun j => integral_nonneg fun r => hF_nn j r)]
  -- Step 2: Decompose each `Ioi (j + 1) = ⋃_{k : ℕ} Ioc (j + k + 1) (j + k + 2)` and regroup by `n = j + k`:
  have hsplit : ∀ j : ℕ,
      ∫ v in Ioi ((j : ℝ) + 1), thetaF t v =
        ∑' k : ℕ, ∫ v in Ioc (((j + k : ℕ) : ℝ) + 1) (((j + k : ℕ) : ℝ) + 2), thetaF t v := by
    intro j
    have hset : Ioi ((j : ℝ) + 1) = ⋃ k : ℕ, Ioc (((j + k : ℕ) : ℝ) + 1) (((j + k : ℕ) : ℝ) + 2) := by
      ext v
      simp only [mem_Ioi, mem_iUnion, mem_Ioc]
      constructor
      · intro hv
        set k : ℕ := ⌈v - ((j : ℝ) + 1)⌉₊ - 1
        have hpos : 0 < v - ((j : ℝ) + 1) := by linarith
        have hceil_pos : 1 ≤ ⌈v - ((j : ℝ) + 1)⌉₊ := Nat.ceil_pos.mpr hpos
        refine ⟨k, ?_, ?_⟩
        · have hlt : (k : ℝ) < v - ((j : ℝ) + 1) := by
            have hk : k < ⌈v - ((j : ℝ) + 1)⌉₊ := by omega
            exact Nat.lt_ceil.mp hk
          push_cast; linarith
        · have hle : v - ((j : ℝ) + 1) ≤ (⌈v - ((j : ℝ) + 1)⌉₊ : ℝ) := Nat.le_ceil _
          have hk1 : k + 1 = ⌈v - ((j : ℝ) + 1)⌉₊ := by omega
          have hk1_r : (k : ℝ) + 1 = (⌈v - ((j : ℝ) + 1)⌉₊ : ℝ) := by exact_mod_cast hk1
          push_cast; linarith
      · rintro ⟨k, h1, _⟩
        push_cast at h1; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ =>
        Ioc (((j + k : ℕ) : ℝ) + 1) (((j + k : ℕ) : ℝ) + 2)) := by
      intro a b hab
      refine Set.disjoint_left.mpr fun v hva hvb => ?_
      rcases lt_or_gt_of_ne hab with h | h
      · have : ((a : ℝ) + 1) ≤ (b : ℝ) := by exact_mod_cast h
        push_cast at hva hvb; linarith [hva.2, hvb.1]
      · have : ((b : ℝ) + 1) ≤ (a : ℝ) := by exact_mod_cast h
        push_cast at hva hvb; linarith [hva.1, hvb.2]
    have hint_v : IntegrableOn (thetaF t) (Ioi ((j : ℝ) + 1)) := by
      have hdom : IntegrableOn (fun v : ℝ => Real.exp (-(Real.pi * Real.exp (-2 * t)) * v)) (Ioi ((j : ℝ) + 1)) :=
        integrableOn_exp_mul_Ioi (by positivity |> fun h => neg_lt_zero.mpr h) _
      refine hdom.mono' (by unfold thetaF; fun_prop : Continuous (thetaF t)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      rw [mem_Ioi] at hv
      have hv1 : 1 ≤ v := by linarith [Nat.cast_nonneg (α := ℝ) j]
      rw [Real.norm_eq_abs]
      unfold thetaF
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have hc : 0 ≤ Real.pi * Real.exp (-2 * t) := by positivity
      have hv2 : v ≤ v ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hv2 hc
      linarith
    rw [hset]
    exact integral_iUnion (fun _ => measurableSet_Ioc) hdisj (by rwa [← hset])
  -- Combine via `ENNReal` fiberwise reindexing `(j, k) ↦ j + k`:
  let a : ℕ → ℝ := fun n => ∫ v in Ioc ((n : ℝ) + 1) ((n : ℝ) + 2), thetaF t v
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n => integral_nonneg fun _ => (Real.exp_pos _).le
  have ha_le : ∀ n : ℕ, a n ≤ thetaF t ((n : ℝ) + 1) := by
    intro n
    have h1 : ∫ v in Ioc ((n : ℝ) + 1) ((n : ℝ) + 2), thetaF t v ≤
        ∫ _ in Ioc ((n : ℝ) + 1) ((n : ℝ) + 2), thetaF t ((n : ℝ) + 1) := by
      refine setIntegral_mono_on
        ((by unfold thetaF; fun_prop : Continuous (thetaF t)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun v hv => ?_
      exact thetaF_antitoneOn t (mem_Ici.mpr (by positivity))
        (mem_Ici.mpr (by linarith [hv.1, Nat.cast_nonneg (α := ℝ) n])) hv.1.le
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)] at h1
    linarith
  have hsum_ha : Summable (fun n : ℕ => (harmonic (n + 1) : ℝ) * a n) := by
    have hc : 0 < (Real.pi * Real.exp (-2 * t)) / 2 := by positivity
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (harmonic_nonneg_real _) (ha_nn n))
      (fun n => ?_) ((summable_log_mul_thetaF t).add (summable_thetaQ t))
    have hH : (harmonic (n + 1) : ℝ) ≤ Real.log ((n : ℝ) + 1) + 1 := by
      have h1 : (harmonic (n + 1) : ℝ) - Real.log ((n : ℝ) + 1) ≤ 1 := by
        have hlt := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' (n + 1)
        have hanti := Real.strictAnti_eulerMascheroniSeq'.antitone (Nat.succ_pos n)
        have h1' : Real.eulerMascheroniSeq' (n + 1) ≤ Real.eulerMascheroniSeq' 1 := hanti
        rw [Real.eulerMascheroniSeq'_one] at h1'
        simpa [Real.eulerMascheroniSeq'] using h1'
      linarith
    calc
      (harmonic (n + 1) : ℝ) * a n ≤ (Real.log ((n : ℝ) + 1) + 1) * thetaF t ((n : ℝ) + 1) :=
        mul_le_mul hH (ha_le n) (ha_nn n) (by linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1)])
      _ = Real.log ((n : ℝ) + 1) * thetaF t ((n : ℝ) + 1) + thetaF t ((n : ℝ) + 1) := by ring
  let g : ℕ × ℕ → ENNReal := fun p => ENNReal.ofReal ((1 / ((p.1 : ℝ) + 1)) * a (p.1 + p.2))
  have hE1 : (∑' p : ℕ × ℕ, g p) =
      ∑' j : ℕ, ENNReal.ofReal ((1 / ((j : ℝ) + 1)) * ∫ v in Ioi ((j : ℝ) + 1), thetaF t v) := by
    rw [tsum_prod']
    refine tsum_congr fun j => ?_
    rw [hsplit j, ← tsum_mul_left]
    have hsk : Summable (fun k : ℕ => (1 / ((j : ℝ) + 1)) * a (j + k)) := by
      have h1 := ((summable_thetaQ t).comp_injective (add_right_injective j)).mul_left (1 / ((j : ℝ) + 1))
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (ha_nn _)) (fun k => ?_) h1
      exact mul_le_mul_of_nonneg_left (ha_le (j + k)) (by positivity)
    exact (ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (by positivity) (ha_nn _)) hsk).symm
  have hE2 : (∑' p : ℕ × ℕ, g p) =
      ∑' n : ℕ, ENNReal.ofReal ((harmonic (n + 1) : ℝ) * a n) := by
    rw [← tsum_fiberwise g (fun p : ℕ × ℕ => p.1 + p.2)]
    refine tsum_congr fun n => ?_
    let e : Fin (n + 1) ≃ ↑((fun p : ℕ × ℕ => p.1 + p.2) ⁻¹' {n}) :=
      { toFun := fun j => ⟨(j.1, n - j.1), by rw [Set.mem_preimage, Set.mem_singleton_iff]; dsimp; omega⟩
        invFun := fun p => ⟨p.1.1, by have h : p.1.1 + p.1.2 = n := Set.mem_singleton_iff.mp p.2; omega⟩
        left_inv := fun j => by ext; simp
        right_inv := fun p => by
          apply Subtype.ext
          ext
          · rfl
          · have h : p.1.1 + p.1.2 = n := Set.mem_singleton_iff.mp p.2; dsimp; omega }
    rw [← Equiv.tsum_eq e, tsum_fintype]
    have hsum_fin : (∑ j : Fin (n + 1), g (e j)) =
        ∑ j ∈ Finset.range (n + 1), ENNReal.ofReal ((1 / ((j : ℝ) + 1)) * a n) := by
      have hfun : (fun j : Fin (n + 1) => g (e j)) =
          fun j : Fin (n + 1) => ENNReal.ofReal ((1 / ((j.1 : ℝ) + 1)) * a n) := by
        ext j
        dsimp [g, e]
        have hadd : j.1 + (n - j.1) = n := by omega
        rw [hadd]
      rw [hfun]
      exact Fin.sum_univ_eq_sum_range (fun j : ℕ => ENNReal.ofReal ((1 / ((j : ℝ) + 1)) * a n)) (n + 1)
    rw [hsum_fin, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (by positivity) (ha_nn n)),
      ← Finset.sum_mul]
    congr 2
    have hharm : ∀ m : ℕ, ∑ j ∈ Finset.range m, (1 : ℝ) / ((j : ℝ) + 1) = (harmonic m : ℝ) := by
      intro m
      induction m with
      | zero => simp [harmonic_zero]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, harmonic_succ]
        push_cast; simp [one_div]
    exact hharm (n + 1)
  rw [hstep1]
  have hEq : (∑' j : ℕ, ENNReal.ofReal ((1 / ((j : ℝ) + 1)) * ∫ v in Ioi ((j : ℝ) + 1), thetaF t v)) =
      ∑' n : ℕ, ENNReal.ofReal ((harmonic (n + 1) : ℝ) * a n) := hE1.symm.trans hE2
  have hRHS_of : ENNReal.ofReal (∑' n : ℕ, (harmonic (n + 1) : ℝ) * a n) =
      ∑' n : ℕ, ENNReal.ofReal ((harmonic (n + 1) : ℝ) * a n) :=
    ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (harmonic_nonneg_real _) (ha_nn n)) hsum_ha
  have hne_top : (∑' n : ℕ, ENNReal.ofReal ((harmonic (n + 1) : ℝ) * a n)) ≠ ⊤ :=
    hRHS_of ▸ ENNReal.ofReal_ne_top
  have hsum_j : Summable (fun j : ℕ => (1 / ((j : ℝ) + 1)) * ∫ v in Ioi ((j : ℝ) + 1), thetaF t v) := by
    refine (ENNReal.summable_toReal (hEq.symm ▸ hne_top)).congr fun j => ?_
    exact ENNReal.toReal_ofReal (mul_nonneg (by positivity) (integral_nonneg fun _ => (thetaF_pos _ _).le))
  have hLHS_of : ENNReal.ofReal (∑' j : ℕ, (1 / ((j : ℝ) + 1)) * ∫ v in Ioi ((j : ℝ) + 1), thetaF t v) =
      ∑' j : ℕ, ENNReal.ofReal ((1 / ((j : ℝ) + 1)) * ∫ v in Ioi ((j : ℝ) + 1), thetaF t v) :=
    ENNReal.ofReal_tsum_of_nonneg
      (fun j => mul_nonneg (by positivity) (integral_nonneg fun _ => (thetaF_pos _ _).le)) hsum_j
  have htoR := congrArg ENNReal.toReal (hLHS_of.trans (hEq.trans hRHS_of.symm))
  rw [ENNReal.toReal_ofReal (tsum_nonneg fun j => mul_nonneg (by positivity) (integral_nonneg fun _ => (thetaF_pos _ _).le)),
      ENNReal.toReal_ofReal (tsum_nonneg fun n => mul_nonneg (harmonic_nonneg_real _) (ha_nn n))] at htoR
  exact htoR

/-! ### Part 5: Exact Cancellation, Telescoping, and Final Signed Bounds (`signed convolution (6)–(7)`) -/

/-- The telescoping error sum `L(t) = ∑'_{n ≥ 0} thetaF t (n + 1) / (n + 1)`. -/
noncomputable def thetaL (t : ℝ) : ℝ :=
  ∑' n : ℕ, thetaF t ((n : ℝ) + 1) / ((n : ℝ) + 1)

lemma summable_thetaL (t : ℝ) :
    Summable (fun n : ℕ => thetaF t ((n : ℝ) + 1) / ((n : ℝ) + 1)) := by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg (thetaF_pos _ _).le (by positivity))
    (fun n => ?_) (summable_thetaQ t)
  exact div_le_self (thetaF_pos _ _).le (by linarith [Nat.cast_nonneg (α := ℝ) n])

lemma thetaL_le_thetaQ (t : ℝ) : thetaL t ≤ thetaQ t :=
  (summable_thetaL t).tsum_le_tsum
    (fun n => div_le_self (thetaF_pos _ _).le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    (summable_thetaQ t)

lemma thetaL_nonneg (t : ℝ) : 0 ≤ thetaL t :=
  tsum_nonneg fun _ => div_nonneg (thetaF_pos _ _).le (by positivity)

/-- Elementary Euler–Mascheroni error bound:
`0 ≤ harmonic (n + 1) - log (n + 1) - γ_E ≤ 1 / (n + 1)` for every `n : ℕ`. -/
lemma harmonic_sub_log_sub_gamma_bounds (n : ℕ) :
    0 ≤ (harmonic (n + 1) : ℝ) - Real.log ((n : ℝ) + 1) - Real.eulerMascheroniConstant ∧
      (harmonic (n + 1) : ℝ) - Real.log ((n : ℝ) + 1) - Real.eulerMascheroniConstant ≤
        1 / ((n : ℝ) + 1) := by
  have hlo : Real.eulerMascheroniConstant < (harmonic (n + 1) : ℝ) - Real.log ((n : ℝ) + 1) := by
    simpa [Real.eulerMascheroniSeq'] using Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' (n + 1)
  have hhi : (harmonic (n + 1) : ℝ) - Real.log ((n : ℝ) + 2) < Real.eulerMascheroniConstant := by
    have h1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant (n + 1)
    unfold Real.eulerMascheroniSeq at h1
    have hcast : (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast] at h1
    exact h1
  have hlog_diff : Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have h1 := Real.log_le_sub_one_of_pos
      (div_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2) (by positivity : (0 : ℝ) < (n : ℝ) + 1))
    have h2 : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by field_simp; ring
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Elementary sum bound `∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 ≤ 2` via telescoping. -/
private lemma tsum_inv_sq_le_two :
    ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ 2 := by
  have hsum : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h1 := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
    exact (h1.comp_injective Nat.succ_injective).congr fun n => by simp [one_div]
  refine le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall fun N => ?_)
  induction N with
  | zero => simp
  | succ N ih =>
    -- Prove stronger invariant `∑ k ∈ range (N + 1), 1 / (k + 1)^2 ≤ 2 - 1 / (N + 1)`:
    have hstrong : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((m : ℝ) + 1) := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ihm =>
        rw [Finset.sum_range_succ]
        have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / ((m : ℝ) + 1) - 1 / (((m + 1 : ℕ) : ℝ) + 1) := by
          have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
          push_cast
          rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
          rw [div_sub_div _ _ hm1.ne' hm2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
    have hle := hstrong N
    have hpos : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
    linarith

/-- AM–GM bound for `t ≥ 0`: `exp(-t/2) * L(t) ≤ 5 / 2`. -/
lemma exp_neg_half_mul_thetaL_le {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t / 2) * thetaL t ≤ 5 / 2 := by
  have hsum_inv : Summable (fun n : ℕ => (1 / 2 : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1) ^ 2)) := by
    have h1 := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
    exact ((h1.comp_injective Nat.succ_injective).congr fun n => by simp [one_div]).mul_left _
  have hsum_Q : Summable (fun n : ℕ => (1 / 2 : ℝ) * (Real.exp (-t) * thetaF t ((n : ℝ) + 1))) :=
    ((summable_thetaQ t).mul_left _).mul_left _
  have hterm : ∀ n : ℕ,
      Real.exp (-t / 2) * (thetaF t ((n : ℝ) + 1) / ((n : ℝ) + 1)) ≤
        (1 / 2 : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1) ^ 2) +
          (1 / 2 : ℝ) * (Real.exp (-t) * thetaF t ((n : ℝ) + 1)) := by
    intro n
    set f : ℝ := thetaF t ((n : ℝ) + 1)
    have hf0 : 0 ≤ f := (Real.exp_pos _).le
    have hf1 : f ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * t) := by positivity
      linarith)
    have hsq : f ^ 2 ≤ f := by nlinarith
    have hexp : Real.exp (-t / 2) ^ 2 = Real.exp (-t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hamgm : 0 ≤ (1 / ((n : ℝ) + 1) - Real.exp (-t / 2) * f) ^ 2 := sq_nonneg _
    have hmul : Real.exp (-t / 2) * (f / ((n : ℝ) + 1)) = (1 / ((n : ℝ) + 1)) * (Real.exp (-t / 2) * f) := by ring
    rw [hmul]
    have h1 : (1 / ((n : ℝ) + 1)) * (Real.exp (-t / 2) * f) ≤
        (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) ^ 2 + (1 / 2 : ℝ) * (Real.exp (-t / 2) * f) ^ 2 := by nlinarith
    rw [mul_pow, hexp, one_div_pow] at h1
    have h2 : Real.exp (-t) * f ^ 2 ≤ Real.exp (-t) * f :=
      mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
    linarith
  unfold thetaL
  have hle := ((summable_thetaL t).mul_left (Real.exp (-t / 2))).tsum_le_tsum hterm (hsum_inv.add hsum_Q)
  rw [tsum_mul_left, hsum_inv.tsum_add hsum_Q, tsum_mul_left, tsum_mul_left, tsum_mul_left] at hle
  have hQ := exp_neg_mul_thetaQ_le ht
  have hinv := tsum_inv_sq_le_two
  unfold thetaQ at hQ
  linarith

/-- Raw signed convolution `b(t) = ∫ r in Ioi 0, thetaK (t - r) * primeRampLog r`. -/
noncomputable def signedConvRaw (t : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), thetaK (t - r) * primeRampLog r

/-- Centered signed convolution `w(t) = ∫ r in Ioi 0, thetaKtilde (t - r) * (exp (-r / 2) * primeRampLog r)`. -/
noncomputable def signedConv (t : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), thetaKtilde (t - r) * (Real.exp (-r / 2) * primeRampLog r)

lemma signedConv_eq_exp_mul_raw (t : ℝ) :
    signedConv t = Real.exp (-t / 2) * signedConvRaw t := by
  unfold signedConv signedConvRaw
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [← exp_mul_thetaK_eq_thetaKtilde (t - r)]
  rw [show -(t - r) / 2 = -t / 2 + r / 2 by ring, Real.exp_add]
  have hcancel : Real.exp (r / 2) * Real.exp (-r / 2) = 1 := by
    rw [← Real.exp_add, show r / 2 + -r / 2 = 0 by ring, Real.exp_zero]
  calc
    Real.exp (-t / 2) * Real.exp (r / 2) * thetaK (t - r) * (Real.exp (-r / 2) * primeRampLog r)
        = Real.exp (-t / 2) * (Real.exp (r / 2) * Real.exp (-r / 2)) * (thetaK (t - r) * primeRampLog r) := by ring
    _ = Real.exp (-t / 2) * (thetaK (t - r) * primeRampLog r) := by rw [hcancel, mul_one]

/-- **Exact Signed Identity (`signed convolution (5)`):**
`signedConvRaw t = ∑' n, log (n + 1) * thetaF t (n + 1) - ∑' n, harmonic (n + 1) * ∫_{n+1}^{n+2} thetaF t - thetaQ t + (1 + γ_E) * thetaQDeriv t`. -/
theorem signedConvRaw_eq (t : ℝ) :
    signedConvRaw t =
      (∑' n : ℕ, Real.log ((n : ℝ) + 1) * thetaF t ((n : ℝ) + 1)) -
        (∑' n : ℕ, (harmonic (n + 1) : ℝ) *
          ∫ v in Ioc ((n : ℝ) + 1) ((n : ℝ) + 2), thetaF t v) -
        thetaQ t + (1 + Real.eulerMascheroniConstant) * thetaQDeriv t := by
  -- Step 1: Prime-ramp term via monotone / `ENNReal` Tonelli on `f m r = Λ m * thetaK (t - r) * max(e^r/m - 1, 0)`:
  let f : ℕ → ℝ → ℝ := fun m r =>
    if m = 0 then 0 else Λ m * (thetaK (t - r) * max (Real.exp r / (m : ℝ) - 1) 0)
  have hpt : ∀ r ∈ Ioi (0 : ℝ),
      thetaK (t - r) * primeRampSz (Real.exp r) = ∑' m : ℕ, f m r := by
    intro r hr
    have hr0 : 0 ≤ r := le_of_lt hr
    have hy0 : 0 ≤ Real.exp r := (Real.exp_pos r).le
    rw [tsum_eq_sum (s := Finset.Icc 1 ⌊Real.exp r⌋₊)]
    · unfold primeRampSz
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      have hm0 : m ≠ 0 := by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm.1)
      have hmy : (m : ℝ) ≤ Real.exp r := le_trans (by exact_mod_cast hm.2) (Nat.floor_le hy0)
      have hnn : 0 ≤ Real.exp r / (m : ℝ) - 1 := by
        rw [sub_nonneg, le_div_iff₀ hm_pos, one_mul]; exact hmy
      simp only [f, hm0, ↓reduceIte, max_eq_left hnn]
      ring
    · intro m hm
      by_cases hm0 : m = 0
      · simp [f, hm0]
      · rw [Finset.mem_Icc, not_and_or] at hm
        have hgt : ⌊Real.exp r⌋₊ < m := by omega
        have hym : Real.exp r < (m : ℝ) := (Nat.floor_lt hy0).mp hgt
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hm0)
        have hnp : Real.exp r / (m : ℝ) - 1 ≤ 0 := by
          rw [sub_nonpos, div_le_iff₀ hm_pos, one_mul]; exact hym.le
        simp [f, hm0, max_eq_right hnp]
  have hf_meas : ∀ m : ℕ, Measurable (f m) := by
    intro m
    by_cases hm0 : m = 0
    · simp [f, hm0, measurable_const]
    · simp only [f, hm0, ↓reduceIte]
      exact (continuous_const.mul ((continuous_thetaK.comp (continuous_const.sub continuous_id)).mul
        ((Real.continuous_exp.div_const _).sub continuous_const |>.max continuous_const))).measurable
  have hf_nn : ∀ m : ℕ, ∀ r : ℝ, 0 ≤ f m r := by
    intro m r
    by_cases hm0 : m = 0
    · simp [f, hm0]
    · simp only [f, hm0, ↓reduceIte]
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (mul_nonneg (thetaK_pos _).le (le_max_right _ _))
  have hf_int_val : ∀ m : ℕ,
      ∫ r in Ioi (0 : ℝ), f m r = if m = 0 then 0 else Λ m * thetaQ (t - Real.log (m : ℝ)) := by
    intro m
    by_cases hm0 : m = 0
    · simp [f, hm0]
    · simp only [f, hm0, ↓reduceIte]
      rw [integral_const_mul, integral_thetaK_single_ramp t (Nat.one_le_iff_ne_zero.mpr hm0)]
  have hSz_int : IntegrableOn (fun r : ℝ => thetaK (t - r) * primeRampSz (Real.exp r)) (Ioi (0 : ℝ)) := by
    have hcont : ContinuousOn (fun r : ℝ => thetaK (t - r) * primeRampSz (Real.exp r)) (Ioi (0 : ℝ)) :=
      (continuous_thetaK.comp (continuous_const.sub continuous_id)).continuousOn.mul
        (continuousOn_primeRampSz.comp Real.continuous_exp.continuousOn fun r _ => (Real.exp_pos r).le)
    set R₀ : ℝ := max (max (2 * t) 0 + 2) (t + 1)
    have hR0 : 0 ≤ R₀ := by linarith [le_max_right (2 * t) 0, le_max_left (max (2 * t) 0 + 2) (t + 1)]
    have htail : IntegrableOn (fun r : ℝ => thetaK (t - r) * primeRampSz (Real.exp r)) (Ioi R₀) := by
      have hdom : IntegrableOn (fun r : ℝ => 256 * Real.exp (-r)) (Ioi R₀) :=
        (integrableOn_exp_neg_Ioi R₀).const_mul 256
      refine hdom.mono' (hcont.mono (Ioi_subset_Ioi hR0) |>.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [mem_Ioi] at hr
      have hrR : max (2 * t) 0 + 2 ≤ r := le_trans (le_max_left _ _) hr.le
      have hr2 : 2 ≤ r := by linarith [le_max_right (2 * t) 0]
      have htr : t - r ≤ 0 := by linarith [le_trans (le_max_right _ _) hr.le]
      have hSz_nn : 0 ≤ primeRampSz (Real.exp r) := by
        unfold primeRampSz
        refine Finset.sum_nonneg fun n hn => ?_
        rw [Finset.mem_Icc] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn.1)
        have hny : (n : ℝ) ≤ Real.exp r := le_trans (by exact_mod_cast hn.2) (Nat.floor_le (Real.exp_pos r).le)
        exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (sub_nonneg.mpr ((one_le_div hn_pos).mpr hny))
      have hSz_le : primeRampSz (Real.exp r) ≤ 2 * Real.exp (2 * r) := by
        have h1 := primeRampSz_le (Real.one_le_exp (by linarith : 0 ≤ r))
        rw [Real.log_exp] at h1
        have h2 : r * (1 + r) ≤ 2 * Real.exp r := by
          have hq := Real.sum_le_exp_of_nonneg (show 0 ≤ r by linarith) 3
          simp [Finset.sum_range_succ, Nat.factorial] at hq
          nlinarith
        calc
          primeRampSz (Real.exp r) ≤ Real.exp r * r * (1 + r) := h1
          _ = Real.exp r * (r * (1 + r)) := by ring
          _ ≤ Real.exp r * (2 * Real.exp r) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
          _ = 2 * Real.exp (2 * r) := by rw [← mul_assoc, mul_comm (Real.exp r) 2, mul_assoc, ← Real.exp_add]; congr 2; ring
      have hK := thetaK_le_of_nonpos htr
      rw [show -2 * (t - r) = 2 * (r - t) by ring] at hK
      have hde := double_exp_le_exp_neg_three hrR
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (thetaK_pos _).le hSz_nn)]
      calc
        thetaK (t - r) * primeRampSz (Real.exp r)
            ≤ (128 * Real.exp (-3 * r)) * (2 * Real.exp (2 * r)) :=
              mul_le_mul (le_trans hK (mul_le_mul_of_nonneg_left hde (by norm_num))) hSz_le hSz_nn (by positivity)
        _ = 256 * (Real.exp (-3 * r) * Real.exp (2 * r)) := by ring
        _ = 256 * Real.exp (-r) := by rw [← Real.exp_add]; congr 2; ring
    have hhead : IntegrableOn (fun r : ℝ => thetaK (t - r) * primeRampSz (Real.exp r)) (Ioc 0 R₀) :=
      ((continuous_thetaK.comp (continuous_const.sub continuous_id)).continuousOn.mul
        (continuousOn_primeRampSz.comp Real.continuous_exp.continuousOn fun r _ => (Real.exp_pos r).le)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← Ioc_union_Ioi_eq_Ioi hR0]
    exact hhead.union htail
  have hSz_eq : ∫ r in Ioi (0 : ℝ), thetaK (t - r) * primeRampSz (Real.exp r) =
      ∑' n : ℕ, Real.log ((n : ℝ) + 1) * thetaF t ((n : ℝ) + 1) := by
    rw [← tsum_vonMangoldt_thetaQ t]
    simp_rw [← hf_int_val]
    have hlin : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (thetaK (t - r) * primeRampSz (Real.exp r)) =
        ∑' m : ℕ, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (f m r) := by
      have h1 : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal (thetaK (t - r) * primeRampSz (Real.exp r)) =
          ∑' m : ℕ, ENNReal.ofReal (f m r) := by
        intro r hr
        rw [hpt r hr]
        refine ENNReal.ofReal_tsum_of_nonneg (fun m => hf_nn m r) ?_
        exact summable_of_ne_finset_zero (s := Finset.Icc 1 ⌊Real.exp r⌋₊) fun m hm => by
          by_cases hm0 : m = 0
          · simp [f, hm0]
          · rw [Finset.mem_Icc, not_and_or] at hm
            have hgt : ⌊Real.exp r⌋₊ < m := by omega
            have hym : Real.exp r < (m : ℝ) := (Nat.floor_lt (Real.exp_pos r).le).mp hgt
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hm0)
            have hnp : Real.exp r / (m : ℝ) - 1 ≤ 0 := by
              rw [sub_nonpos, div_le_iff₀ hm_pos, one_mul]; exact hym.le
            simp [f, hm0, max_eq_right hnp]
      rw [setLIntegral_congr_fun measurableSet_Ioi h1,
        lintegral_tsum (fun m => (hf_meas m).ennreal_ofReal.aemeasurable)]
    have hSz_nn_ae : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ thetaK (t - r) * primeRampSz (Real.exp r) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [hpt r hr]; exact tsum_nonneg fun m => hf_nn m r
    have hfm_int : ∀ m : ℕ, IntegrableOn (f m) (Ioi (0 : ℝ)) := by
      intro m
      refine hSz_int.mono' (hf_meas m).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn m r), hpt r hr]
      have hs : Summable (fun k : ℕ => f k r) :=
        summable_of_ne_finset_zero (s := Finset.Icc 1 ⌊Real.exp r⌋₊) fun k hk => by
          by_cases hk0 : k = 0
          · simp [f, hk0]
          · rw [Finset.mem_Icc, not_and_or] at hk
            have hgt : ⌊Real.exp r⌋₊ < k := by omega
            have hyk : Real.exp r < (k : ℝ) := (Nat.floor_lt (Real.exp_pos r).le).mp hgt
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk0)
            have hnp : Real.exp r / (k : ℝ) - 1 ≤ 0 := by
              rw [sub_nonpos, div_le_iff₀ hk_pos, one_mul]; exact hyk.le
            simp [f, hk0, max_eq_right hnp]
      exact hs.le_tsum m fun k _ => hf_nn k r
    have hrhs_m : ∀ m : ℕ, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (f m r) =
        ENNReal.ofReal (∫ r in Ioi (0 : ℝ), f m r) := fun m =>
      (ofReal_integral_eq_lintegral_ofReal (hfm_int m) (Eventually.of_forall fun r => hf_nn m r)).symm
    simp_rw [hrhs_m] at hlin
    have hne_top : (∑' m : ℕ, ENNReal.ofReal (∫ r in Ioi (0 : ℝ), f m r)) ≠ ⊤ := by
      rw [← hlin]
      exact ((hasFiniteIntegral_iff_ofReal hSz_nn_ae).mp hSz_int.hasFiniteIntegral).ne
    have hsum_m : Summable (fun m : ℕ => ∫ r in Ioi (0 : ℝ), f m r) := by
      refine (ENNReal.summable_toReal hne_top).congr fun m => ?_
      exact ENNReal.toReal_ofReal (integral_nonneg fun r => hf_nn m r)
    rw [integral_eq_lintegral_of_nonneg_ae hSz_nn_ae hSz_int.aestronglyMeasurable, hlin,
      ← ENNReal.ofReal_tsum_of_nonneg (fun m => integral_nonneg fun r => hf_nn m r) hsum_m,
      ENNReal.toReal_ofReal (tsum_nonneg fun m => integral_nonneg fun r => hf_nn m r)]
  -- Step 2: Combine `Sz(e^r)` and centering `(1 + γ_E - r) * e^r`:
  have hsplit_fun : EqOn
      (fun r : ℝ => thetaK (t - r) * primeRampLog r)
      (fun r : ℝ =>
        thetaK (t - r) * primeRampSz (Real.exp r) +
          thetaK (t - r) * ((1 + Real.eulerMascheroniConstant - r) * Real.exp r))
      (Ioi (0 : ℝ)) := by
    intro r hr
    dsimp only
    have hr0 : 0 ≤ r := le_of_lt (show (0 : ℝ) < r from hr)
    simp only [primeRampLog, hr0, ↓reduceIte, primeRampG, Real.log_exp]
    ring
  unfold signedConvRaw
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit_fun,
    integral_add hSz_int (integrableOn_thetaK_centering t),
    hSz_eq, integral_thetaK_centering t, integral_exp_mul_thetaQ t]
  ring

/-- **Exact Cancellation & Telescoping Inequality (`signed convolution (6)`):**
`|signedConvRaw t - (1 + γ_E) * (thetaQDeriv t - thetaQ t)| ≤ thetaL t` for every `t : ℝ`. -/
theorem abs_signedConvRaw_sub_le_thetaL (t : ℝ) :
    |signedConvRaw t - (1 + Real.eulerMascheroniConstant) * (thetaQDeriv t - thetaQ t)| ≤
      thetaL t := by
  let f : ℕ → ℝ := fun n => thetaF t ((n : ℝ) + 1)
  let a : ℕ → ℝ := fun n => ∫ v in Ioc ((n : ℝ) + 1) ((n : ℝ) + 2), thetaF t v
  have ha_le : ∀ n : ℕ, a n ≤ f n := by
    intro n
    have h1 : ∫ v in Ioc ((n : ℝ) + 1) ((n : ℝ) + 2), thetaF t v ≤
        ∫ _ in Ioc ((n : ℝ) + 1) ((n : ℝ) + 2), thetaF t ((n : ℝ) + 1) := by
      refine setIntegral_mono_on
        ((by unfold thetaF; fun_prop : Continuous (thetaF t)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun v hv => ?_
      exact thetaF_antitoneOn t (mem_Ici.mpr (by positivity))
        (mem_Ici.mpr (by linarith [hv.1, Nat.cast_nonneg (α := ℝ) n])) hv.1.le
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)] at h1
    linarith
  have ha_ge : ∀ n : ℕ, f (n + 1) ≤ a n := by
    intro n
    have h1 : ∫ _ in Ioc ((n : ℝ) + 1) ((n : ℝ) + 2), thetaF t ((n : ℝ) + 2) ≤
        ∫ v in Ioc ((n : ℝ) + 1) ((n : ℝ) + 2), thetaF t v := by
      refine setIntegral_mono_on
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        ((by unfold thetaF; fun_prop : Continuous (thetaF t)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc fun v hv => ?_
      exact thetaF_antitoneOn t (mem_Ici.mpr (by linarith [hv.1, Nat.cast_nonneg (α := ℝ) n]))
        (mem_Ici.mpr (by positivity)) hv.2
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)] at h1
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    dsimp [f, a]; rw [hcast]; linarith
  let termA : ℕ → ℝ := fun n =>
    (Real.log ((n : ℝ) + 1) + Real.eulerMascheroniConstant - (harmonic (n + 1) : ℝ)) * f n
  let termB : ℕ → ℝ := fun n => (harmonic (n + 1) : ℝ) * (f n - a n)
  have hA_bounds : ∀ n : ℕ, -(f n / ((n : ℝ) + 1)) ≤ termA n ∧ termA n ≤ 0 := by
    intro n
    obtain ⟨hlo, hhi⟩ := harmonic_sub_log_sub_gamma_bounds n
    have hf0 : 0 ≤ f n := (thetaF_pos _ _).le
    constructor
    · dsimp [termA]
      have h1 : -(1 / ((n : ℝ) + 1)) * f n ≤
          (Real.log ((n : ℝ) + 1) + Real.eulerMascheroniConstant - (harmonic (n + 1) : ℝ)) * f n :=
        mul_le_mul_of_nonneg_right (by linarith) hf0
      linarith [show -(1 / ((n : ℝ) + 1)) * f n = -(f n / ((n : ℝ) + 1)) by ring]
    · dsimp [termA]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hf0
  have hsumA : Summable termA := by
    refine Summable.of_norm_bounded (summable_thetaL t) fun n => ?_
    obtain ⟨h1, h2⟩ := hA_bounds n
    rw [Real.norm_eq_abs, abs_of_nonpos h2]
    linarith
  have hsum_Hf : Summable (fun n : ℕ => (harmonic (n + 1) : ℝ) * f n) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (harmonic_nonneg_real _) (thetaF_pos _ _).le)
      (fun n => ?_) ((summable_log_mul_thetaF t).add (summable_thetaQ t))
    have hH : (harmonic (n + 1) : ℝ) ≤ Real.log ((n : ℝ) + 1) + 1 := by
      have h1 := Real.strictAnti_eulerMascheroniSeq'.antitone (Nat.succ_pos n)
      rw [Real.eulerMascheroniSeq'_one] at h1
      have : (harmonic (n + 1) : ℝ) - Real.log ((n : ℝ) + 1) ≤ 1 := by
        simpa [Real.eulerMascheroniSeq'] using h1
      linarith
    have := mul_le_mul_of_nonneg_right hH (thetaF_pos t ((n : ℝ) + 1)).le
    dsimp [f] at *; linarith
  have hsum_Ha : Summable (fun n : ℕ => (harmonic (n + 1) : ℝ) * a n) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (harmonic_nonneg_real _) (integral_nonneg fun _ => (thetaF_pos _ _).le))
      (fun n => mul_le_mul_of_nonneg_left (ha_le n) (harmonic_nonneg_real _)) hsum_Hf
  have hsumB : Summable termB := by
    have h := hsum_Hf.sub hsum_Ha
    exact h.congr fun n => by dsimp [termB]; ring
  -- Exact identity: `signedConvRaw t - (1 + γ_E) * (Q' - Q) = ∑' n, termA n + ∑' n, termB n`:
  have hdiff_eq :
      signedConvRaw t - (1 + Real.eulerMascheroniConstant) * (thetaQDeriv t - thetaQ t) =
        (∑' n : ℕ, termA n) + ∑' n : ℕ, termB n := by
    rw [signedConvRaw_eq t, ← hsumA.tsum_add hsumB]
    have hsum_log := summable_log_mul_thetaF t
    have hsum_γQ := (summable_thetaQ t).mul_left Real.eulerMascheroniConstant
    have hcombine :
        (∑' n : ℕ, Real.log ((n : ℝ) + 1) * f n) - (∑' n : ℕ, (harmonic (n + 1) : ℝ) * a n) +
          Real.eulerMascheroniConstant * thetaQ t =
        ∑' n : ℕ, (termA n + termB n) := by
      unfold thetaQ
      rw [← tsum_mul_left, ← hsum_log.tsum_sub hsum_Ha, ← (hsum_log.sub hsum_Ha).tsum_add hsum_γQ]
      refine tsum_congr fun n => ?_
      dsimp [termA, termB, f, a]; ring
    linarith
  -- Bounds on `∑' n, termA n` and `∑' n, termB n`:
  have hA_le : -(thetaL t) ≤ ∑' n : ℕ, termA n ∧ ∑' n : ℕ, termA n ≤ 0 := by
    constructor
    · unfold thetaL
      rw [← tsum_neg]
      exact (summable_thetaL t).neg.tsum_le_tsum (fun n => (hA_bounds n).1) hsumA
    · exact tsum_nonpos fun n => (hA_bounds n).2
  have hB_le : 0 ≤ ∑' n : ℕ, termB n ∧ ∑' n : ℕ, termB n ≤ thetaL t := by
    constructor
    · exact tsum_nonneg fun n => mul_nonneg (harmonic_nonneg_real _) (sub_nonneg.mpr (ha_le n))
    · refine le_of_tendsto hsumB.hasSum.tendsto_sum_nat (Eventually.of_forall fun N => ?_)
      have htel : ∀ M : ℕ,
          ∑ n ∈ Finset.range M, (harmonic (n + 1) : ℝ) * (f n - f (n + 1)) =
            (∑ n ∈ Finset.range M, f n / ((n : ℝ) + 1)) - (harmonic M : ℝ) * f M := by
        intro M
        induction M with
        | zero => simp [harmonic_zero]
        | succ M ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, harmonic_succ]
          push_cast
          field_simp
          ring
      have hstep : ∑ n ∈ Finset.range N, termB n ≤
          ∑ n ∈ Finset.range N, (harmonic (n + 1) : ℝ) * (f n - f (n + 1)) := by
        refine Finset.sum_le_sum fun n _ => ?_
        dsimp [termB]
        exact mul_le_mul_of_nonneg_left (by linarith [ha_ge n]) (harmonic_nonneg_real _)
      rw [htel N] at hstep
      have hpart : ∑ n ∈ Finset.range N, f n / ((n : ℝ) + 1) ≤ thetaL t :=
        (summable_thetaL t).sum_le_tsum (Finset.range N) fun k _ =>
          div_nonneg (thetaF_pos _ _).le (by positivity)
      have hrem_nn : 0 ≤ (harmonic N : ℝ) * f N :=
        mul_nonneg (harmonic_nonneg_real _) (thetaF_pos _ _).le
      linarith
  rw [hdiff_eq, abs_le]
  constructor <;> linarith

/-- **Main Boundedness Theorem on `t ≥ 0` (`signed convolution (7)`, positive half-line):**
For every `t ≥ 0`, `|signedConv t| ≤ 21`. -/
theorem abs_signedConv_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    |signedConv t| ≤ 21 := by
  rw [signedConv_eq_exp_mul_raw t, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := abs_signedConvRaw_sub_le_thetaL t
  have h2 := abs_thetaQDeriv_sub_thetaQ_le ht
  have h3 := exp_neg_half_mul_thetaL_le ht
  have hγ1 : 1 / 2 < Real.eulerMascheroniConstant := Real.one_half_lt_eulerMascheroniConstant
  have hγ2 : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  have hexp1 : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have htri : |signedConvRaw t| ≤
      |signedConvRaw t - (1 + Real.eulerMascheroniConstant) * (thetaQDeriv t - thetaQ t)| +
        (1 + Real.eulerMascheroniConstant) * |thetaQDeriv t - thetaQ t| := by
    have heq : signedConvRaw t =
        (signedConvRaw t - (1 + Real.eulerMascheroniConstant) * (thetaQDeriv t - thetaQ t)) +
          (1 + Real.eulerMascheroniConstant) * (thetaQDeriv t - thetaQ t) := by ring
    conv_lhs => rw [heq]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + Real.eulerMascheroniConstant)]
  have hraw : Real.exp (-t / 2) * |signedConvRaw t| ≤
      Real.exp (-t / 2) * thetaL t + (1 + Real.eulerMascheroniConstant) * |thetaQDeriv t - thetaQ t| := by
    have ha := mul_le_mul_of_nonneg_left (le_trans htri (add_le_add h1 le_rfl)) (Real.exp_pos (-t / 2)).le
    rw [mul_add] at ha
    have hb : Real.exp (-t / 2) * ((1 + Real.eulerMascheroniConstant) * |thetaQDeriv t - thetaQ t|) ≤
        (1 + Real.eulerMascheroniConstant) * |thetaQDeriv t - thetaQ t| :=
      mul_le_of_le_one_left (mul_nonneg (by linarith) (abs_nonneg _)) hexp1
    linarith
  nlinarith

/-- **Main Double-Exponential Decay Theorem on `t ≤ 0` (`signed convolution (7)`, negative half-line):**
For every `t ≤ 0`, `|signedConv t| ≤ 22 * exp(|t|/2 - (π/2) * exp(2|t|))`. -/
theorem abs_signedConv_le_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    |signedConv t| ≤ 22 * Real.exp (|t| / 2 - (Real.pi / 2) * Real.exp (2 * |t|)) := by
  rw [signedConv_eq_exp_mul_raw t, abs_mul, abs_of_pos (Real.exp_pos _)]
  have habs : |t| = -t := abs_of_nonpos ht
  have h1 := abs_signedConvRaw_sub_le_thetaL t
  have hL : thetaL t ≤ thetaQ t := thetaL_le_thetaQ t
  have hQ := thetaQ_le_of_nonpos ht
  have hQd := thetaQDeriv_le_of_nonpos ht
  have hγ1 : 1 / 2 < Real.eulerMascheroniConstant := Real.one_half_lt_eulerMascheroniConstant
  have hγ2 : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  have hQ_half : thetaQ t ≤ 2 * Real.exp (-(Real.pi / 2) * Real.exp (-2 * t)) := by
    refine le_trans hQ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have : 0 ≤ Real.exp (-2 * t) := (Real.exp_pos _).le
    have : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hdiff : |thetaQDeriv t - thetaQ t| ≤ 10 * Real.exp (-(Real.pi / 2) * Real.exp (-2 * t)) := by
    have := abs_sub (thetaQDeriv t) (thetaQ t)
    rw [abs_of_nonneg (thetaQDeriv_nonneg t), abs_of_nonneg (thetaQ_nonneg t)] at this
    linarith
  have htri : |signedConvRaw t| ≤
      thetaL t + (1 + Real.eulerMascheroniConstant) * |thetaQDeriv t - thetaQ t| := by
    have heq : signedConvRaw t =
        (signedConvRaw t - (1 + Real.eulerMascheroniConstant) * (thetaQDeriv t - thetaQ t)) +
          (1 + Real.eulerMascheroniConstant) * (thetaQDeriv t - thetaQ t) := by ring
    conv_lhs => rw [heq]
    have h0 := abs_add_le
      (signedConvRaw t - (1 + Real.eulerMascheroniConstant) * (thetaQDeriv t - thetaQ t))
      ((1 + Real.eulerMascheroniConstant) * (thetaQDeriv t - thetaQ t))
    rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + Real.eulerMascheroniConstant)] at h0
    linarith
  have hraw : |signedConvRaw t| ≤ 22 * Real.exp (-(Real.pi / 2) * Real.exp (-2 * t)) := by
    nlinarith [Real.exp_pos (-(Real.pi / 2) * Real.exp (-2 * t))]
  calc
    Real.exp (-t / 2) * |signedConvRaw t|
        ≤ Real.exp (-t / 2) * (22 * Real.exp (-(Real.pi / 2) * Real.exp (-2 * t))) :=
          mul_le_mul_of_nonneg_left hraw (Real.exp_pos _).le
    _ = 22 * Real.exp (|t| / 2 - (Real.pi / 2) * Real.exp (2 * |t|)) := by
          rw [habs, mul_left_comm, ← Real.exp_add]
          congr 2; ring

/-- **Direct Drop-In Supply of `exists_theta_uniform`'s `hb` Hypothesis for plain `thetaKtilde`:** -/
theorem eventually_abs_signedConv_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop,
      |∫ r in Ioi (0 : ℝ), thetaKtilde (t - r) * (Real.exp (-r / 2) * primeRampLog r)| ≤ B := by
  refine ⟨21, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact abs_signedConv_le_of_nonneg ht

/-- **Direct Drop-In Supply of the convolution estimate's `hb` Hypothesis for Any Scaled Kernel `c⁻¹ * thetaKtilde` (`c > 0`):** -/
theorem eventually_abs_signedValue_le {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop,
      |∫ r in Ioi (0 : ℝ), (c⁻¹ * thetaKtilde (t - r)) * (Real.exp (-r / 2) * primeRampLog r)| ≤ B := by
  refine ⟨21 / c, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have heq : (∫ r in Ioi (0 : ℝ), (c⁻¹ * thetaKtilde (t - r)) * (Real.exp (-r / 2) * primeRampLog r)) =
      c⁻¹ * signedConv t := by
    unfold signedConv
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring
  rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hc), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (abs_signedConv_le_of_nonneg ht) hc.le

#print axioms abs_signedConv_le_of_nonneg
#print axioms abs_signedConv_le_of_nonpos
#print axioms eventually_abs_signedConv_le

end HilbertPolya.PrimeEstimateSigned
