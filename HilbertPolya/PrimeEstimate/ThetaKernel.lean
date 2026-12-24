import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import HilbertPolya.PrimeJacobi.Naturality

/-!
# `HilbertPolya.PrimeEstimate.ThetaKernel`

Riemann's symmetric positive Gaussian theta kernel and its double-exponential decay bounds.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology
open scoped BigOperators

namespace HilbertPolya

section ThetaKernel

/-- `n`-th term (`n ≥ 0`, index `n + 1`) of the positive theta-derivative series at `|t|`. -/
noncomputable def thetaTerm (t : ℝ) (n : ℕ) : ℝ :=
  let w : ℝ := Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * |t|)
  (4 * w ^ 2 - 6 * w) * Real.exp (-w)

/-- Even strictly positive theta-convolution kernel `k̃(t) = e^{-t/2} (∂_t^2 - ∂_t) Θ(e^{-2t})`
(`PrimeJacobi §3.2` / the convolution estimate). -/
noncomputable def thetaKtilde (t : ℝ) : ℝ :=
  Real.exp (|t| / 2) * ∑' n : ℕ, thetaTerm t n

lemma thetaW_ge_pi (t : ℝ) (n : ℕ) :
    Real.pi ≤ Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * |t|) := by
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith
  have hexp : (1 : ℝ) ≤ Real.exp (2 * |t|) := Real.one_le_exp (by positivity)
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have h2 : Real.pi ≤ Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  exact le_trans h2 (le_mul_of_one_le_right (by positivity) hexp)

lemma thetaTerm_pos (t : ℝ) (n : ℕ) : 0 < thetaTerm t n := by
  unfold thetaTerm
  dsimp only
  set w : ℝ := Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * |t|)
  have hw_gt3 : (3 : ℝ) < w := lt_of_lt_of_le Real.pi_gt_three (thetaW_ge_pi t n)
  have hpoly : 0 < 4 * w ^ 2 - 6 * w := by nlinarith
  exact mul_pos hpoly (Real.exp_pos _)

/-- Elementary bound `x^2 * exp(-x) ≤ 16 * exp(-x/2)` for all `x ≥ 0`. -/
private lemma sq_mul_exp_neg_le {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-x) ≤ 16 * Real.exp (-x / 2) := by
  have h1 : x / 4 ≤ Real.exp (x / 4) := by linarith [Real.add_one_le_exp (x / 4)]
  have hsq : (x / 4) ^ 2 ≤ Real.exp (x / 4) ^ 2 := by nlinarith
  have hexp2 : Real.exp (x / 4) ^ 2 = Real.exp (x / 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp2] at hsq
  have h2 : x ^ 2 ≤ 16 * Real.exp (x / 2) := by linarith
  calc
    x ^ 2 * Real.exp (-x)
        ≤ (16 * Real.exp (x / 2)) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 16 * Real.exp (-x / 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Termwise geometric bound for `thetaTerm t n`:
`thetaTerm t n ≤ 64 * exp(-(π/2) * exp(2|t|)) * (exp(-3/2))^n`. -/
lemma thetaTerm_le_geom (t : ℝ) (n : ℕ) :
    thetaTerm t n ≤
      (64 * Real.exp (-(Real.pi / 2) * Real.exp (2 * |t|))) * (Real.exp (-(3 / 2 : ℝ))) ^ n := by
  unfold thetaTerm
  dsimp only
  set w : ℝ := Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * |t|)
  have hw0 : 0 ≤ w := le_trans Real.pi_pos.le (thetaW_ge_pi t n)
  have h1 : (4 * w ^ 2 - 6 * w) * Real.exp (-w) ≤ 4 * (w ^ 2 * Real.exp (-w)) := by
    have := Real.exp_pos (-w)
    nlinarith
  have h2 : 4 * (w ^ 2 * Real.exp (-w)) ≤ 64 * Real.exp (-w / 2) := by
    linarith [sq_mul_exp_neg_le hw0]
  have hn_sq : (1 : ℝ) + (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (2 * |t|) := Real.one_le_exp (by positivity)
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hw_lb : Real.pi * Real.exp (2 * |t|) + 3 * (n : ℝ) ≤ w := by
    have hmul : Real.pi * (1 + (n : ℝ)) * Real.exp (2 * |t|) ≤ w := by
      dsimp [w]
      have h1' : Real.pi * (1 + (n : ℝ)) ≤ Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hn_sq Real.pi_pos.le
      exact mul_le_mul_of_nonneg_right h1' (Real.exp_pos _).le
    have hlin : 3 * (n : ℝ) ≤ Real.pi * (n : ℝ) * Real.exp (2 * |t|) := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h3 : 3 * (n : ℝ) ≤ Real.pi * (n : ℝ) := by nlinarith
      exact le_trans h3 (le_mul_of_one_le_right (by positivity) hexp_ge1)
    nlinarith
  have hexp_le : Real.exp (-w / 2) ≤
      Real.exp (-(Real.pi / 2) * Real.exp (2 * |t|)) * (Real.exp (-(3 / 2 : ℝ))) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith
  calc
    (4 * w ^ 2 - 6 * w) * Real.exp (-w)
        ≤ 64 * Real.exp (-w / 2) := le_trans h1 h2
    _ ≤ 64 * (Real.exp (-(Real.pi / 2) * Real.exp (2 * |t|)) * (Real.exp (-(3 / 2 : ℝ))) ^ n) :=
          mul_le_mul_of_nonneg_left hexp_le (by norm_num)
    _ = (64 * Real.exp (-(Real.pi / 2) * Real.exp (2 * |t|))) * (Real.exp (-(3 / 2 : ℝ))) ^ n := by
          ring

lemma summable_thetaTerm (t : ℝ) : Summable (thetaTerm t) := by
  have hr_lt : Real.exp (-(3 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hgeom : Summable (fun n : ℕ =>
      (64 * Real.exp (-(Real.pi / 2) * Real.exp (2 * |t|))) * (Real.exp (-(3 / 2 : ℝ))) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left _
  exact Summable.of_nonneg_of_le (fun n => (thetaTerm_pos t n).le) (thetaTerm_le_geom t) hgeom

/-- `k̃` is an even function on `ℝ`. -/
theorem thetaKtilde_even (t : ℝ) : thetaKtilde (-t) = thetaKtilde t := by
  simp [thetaKtilde, thetaTerm, abs_neg]

/-- `k̃(t) > 0` strictly for every `t : ℝ`. -/
theorem thetaKtilde_pos (t : ℝ) : 0 < thetaKtilde t := by
  unfold thetaKtilde
  refine mul_pos (Real.exp_pos _) ?_
  exact lt_of_lt_of_le (thetaTerm_pos t 0)
    ((summable_thetaTerm t).le_tsum 0 fun n _ => (thetaTerm_pos t n).le)

/-- **Shift-Ratio Dominance (the convolution estimate):**
For every `d ≥ 0` and `h ≥ 0`,
`k̃(d + h) ≤ 2 * exp(9h/2 - π(e^{2h} - 1)) * k̃(d)`. -/
theorem thetaKtilde_shift_ratio {d h : ℝ} (hd : 0 ≤ d) (hh : 0 ≤ h) :
    thetaKtilde (d + h) ≤
      2 * Real.exp (9 * h / 2 - Real.pi * (Real.exp (2 * h) - 1)) * thetaKtilde d := by
  unfold thetaKtilde
  have habs_d : |d| = d := abs_of_nonneg hd
  have habs_dh : |d + h| = d + h := abs_of_nonneg (by linarith)
  rw [habs_d, habs_dh]
  have hterm : ∀ n : ℕ, thetaTerm (d + h) n ≤
      (2 * Real.exp (4 * h - Real.pi * (Real.exp (2 * h) - 1))) * thetaTerm d n := by
    intro n
    unfold thetaTerm
    dsimp only
    rw [habs_d, habs_dh]
    set w₀ : ℝ := Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * d)
    set w₁ : ℝ := Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (d + h))
    have hw₁_eq : w₁ = Real.exp (2 * h) * w₀ := by
      dsimp [w₀, w₁]
      rw [show 2 * (d + h) = 2 * d + 2 * h by ring, Real.exp_add]
      ring
    have hw₀_ge_pi : Real.pi ≤ w₀ := by simpa [w₀, habs_d] using thetaW_ge_pi d n
    have hw₀_gt3 : (3 : ℝ) < w₀ := lt_of_lt_of_le Real.pi_gt_three hw₀_ge_pi
    have hpoly_lb : 2 * w₀ ^ 2 ≤ 4 * w₀ ^ 2 - 6 * w₀ := by nlinarith
    have hpoly_ub : 4 * w₁ ^ 2 - 6 * w₁ ≤ 2 * Real.exp (4 * h) * (4 * w₀ ^ 2 - 6 * w₀) := by
      have hw₁_pos : 0 ≤ w₁ := by rw [hw₁_eq]; positivity
      have hexp4 : Real.exp (2 * h) ^ 2 = Real.exp (4 * h) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have h1 : 4 * w₁ ^ 2 - 6 * w₁ ≤ 4 * w₁ ^ 2 := by linarith
      have h2 : 4 * w₁ ^ 2 = 2 * Real.exp (4 * h) * (2 * w₀ ^ 2) := by
        rw [hw₁_eq, mul_pow, hexp4]; ring
      calc
        4 * w₁ ^ 2 - 6 * w₁ ≤ 4 * w₁ ^ 2 := h1
        _ = 2 * Real.exp (4 * h) * (2 * w₀ ^ 2) := h2
        _ ≤ 2 * Real.exp (4 * h) * (4 * w₀ ^ 2 - 6 * w₀) :=
              mul_le_mul_of_nonneg_left hpoly_lb (by positivity)
    have hexp_diff : Real.exp (-w₁) ≤ Real.exp (-Real.pi * (Real.exp (2 * h) - 1)) * Real.exp (-w₀) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have he2h_ge1 : 0 ≤ Real.exp (2 * h) - 1 := by linarith [Real.one_le_exp (by linarith : 0 ≤ 2 * h)]
      have hdiff : w₁ - w₀ = (Real.exp (2 * h) - 1) * w₀ := by rw [hw₁_eq]; ring
      nlinarith
    have hpoly_nonneg : 0 ≤ 4 * w₀ ^ 2 - 6 * w₀ := by nlinarith
    calc
      (4 * w₁ ^ 2 - 6 * w₁) * Real.exp (-w₁)
          ≤ (2 * Real.exp (4 * h) * (4 * w₀ ^ 2 - 6 * w₀)) *
              (Real.exp (-Real.pi * (Real.exp (2 * h) - 1)) * Real.exp (-w₀)) := by
            have h1 : 0 ≤ 4 * w₁ ^ 2 - 6 * w₁ := by
              have hw₁_gt3 : (3 : ℝ) < w₁ := by
                have := Real.one_le_exp (by linarith : 0 ≤ 2 * h)
                rw [hw₁_eq]; nlinarith
              nlinarith
            exact mul_le_mul hpoly_ub hexp_diff (Real.exp_pos _).le (by positivity)
      _ = (2 * Real.exp (4 * h - Real.pi * (Real.exp (2 * h) - 1))) *
            ((4 * w₀ ^ 2 - 6 * w₀) * Real.exp (-w₀)) := by
            rw [show 4 * h - Real.pi * (Real.exp (2 * h) - 1) =
              4 * h + -Real.pi * (Real.exp (2 * h) - 1) by ring, Real.exp_add]
            ring
  have htsum : (∑' n : ℕ, thetaTerm (d + h) n) ≤
      (2 * Real.exp (4 * h - Real.pi * (Real.exp (2 * h) - 1))) * (∑' n : ℕ, thetaTerm d n) := by
    rw [← tsum_mul_left]
    exact (summable_thetaTerm (d + h)).tsum_le_tsum hterm ((summable_thetaTerm d).mul_left _)
  calc
    Real.exp ((d + h) / 2) * ∑' n : ℕ, thetaTerm (d + h) n
        ≤ Real.exp ((d + h) / 2) *
            ((2 * Real.exp (4 * h - Real.pi * (Real.exp (2 * h) - 1))) * ∑' n : ℕ, thetaTerm d n) :=
          mul_le_mul_of_nonneg_left htsum (Real.exp_pos _).le
    _ = 2 * Real.exp (9 * h / 2 - Real.pi * (Real.exp (2 * h) - 1)) *
          (Real.exp (d / 2) * ∑' n : ℕ, thetaTerm d n) := by
          rw [show (d + h) / 2 = d / 2 + h / 2 by ring, Real.exp_add,
            show 9 * h / 2 - Real.pi * (Real.exp (2 * h) - 1) =
              h / 2 + (4 * h - Real.pi * (Real.exp (2 * h) - 1)) by ring, Real.exp_add]
          ring

/-- **Double-Exponential Decay of `k̃(t)` (`PrimeJacobi §3.2`):**
For every `t : ℝ`, `k̃(t) ≤ 128 * exp(|t|/2 - (π/2) * exp(2|t|))`. -/
theorem thetaKtilde_double_exp_decay (t : ℝ) :
    thetaKtilde t ≤ 128 * Real.exp (|t| / 2 - (Real.pi / 2) * Real.exp (2 * |t|)) := by
  unfold thetaKtilde
  set r : ℝ := Real.exp (-(3 / 2 : ℝ))
  have hr_nonneg : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt_half : r < 1 / 2 := by
    have h1 : (2 : ℝ) < Real.exp (3 / 2 : ℝ) := by linarith [Real.add_one_le_exp (3 / 2 : ℝ)]
    have hmul : r * Real.exp (3 / 2 : ℝ) = 1 := by
      dsimp [r]; rw [← Real.exp_add]; norm_num
    have hr_pos : 0 < r := Real.exp_pos _
    nlinarith
  have hr_lt1 : r < 1 := by linarith
  have hgeom_sum : ∑' n : ℕ, r ^ n = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr_nonneg hr_lt1
  have hinv_le2 : (1 - r)⁻¹ ≤ 2 := by
    have hmul : (1 - r) * (1 - r)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    nlinarith
  have htsum : ∑' n : ℕ, thetaTerm t n ≤
      (64 * Real.exp (-(Real.pi / 2) * Real.exp (2 * |t|))) * 2 := by
    have h1 := (summable_thetaTerm t).tsum_le_tsum (thetaTerm_le_geom t)
      ((summable_geometric_of_lt_one hr_nonneg hr_lt1).mul_left _)
    rw [tsum_mul_left, hgeom_sum] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hinv_le2 (by positivity))
  calc
    Real.exp (|t| / 2) * ∑' n : ℕ, thetaTerm t n
        ≤ Real.exp (|t| / 2) * ((64 * Real.exp (-(Real.pi / 2) * Real.exp (2 * |t|))) * 2) :=
          mul_le_mul_of_nonneg_left htsum (Real.exp_pos _).le
    _ = 128 * Real.exp (|t| / 2 - (Real.pi / 2) * Real.exp (2 * |t|)) := by
          rw [show |t| / 2 - (Real.pi / 2) * Real.exp (2 * |t|) =
            |t| / 2 + -(Real.pi / 2) * Real.exp (2 * |t|) by ring, Real.exp_add]
          ring

end ThetaKernel

/-! ### Strict `#hp_natural` Verification -/
#hp_natural thetaTerm
#hp_natural thetaKtilde
#hp_natural thetaKtilde_even
#hp_natural thetaKtilde_pos
#hp_natural thetaKtilde_shift_ratio
#hp_natural thetaKtilde_double_exp_decay

end HilbertPolya
