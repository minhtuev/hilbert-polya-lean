import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Jackson Kernel Moments, Dyadic Cuts & Dual `ℓ¹` Eigenvalue Separation (`PrimeHamiltonian`, Lemma 4.3)

This module formalizes the exact algebraic and analytic engine of Lemma 4.3 in
*A Banded Prime-Form Hilbert–Pólya Operator as a Spectral Corollary of the Riemann Hypothesis*:

1. **Jackson Kernel Normalization & First Cosine Moment (Step 1):**
   For `J ≥ 2`, `A_J = (2 J³ + J) / 3` equals `J² + 2 ∑_{r=1}^{J-1} r²`, giving the exact
   second-moment upper bound `π² J / (2 A_J) ≤ 3 π² / (4 J²)`.
2. **Dyadic Cut Identities & Tail Bound (Step 2):**
   For `y_b(t) = b² t / (1 + (b² - 1) t)` (`t ∈ [0, 1]`, `b ≥ 1`):
   - `0 ≤ y_b(t) ≤ 1`,
   - exact scale-independent difference `y_{2c}(t) - y_c(t) = 3 y_{2c}(t) (1 - y_{2c}(t)) / (4 - 3 y_{2c}(t))`,
   - exact tail bound `t (1 - y_a(t)) ≤ a⁻²`.
3. **Dual `ℓ¹` Eigenvalue Separation (Step 3):**
   For any two finite nonincreasing lists `μ, μ' : Fin N → ℝ` in `[0, 1]`, if every
   `1`-Lipschitz function `f : ℝ → ℝ` with `f 0 = 0` satisfies
   `|∑ i, f (μ i) - ∑ i, f (μ' i)| ≤ U`, then `∑ i, |μ i - μ' i| ≤ U`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace PrimeHamiltonian.JacksonSeparation

section JacksonMoments

/-- Exact Jackson normalization `A_J = (2 J³ + J) / 3`. -/
noncomputable def jacksonNorm (J : ℕ) : ℝ := (2 * (J : ℝ) ^ 3 + (J : ℝ)) / 3

/-- Exact sum of squared triangular Jackson weights `J² + 2 ∑_{r=0}^{J-1} r² = (2 J³ + J) / 3`. -/
theorem jackson_weight_sq_sum (J : ℕ) :
    (J : ℝ) ^ 2 + 2 * ∑ r ∈ Finset.range J, (r : ℝ) ^ 2 = jacksonNorm J := by
  unfold jacksonNorm
  induction J with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linarith

/-- Exact Jackson second-moment bound `π² J / (2 A_J) ≤ 3 π² / (4 J²)` for `J ≥ 1`. -/
theorem jackson_moment_bound {J : ℕ} (hJ : 1 ≤ J) :
    Real.pi ^ 2 * (J : ℝ) / (2 * jacksonNorm J) ≤ 3 * Real.pi ^ 2 / (4 * (J : ℝ) ^ 2) := by
  unfold jacksonNorm
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < 2 * ((2 * (J : ℝ) ^ 3 + (J : ℝ)) / 3) := by positivity
  rw [div_le_div_iff₀ hden_pos (by positivity)]
  have hpi : 0 ≤ Real.pi ^ 2 := sq_nonneg _
  nlinarith

end JacksonMoments

section DyadicCuts

/-- Dyadic rational spectral rescaling `y_b(t) = b² t / (1 + (b² - 1) t)`. -/
noncomputable def dyadicY (b t : ℝ) : ℝ := b ^ 2 * t / (1 + (b ^ 2 - 1) * t)

lemma dyadicY_denom_pos {b t : ℝ} (hb : 1 ≤ b) (ht0 : 0 ≤ t) :
    0 < 1 + (b ^ 2 - 1) * t := by
  have hb2 : 1 ≤ b ^ 2 := by nlinarith
  nlinarith

lemma dyadicY_mem_unit_interval {b t : ℝ} (hb : 1 ≤ b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ dyadicY b t ∧ dyadicY b t ≤ 1 := by
  have hden := dyadicY_denom_pos hb ht0
  unfold dyadicY
  refine ⟨div_nonneg (by positivity) hden.le, (div_le_one hden).mpr ?_⟩
  nlinarith

/--
**Scale-Independent Dyadic Difference Identity (`PrimeHamiltonian`, Lemma 4.3 Step 2):**
For `c ≥ 1` and `t ∈ [0, 1]`, putting `y = y_{2c}(t)`,
`y_{2c}(t) - y_c(t) = 3 y (1 - y) / (4 - 3 y)`.
-/
theorem dyadicY_step_identity {c t : ℝ} (hc : 1 ≤ c) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dyadicY (2 * c) t - dyadicY c t =
      3 * dyadicY (2 * c) t * (1 - dyadicY (2 * c) t) / (4 - 3 * dyadicY (2 * c) t) := by
  have hc2 : 1 ≤ 2 * c := by linarith
  have hd1 : 0 < 1 + (c ^ 2 - 1) * t := dyadicY_denom_pos hc ht0
  have hd2 : 0 < 1 + ((2 * c) ^ 2 - 1) * t := dyadicY_denom_pos hc2 ht0
  have hy := dyadicY_mem_unit_interval hc2 ht0 ht1
  have hd3 : 0 < 4 - 3 * dyadicY (2 * c) t := by linarith [hy.2]
  have h1my : 1 - dyadicY (2 * c) t = (1 - t) / (1 + ((2 * c) ^ 2 - 1) * t) := by
    unfold dyadicY
    rw [eq_div_iff hd2.ne', sub_mul, one_mul, div_mul_cancel₀ _ hd2.ne']
    ring
  have h4m3y : 4 - 3 * dyadicY (2 * c) t = 4 * (1 + (c ^ 2 - 1) * t) / (1 + ((2 * c) ^ 2 - 1) * t) := by
    unfold dyadicY
    rw [eq_div_iff hd2.ne', sub_mul, mul_assoc, div_mul_cancel₀ _ hd2.ne']
    ring
  rw [h1my, h4m3y]
  unfold dyadicY
  have hl : (2 * c) ^ 2 * t / (1 + ((2 * c) ^ 2 - 1) * t) - c ^ 2 * t / (1 + (c ^ 2 - 1) * t) =
      3 * c ^ 2 * t * (1 - t) / ((1 + ((2 * c) ^ 2 - 1) * t) * (1 + (c ^ 2 - 1) * t)) := by
    rw [div_sub_div _ _ hd2.ne' hd1.ne']
    congr 1
    ring
  have hr : 3 * ((2 * c) ^ 2 * t / (1 + ((2 * c) ^ 2 - 1) * t)) *
        ((1 - t) / (1 + ((2 * c) ^ 2 - 1) * t)) /
        (4 * (1 + (c ^ 2 - 1) * t) / (1 + ((2 * c) ^ 2 - 1) * t)) =
      3 * c ^ 2 * t * (1 - t) / ((1 + ((2 * c) ^ 2 - 1) * t) * (1 + (c ^ 2 - 1) * t)) := by
    have hd4 : 4 * (1 + (c ^ 2 - 1) * t) ≠ 0 := by linarith
    rw [← mul_div_assoc, div_div_div_cancel_right₀ hd2.ne']
    rw [div_eq_div_iff hd4 (mul_ne_zero hd2.ne' hd1.ne')]
    have hmul : 3 * ((2 * c) ^ 2 * t / (1 + ((2 * c) ^ 2 - 1) * t)) * (1 - t) *
        ((1 + ((2 * c) ^ 2 - 1) * t) * (1 + (c ^ 2 - 1) * t)) =
        3 * ((2 * c) ^ 2 * t) * (1 - t) * (1 + (c ^ 2 - 1) * t) := by
      have hdiv := div_mul_cancel₀ ((2 * c) ^ 2 * t) hd2.ne'
      calc
        3 * ((2 * c) ^ 2 * t / (1 + ((2 * c) ^ 2 - 1) * t)) * (1 - t) *
            ((1 + ((2 * c) ^ 2 - 1) * t) * (1 + (c ^ 2 - 1) * t))
            = 3 * (((2 * c) ^ 2 * t / (1 + ((2 * c) ^ 2 - 1) * t)) *
                (1 + ((2 * c) ^ 2 - 1) * t)) * (1 - t) * (1 + (c ^ 2 - 1) * t) := by ring
        _ = 3 * ((2 * c) ^ 2 * t) * (1 - t) * (1 + (c ^ 2 - 1) * t) := by rw [hdiv]
    rw [hmul]
    ring
  rw [hl, hr]

/--
**Exact Tail Bound (`PrimeHamiltonian`, Lemma 4.3 Step 2):**
For `a ≥ 1` and `t ∈ [0, 1]`, `t * (1 - y_a(t)) ≤ a⁻²`.
-/
theorem dyadicY_tail_bound {a t : ℝ} (ha : 1 ≤ a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * (1 - dyadicY a t) ≤ (a ^ 2)⁻¹ := by
  have hden := dyadicY_denom_pos ha ht0
  have ha_pos : 0 < a ^ 2 := by positivity
  unfold dyadicY
  have hlhs : t * (1 - a ^ 2 * t / (1 + (a ^ 2 - 1) * t)) =
      t * (1 - t) / (1 + (a ^ 2 - 1) * t) := by
    rw [eq_div_iff hden.ne', mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hden.ne']
    ring
  rw [hlhs, ← one_div, div_le_div_iff₀ hden ha_pos]
  nlinarith [sq_nonneg (a * t)]

end DyadicCuts

section DualL1Separation

/-- Clamped ramp on `[a, b]`: `0` on `(-∞, a]`, linear slope `1` on `[a, b]`, `b - a` on `[b, ∞)`. -/
def clampRamp (a b x : ℝ) : ℝ := max a (min b x) - a

lemma clampRamp_of_le {a b x : ℝ} (hab : a ≤ b) (hx : x ≤ a) : clampRamp a b x = 0 := by
  unfold clampRamp
  have hmin : min b x = x := min_eq_right (hx.trans hab)
  rw [hmin, max_eq_left hx, sub_self]

lemma clampRamp_of_ge {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) : clampRamp a b x = b - a := by
  unfold clampRamp
  have hmin : min b x = b := min_eq_left hx
  rw [hmin, max_eq_right hab]

lemma clampRamp_mono {a b : ℝ} : Monotone (clampRamp a b) := by
  intro x y hxy
  unfold clampRamp
  gcongr

lemma clampRamp_sub_nonneg_le {a b x y : ℝ} (hxy : x ≤ y) :
    0 ≤ clampRamp a b y - clampRamp a b x :=
  sub_nonneg.mpr (clampRamp_mono hxy)

/-- Telescoping sum of clamped ramps over any monotone grid `s : ℕ → ℝ`. -/
lemma sum_clampRamp_eq_sub {M : ℕ} (s : ℕ → ℝ) (hs : Monotone s)
    {x : ℝ} (hx0 : s 0 ≤ x) (hxM : x ≤ s M) :
    ∑ k ∈ Finset.range M, clampRamp (s k) (s (k + 1)) x = x - s 0 := by
  induction M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    linarith
  | succ m ih =>
    rw [Finset.sum_range_succ]
    by_cases hxm : x ≤ s m
    · rw [ih hxm, clampRamp_of_le (hs (Nat.le_succ m)) hxm, add_zero]
    · push Not at hxm
      have hprev : ∑ k ∈ Finset.range m, clampRamp (s k) (s (k + 1)) x = s m - s 0 := by
        have h1 : ∀ k ∈ Finset.range m, clampRamp (s k) (s (k + 1)) x = s (k + 1) - s k := by
          intro k hk
          have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
          exact clampRamp_of_ge (hs (Nat.le_succ k)) ((hs hkm).trans hxm.le)
        rw [Finset.sum_congr rfl h1, Finset.sum_range_sub]
      rw [hprev]
      have hlast : clampRamp (s m) (s (m + 1)) x = x - s m := by
        unfold clampRamp
        rw [min_eq_right hxM, max_eq_right hxm.le]
      rw [hlast]
      ring

/-- Piecewise-linear `1`-Lipschitz test function built from a monotone grid `s` and signs `σ`. -/
def gridTestFun (M : ℕ) (s : ℕ → ℝ) (σ : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range M, σ k * clampRamp (s k) (s (k + 1)) x

lemma gridTestFun_zero {M : ℕ} (s : ℕ → ℝ) (hs : Monotone s) (hs0 : s 0 = 0) (σ : ℕ → ℝ) :
    gridTestFun M s σ 0 = 0 := by
  unfold gridTestFun
  refine Finset.sum_eq_zero fun k _ => ?_
  have h0 : 0 ≤ s k := hs0 ▸ hs (Nat.zero_le k)
  rw [clampRamp_of_le (hs (Nat.le_succ k)) h0, mul_zero]

lemma gridTestFun_lipschitz {M : ℕ} (s : ℕ → ℝ) (hs : Monotone s) (σ : ℕ → ℝ)
    (hσ : ∀ k, |σ k| ≤ 1) (x y : ℝ) :
    |gridTestFun M s σ x - gridTestFun M s σ y| ≤ |x - y| := by
  -- Clamp `x, y` to `[s 0, s M]` without changing `gridTestFun`:
  have hclamp : ∀ z : ℝ, gridTestFun M s σ z =
      gridTestFun M s σ (max (s 0) (min (s M) z)) := by
    intro z
    unfold gridTestFun
    refine Finset.sum_congr rfl fun k hk => ?_
    congr 1
    have hkm : k + 1 ≤ M := Finset.mem_range.mp hk
    have hk0 : s 0 ≤ s k := hs (Nat.zero_le k)
    have hks : s k ≤ s (k + 1) := hs (Nat.le_succ k)
    have hkM : s (k + 1) ≤ s M := hs hkm
    unfold clampRamp
    congr 1
    rcases le_total z (s 0) with hz0 | hz0
    · rw [min_eq_right (hz0.trans (hs (Nat.zero_le M))), max_eq_left hz0,
        min_eq_right (hz0.trans (hk0.trans hks)), max_eq_left (hz0.trans hk0),
        min_eq_right (hk0.trans hks), max_eq_left hk0]
    · rcases le_total (s M) z with hzM | hzM
      · rw [min_eq_left hzM, max_eq_right (hs (Nat.zero_le M)),
          min_eq_left (hkM.trans hzM), min_eq_left hkM]
      · rw [min_eq_right hzM, max_eq_right hz0]
  rw [hclamp x, hclamp y]
  set x' := max (s 0) (min (s M) x)
  set y' := max (s 0) (min (s M) y)
  have hx'0 : s 0 ≤ x' := le_max_left _ _
  have hy'0 : s 0 ≤ y' := le_max_left _ _
  have hx'M : x' ≤ s M := max_le (hs (Nat.zero_le M)) (min_le_left _ _)
  have hy'M : y' ≤ s M := max_le (hs (Nat.zero_le M)) (min_le_left _ _)
  have hxy_le : |x' - y'| ≤ |x - y| := by
    have h1 : ∀ a b c : ℝ, |min c a - min c b| ≤ |a - b| := fun a b c => by
      rw [abs_le]
      have hsub1 : a - b ≤ |a - b| := le_abs_self _
      have hsub2 : -(a - b) ≤ |a - b| := neg_le_abs _
      rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
      · rw [min_eq_left ha, min_eq_left hb]; constructor <;> linarith
      · rw [min_eq_left ha, min_eq_right hb]; constructor <;> linarith
      · rw [min_eq_right ha, min_eq_left hb]; constructor <;> linarith
      · rw [min_eq_right ha, min_eq_right hb]; constructor <;> linarith
    have h2 : ∀ a b c : ℝ, |max c a - max c b| ≤ |a - b| := fun a b c => by
      rw [abs_le]
      have hsub1 : a - b ≤ |a - b| := le_abs_self _
      have hsub2 : -(a - b) ≤ |a - b| := neg_le_abs _
      rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
      · rw [max_eq_right ha, max_eq_right hb]; constructor <;> linarith
      · rw [max_eq_right ha, max_eq_left hb]; constructor <;> linarith
      · rw [max_eq_left ha, max_eq_right hb]; constructor <;> linarith
      · rw [max_eq_left ha, max_eq_left hb]; constructor <;> linarith
    exact (h2 _ _ _).trans (h1 _ _ _)
  have hlip' : |gridTestFun M s σ x' - gridTestFun M s σ y'| ≤ |x' - y'| := by
    unfold gridTestFun
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ k ∈ Finset.range M, (σ k * clampRamp (s k) (s (k + 1)) x' -
            σ k * clampRamp (s k) (s (k + 1)) y')|
          ≤ ∑ k ∈ Finset.range M, |σ k * (clampRamp (s k) (s (k + 1)) x' -
              clampRamp (s k) (s (k + 1)) y')| := by
            simpa only [mul_sub] using Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range M, |clampRamp (s k) (s (k + 1)) x' -
              clampRamp (s k) (s (k + 1)) y'| := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (hσ k)
      _ = |x' - y'| := by
            rcases le_total y' x' with hle | hle
            · have hpos : ∀ k ∈ Finset.range M,
                  |clampRamp (s k) (s (k + 1)) x' - clampRamp (s k) (s (k + 1)) y'| =
                    clampRamp (s k) (s (k + 1)) x' - clampRamp (s k) (s (k + 1)) y' :=
                fun k _ => abs_of_nonneg (clampRamp_sub_nonneg_le hle)
              rw [Finset.sum_congr rfl hpos, Finset.sum_sub_distrib,
                sum_clampRamp_eq_sub s hs hx'0 hx'M, sum_clampRamp_eq_sub s hs hy'0 hy'M,
                abs_of_nonneg (sub_nonneg.mpr hle)]
              ring
            · have hneg : ∀ k ∈ Finset.range M,
                  |clampRamp (s k) (s (k + 1)) x' - clampRamp (s k) (s (k + 1)) y'| =
                    clampRamp (s k) (s (k + 1)) y' - clampRamp (s k) (s (k + 1)) x' :=
                fun k _ => by rw [abs_sub_comm]; exact abs_of_nonneg (clampRamp_sub_nonneg_le hle)
              rw [Finset.sum_congr rfl hneg, Finset.sum_sub_distrib,
                sum_clampRamp_eq_sub s hs hy'0 hy'M, sum_clampRamp_eq_sub s hs hx'0 hx'M,
                abs_of_nonpos (sub_nonpos.mpr hle)]
              ring
  exact hlip'.trans hxy_le

/--
**Dual `ℓ¹` Eigenvalue Separation (`PrimeHamiltonian`, Lemma 4.3 Step 3):**
For any two finite nonincreasing lists `μ, μ' : Fin N → ℝ` in `[0, 1]`, if every
`1`-Lipschitz test function `f : ℝ → ℝ` with `f 0 = 0` obeys
`|∑ i, f (μ i) - ∑ i, f (μ' i)| ≤ U`, then `∑ i, |μ i - μ' i| ≤ U`.
-/
theorem dual_l1_eigenvalue_separation {N : ℕ} (μ μ' : Fin N → ℝ)
    (hμ_anti : Antitone μ) (hμ'_anti : Antitone μ')
    (hμ_mem : ∀ i, 0 ≤ μ i ∧ μ i ≤ 1) (hμ'_mem : ∀ i, 0 ≤ μ' i ∧ μ' i ≤ 1)
    {U : ℝ}
    (htest : ∀ f : ℝ → ℝ, f 0 = 0 → (∀ x y, |f x - f y| ≤ |x - y|) →
      |∑ i : Fin N, f (μ i) - ∑ i : Fin N, f (μ' i)| ≤ U) :
    ∑ i : Fin N, |μ i - μ' i| ≤ U := by
  classical
  -- Build the finite sorted breakpoint set `S` containing `0, 1` and all `μ i, μ' i`:
  let S : Finset ℝ :=
    insert (0 : ℝ) (insert (1 : ℝ) (Finset.univ.image μ ∪ Finset.univ.image μ'))
  let L : List ℝ := S.sort (· ≤ ·)
  have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hL_len_pos : 1 ≤ L.length := by
    have h0 : (0 : ℝ) ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self 0 _)
    exact List.length_pos_of_mem h0
  let M : ℕ := L.length - 1
  let s : ℕ → ℝ := fun k => L.getD (min k M) 1
  have hs_mono : Monotone s := by
    intro a b hab
    have hmin : min a M ≤ min b M := min_le_min_right M hab
    have haM : min a M < L.length := by omega
    have hbM : min b M < L.length := by omega
    simp only [s, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem haM,
      List.getElem?_eq_getElem hbM, Option.getD_some]
    rcases eq_or_lt_of_le hmin with heq | hlt
    · simp [heq]
    · exact List.pairwise_iff_getElem.mp hL_sorted _ _ haM hbM hlt
  have hS_nonneg : ∀ x ∈ S, (0 : ℝ) ≤ x := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hx
    rcases hx with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact le_rfl
    · norm_num
    · exact (hμ_mem i).1
    · exact (hμ'_mem i).1
  have hs0 : s 0 = 0 := by
    have h0lt : 0 < L.length := by omega
    have h0mem : (0 : ℝ) ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self 0 _)
    have hget_mem : L[0]'h0lt ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h0lt)
    have hge : 0 ≤ L[0]'h0lt := hS_nonneg _ hget_mem
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem h0mem
    have hle : L[0]'h0lt ≤ 0 := by
      rcases Nat.eq_zero_or_pos idx with rfl | hpos
      · linarith
      · rw [← hval]
        exact List.pairwise_iff_getElem.mp hL_sorted 0 idx h0lt hidx hpos
    simp only [s, Nat.zero_min, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0lt,
      Option.getD_some]
    linarith
  -- Every `x ∈ S` appears as `s r` for some `r ≤ M`:
  have hmem_grid : ∀ x ∈ S, ∃ r ≤ M, s r = x := by
    intro x hx
    have hxL : x ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hx
    obtain ⟨r, hr, hval⟩ := List.getElem_of_mem hxL
    refine ⟨r, by omega, ?_⟩
    simp only [s, Nat.min_eq_left (by omega : r ≤ M), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hr, Option.getD_some, hval]
  -- For any `x ∈ S` and `k < M`, `clampRamp (s k) (s (k + 1)) x` is either `s (k + 1) - s k` (if `s (k + 1) ≤ x`) or `0` (if `x ≤ s k`):
  have hclamp_grid : ∀ x ∈ S, ∀ k ∈ Finset.range M,
      clampRamp (s k) (s (k + 1)) x = if s (k + 1) ≤ x then s (k + 1) - s k else 0 := by
    intro x hx k hk
    have hkM : k < M := Finset.mem_range.mp hk
    obtain ⟨r, hrM, rfl⟩ := hmem_grid x hx
    by_cases hkr : k + 1 ≤ r
    · have hle : s (k + 1) ≤ s r := hs_mono hkr
      simp only [hle, ite_true]
      exact clampRamp_of_ge (hs_mono (Nat.le_succ k)) hle
    · have hrk : r ≤ k := by omega
      have hle : s r ≤ s k := hs_mono hrk
      by_cases heq : s (k + 1) ≤ s r
      · have hsk : s k = s (k + 1) := le_antisymm (hs_mono (Nat.le_succ k)) (heq.trans hle)
        simp only [heq, ite_true, hsk, sub_self]
        exact clampRamp_of_le le_rfl (by linarith)
      · simp only [heq, ite_false]
        exact clampRamp_of_le (hs_mono (Nat.le_succ k)) hle
  -- Define `Δ k := #{i : s (k + 1) ≤ μ i} - #{i : s (k + 1) ≤ μ' i}` and `σ k := sign (Δ k)`:
  let cA : ℕ → ℕ := fun k => (Finset.univ.filter (fun i : Fin N => s (k + 1) ≤ μ i)).card
  let cB : ℕ → ℕ := fun k => (Finset.univ.filter (fun i : Fin N => s (k + 1) ≤ μ' i)).card
  let Δ : ℕ → ℝ := fun k => (cA k : ℝ) - (cB k : ℝ)
  let σ : ℕ → ℝ := fun k => if 0 ≤ Δ k then 1 else -1
  have hσ_abs : ∀ k, |σ k| ≤ 1 := fun k => by
    unfold σ; split_ifs <;> norm_num
  have hf0 : gridTestFun M s σ 0 = 0 := gridTestFun_zero s hs_mono hs0 σ
  have hflip : ∀ x y, |gridTestFun M s σ x - gridTestFun M s σ y| ≤ |x - y| :=
    gridTestFun_lipschitz s hs_mono σ hσ_abs
  have hU_bound := htest (gridTestFun M s σ) hf0 hflip
  -- Evaluate `∑ i, (f (μ i) - f (μ' i))` by swapping the `i` and `k` sums:
  have heval_sum :
      (∑ i : Fin N, gridTestFun M s σ (μ i)) - (∑ i : Fin N, gridTestFun M s σ (μ' i)) =
        ∑ k ∈ Finset.range M, |Δ k| * (s (k + 1) - s k) := by
    have hμS : ∀ i : Fin N, μ i ∈ S := fun i =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem μ (Finset.mem_univ i))))
    have hμ'S : ∀ i : Fin N, μ' i ∈ S := fun i =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem μ' (Finset.mem_univ i))))
    unfold gridTestFun
    rw [Finset.sum_comm (s := Finset.univ), Finset.sum_comm (s := Finset.univ),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hA : ∑ i : Fin N, σ k * clampRamp (s k) (s (k + 1)) (μ i) =
        σ k * (s (k + 1) - s k) * (cA k : ℝ) := by
      have h1 : ∀ i : Fin N,
          σ k * clampRamp (s k) (s (k + 1)) (μ i) =
            if s (k + 1) ≤ μ i then σ k * (s (k + 1) - s k) else 0 := fun i => by
        rw [hclamp_grid (μ i) (hμS i) k hk]
        split_ifs <;> ring
      simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      ring
    have hB : ∑ i : Fin N, σ k * clampRamp (s k) (s (k + 1)) (μ' i) =
        σ k * (s (k + 1) - s k) * (cB k : ℝ) := by
      have h1 : ∀ i : Fin N,
          σ k * clampRamp (s k) (s (k + 1)) (μ' i) =
            if s (k + 1) ≤ μ' i then σ k * (s (k + 1) - s k) else 0 := fun i => by
        rw [hclamp_grid (μ' i) (hμ'S i) k hk]
        split_ifs <;> ring
      simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hA, hB]
    have hsig : σ k * Δ k = |Δ k| := by
      unfold σ
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · push Not at h; rw [neg_one_mul, abs_of_neg h]
    calc
      σ k * (s (k + 1) - s k) * (cA k : ℝ) - σ k * (s (k + 1) - s k) * (cB k : ℝ)
          = (σ k * Δ k) * (s (k + 1) - s k) := by dsimp [Δ]; ring
      _ = |Δ k| * (s (k + 1) - s k) := by rw [hsig]
  -- Because `μ, μ'` are `Antitone`, for each `k < M` the indicator sets `{i | s(k+1) ≤ μ i}`
  -- and `{i | s(k+1) ≤ μ' i}` are nested initial segments of `Fin N`, so `|Δ k|` equals
  -- `#{i | (s(k+1) ≤ μ i) ≠ (s(k+1) ≤ μ' i)}`, i.e., `∑ i, |1_{s(k+1)≤μ i} - 1_{s(k+1)≤μ' i}|`!
  have hnest : ∀ k ∈ Finset.range M,
      |Δ k| = ∑ i : Fin N, |(if s (k + 1) ≤ μ i then (1 : ℝ) else 0) -
          (if s (k + 1) ≤ μ' i then (1 : ℝ) else 0)| := by
    intro k _
    let A := Finset.univ.filter (fun i : Fin N => s (k + 1) ≤ μ i)
    let B := Finset.univ.filter (fun i : Fin N => s (k + 1) ≤ μ' i)
    -- Every `Antitone` filter `{i | t ≤ f i}` is a downward-closed subset of `Fin N`:
    have hdownA : ∀ {i j : Fin N}, j ≤ i → i ∈ A → j ∈ A := by
      intro i j hji hi
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.trans (hμ_anti hji)
    have hdownB : ∀ {i j : Fin N}, j ≤ i → i ∈ B → j ∈ B := by
      intro i j hji hi
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.trans (hμ'_anti hji)
    -- Two downward-closed subsets of a linear order are nested (`A ⊆ B ∨ B ⊆ A`):
    have hcomp : A ⊆ B ∨ B ⊆ A := by
      by_cases hAB : A ⊆ B
      · exact Or.inl hAB
      · right
        rw [Finset.not_subset] at hAB
        obtain ⟨i₀, hi₀A, hi₀nB⟩ := hAB
        intro j hjB
        have hlt : j ≤ i₀ := by
          by_contra hnot
          have hi₀j : i₀ ≤ j := le_of_not_ge hnot
          exact hi₀nB (hdownB hi₀j hjB)
        exact hdownA hlt hi₀A
    rcases hcomp with hAB | hBA
    · have hle : ∀ i : Fin N,
          (if s (k + 1) ≤ μ i then (1 : ℝ) else 0) ≤
            (if s (k + 1) ≤ μ' i then (1 : ℝ) else 0) := by
        intro i
        by_cases h1 : s (k + 1) ≤ μ i
        · have h2 : s (k + 1) ≤ μ' i := by
            have := hAB (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
            exact (Finset.mem_filter.mp this).2
          simp [h1, h2]
        · split_ifs <;> norm_num
      have hsum_abs :
          ∑ i : Fin N, |(if s (k + 1) ≤ μ i then (1 : ℝ) else 0) -
              (if s (k + 1) ≤ μ' i then (1 : ℝ) else 0)| =
            ∑ i : Fin N, ((if s (k + 1) ≤ μ' i then (1 : ℝ) else 0) -
              (if s (k + 1) ≤ μ i then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hle i))]
      rw [hsum_abs, Finset.sum_sub_distrib]
      have hcardA : (∑ i : Fin N, if s (k + 1) ≤ μ i then (1 : ℝ) else 0) = (cA k : ℝ) := by
        simp [cA]
      have hcardB : (∑ i : Fin N, if s (k + 1) ≤ μ' i then (1 : ℝ) else 0) = (cB k : ℝ) := by
        simp [cB]
      rw [hcardA, hcardB]
      have hcle : (cA k : ℝ) ≤ (cB k : ℝ) := by exact_mod_cast Finset.card_le_card hAB
      dsimp [Δ]
      rw [abs_of_nonpos (by linarith)]
      ring
    · have hge : ∀ i : Fin N,
          (if s (k + 1) ≤ μ' i then (1 : ℝ) else 0) ≤
            (if s (k + 1) ≤ μ i then (1 : ℝ) else 0) := by
        intro i
        by_cases h2 : s (k + 1) ≤ μ' i
        · have h1 : s (k + 1) ≤ μ i := by
            have := hBA (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩)
            exact (Finset.mem_filter.mp this).2
          simp [h1, h2]
        · split_ifs <;> norm_num
      have hsum_abs :
          ∑ i : Fin N, |(if s (k + 1) ≤ μ i then (1 : ℝ) else 0) -
              (if s (k + 1) ≤ μ' i then (1 : ℝ) else 0)| =
            ∑ i : Fin N, ((if s (k + 1) ≤ μ i then (1 : ℝ) else 0) -
              (if s (k + 1) ≤ μ' i then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun i _ => abs_of_nonneg (sub_nonneg.mpr (hge i))
      rw [hsum_abs, Finset.sum_sub_distrib]
      have hcardA : (∑ i : Fin N, if s (k + 1) ≤ μ i then (1 : ℝ) else 0) = (cA k : ℝ) := by
        simp [cA]
      have hcardB : (∑ i : Fin N, if s (k + 1) ≤ μ' i then (1 : ℝ) else 0) = (cB k : ℝ) := by
        simp [cB]
      rw [hcardA, hcardB]
      have hcge : (cB k : ℝ) ≤ (cA k : ℝ) := by exact_mod_cast Finset.card_le_card hBA
      dsimp [Δ]
      rw [abs_of_nonneg (by linarith)]
  -- Finally, sum `|Δ k| * (s (k + 1) - s k)` over `k` and swap sums to recover `∑ i, |μ i - μ' i|`:
  have hl1_eq :
      ∑ k ∈ Finset.range M, |Δ k| * (s (k + 1) - s k) = ∑ i : Fin N, |μ i - μ' i| := by
    have h1 :
        ∑ k ∈ Finset.range M, |Δ k| * (s (k + 1) - s k) =
          ∑ k ∈ Finset.range M, ∑ i : Fin N,
            |(if s (k + 1) ≤ μ i then (1 : ℝ) else 0) -
              (if s (k + 1) ≤ μ' i then (1 : ℝ) else 0)| * (s (k + 1) - s k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hnest k hk, Finset.sum_mul]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hμS : μ i ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem μ (Finset.mem_univ i))))
    have hμ'S : μ' i ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem μ' (Finset.mem_univ i))))
    have hS_le_1 : ∀ x ∈ S, x ≤ (1 : ℝ) := by
      intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and] at hx
      rcases hx with rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · norm_num
      · exact le_rfl
      · exact (hμ_mem j).2
      · exact (hμ'_mem j).2
    have hsM : s M = 1 := by
      have hMlt : M < L.length := by omega
      have h1mem : (1 : ℝ) ∈ L :=
        (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _))
      have hget_mem : L[M]'hMlt ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hMlt)
      have hle : L[M]'hMlt ≤ 1 := hS_le_1 _ hget_mem
      obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem h1mem
      have hge : 1 ≤ L[M]'hMlt := by
        rcases eq_or_lt_of_le (show idx ≤ M by omega) with rfl | hlt
        · linarith
        · rw [← hval]
          exact List.pairwise_iff_getElem.mp hL_sorted idx M hidx hMlt hlt
      simp only [s, Nat.min_self, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hMlt,
        Option.getD_some]
      linarith
    rcases le_total (μ' i) (μ i) with hle | hle
    · have hterm : ∀ k ∈ Finset.range M,
          |(if s (k + 1) ≤ μ i then (1 : ℝ) else 0) -
            (if s (k + 1) ≤ μ' i then (1 : ℝ) else 0)| * (s (k + 1) - s k) =
            clampRamp (s k) (s (k + 1)) (μ i) - clampRamp (s k) (s (k + 1)) (μ' i) := by
        intro k hk
        rw [hclamp_grid (μ i) hμS k hk, hclamp_grid (μ' i) hμ'S k hk]
        by_cases h1 : s (k + 1) ≤ μ' i
        · have h2 : s (k + 1) ≤ μ i := h1.trans hle
          simp [h1, h2]
        · by_cases h2 : s (k + 1) ≤ μ i
          · simp [h1, h2]
          · simp [h1, h2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
        sum_clampRamp_eq_sub s hs_mono (hs0 ▸ (hμ_mem i).1) (hsM ▸ (hμ_mem i).2),
        sum_clampRamp_eq_sub s hs_mono (hs0 ▸ (hμ'_mem i).1) (hsM ▸ (hμ'_mem i).2),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      ring
    · have hterm : ∀ k ∈ Finset.range M,
          |(if s (k + 1) ≤ μ i then (1 : ℝ) else 0) -
            (if s (k + 1) ≤ μ' i then (1 : ℝ) else 0)| * (s (k + 1) - s k) =
            clampRamp (s k) (s (k + 1)) (μ' i) - clampRamp (s k) (s (k + 1)) (μ i) := by
        intro k hk
        rw [hclamp_grid (μ i) hμS k hk, hclamp_grid (μ' i) hμ'S k hk]
        by_cases h1 : s (k + 1) ≤ μ i
        · have h2 : s (k + 1) ≤ μ' i := h1.trans hle
          simp [h1, h2]
        · by_cases h2 : s (k + 1) ≤ μ' i
          · simp [h1, h2]
          · simp [h1, h2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
        sum_clampRamp_eq_sub s hs_mono (hs0 ▸ (hμ'_mem i).1) (hsM ▸ (hμ'_mem i).2),
        sum_clampRamp_eq_sub s hs_mono (hs0 ▸ (hμ_mem i).1) (hsM ▸ (hμ_mem i).2),
        abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
  have hnonneg : 0 ≤ ∑ i : Fin N, |μ i - μ' i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [heval_sum, hl1_eq, abs_of_nonneg hnonneg] at hU_bound
  exact hU_bound

end DualL1Separation

#print axioms jackson_weight_sq_sum
#print axioms jackson_moment_bound
#print axioms dyadicY_step_identity
#print axioms dyadicY_tail_bound
#print axioms dual_l1_eigenvalue_separation

end PrimeHamiltonian.JacksonSeparation
