import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import HilbertPolya.PrimeJacobi.Naturality

/-!
# `HilbertPolya.PrimeEstimate.PrimeRamp`

Centered von Mangoldt prime-ramp function `primeRampG`, window predicate `PrimeRampWindow`, and Gaussian-smoothed reduction `GaussianPosRampZero` (see `Assembly.lean` for `PrimeSumEstimate`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace HilbertPolya

section PrimeRampDefinitions

/-- Integrated von Mangoldt prime ramp `Sz(y) = ∑_{1 ≤ n ≤ ⌊y⌋} Λ(n) (y/n - 1)`,
matching `c592e91e`'s `Formalism.Sz` verbatim. -/
noncomputable def primeRampSz (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, Λ n * (y / (n : ℝ) - 1)

/-- Centered prime ramp `G(y) = Sz(y) - y log y + (1 + γ_E) y`,
matching `c592e91e`'s `Formalism.Gz` and `PrimeJacobi §3.1` verbatim. -/
noncomputable def primeRampG (y : ℝ) : ℝ :=
  primeRampSz y - y * Real.log y + (1 + Real.eulerMascheroniConstant) * y

/-- Logarithmic-coordinate ramp `g(t) = G(e^t)` for `t ≥ 0` and `0` for `t < 0`
(step of the Lean holomorphic-approximant proof of `(P) ⇒ RH`). -/
noncomputable def primeRampLog (t : ℝ) : ℝ :=
  if 0 ≤ t then primeRampG (Real.exp t) else 0

/-- Gaussian window weight `w_u(t) = exp(-16 (t - u)^2 / u)`
(Lean holomorphic-approximant proof of `(P) ⇒ RH`). -/
noncomputable def gaussianWeight (u t : ℝ) : ℝ :=
  Real.exp (-(16 : ℝ) * (t - u) ^ 2 / u)

/-- Positive-part Gaussian average `D(u) = ∫_{4u/5}^{6u/5} w_u(t) e^{-t/2} max(g(t), 0) dt`
(Lean holomorphic-approximant proof of `(P) ⇒ RH`). -/
noncomputable def gaussianPosRamp (u : ℝ) : ℝ :=
  ∫ t in (4 * u / 5)..(6 * u / 5),
    gaussianWeight u t * Real.exp (-t / 2) * max (primeRampLog t) 0

/-- One-sided prime-ramp window inequality (the one-sided prime-sum window inequality interface):
`∃ ε_* > 0, ∀ 0 < ε < ε_*, ∀ Y₀ ≥ 1, ∃ Y ≥ Y₀, ∀ y ∈ [Y, Y^{3/2}], G(y) ≤ y^{1/2 + 9ε}`. -/
def PrimeRampWindow : Prop :=
  ∃ εstar : ℝ, 0 < εstar ∧
    ∀ ε : ℝ, 0 < ε → ε < εstar →
      ∀ Y₀ : ℝ, 1 ≤ Y₀ →
        ∃ Y : ℝ, Y₀ ≤ Y ∧
          ∀ y : ℝ, Y ≤ y → y ≤ Y ^ (3 / 2 : ℝ) →
            primeRampG y ≤ y ^ ((1 / 2 : ℝ) + 9 * ε)

/-- Positive-part Gaussian liminf-zero condition (`PrimeEstimate (3)`):
for every `δ > 0` and `U₀`, there exists `u ≥ U₀` with `u > 0` and `log(1 + D(u)) / u < δ`. -/
def GaussianPosRampZero : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ U₀ : ℝ, ∃ u : ℝ, U₀ ≤ u ∧ 0 < u ∧
    Real.log (1 + gaussianPosRamp u) / u < δ

end PrimeRampDefinitions

section ContinuityAndBounds

/-- On `[0, M]`, `primeRampSz y` agrees with the fixed finite sum of continuous ramps
`∑_{n=1}^M Λ(n) max(y/n - 1, 0)`. -/
theorem primeRampSz_eq_sum_max_of_le {y : ℝ} {M : ℕ} (hy : 0 ≤ y) (hM : y ≤ (M : ℝ)) :
    primeRampSz y = ∑ n ∈ Finset.Icc 1 M, Λ n * max (y / (n : ℝ) - 1) 0 := by
  have hsub : Finset.Icc 1 ⌊y⌋₊ ⊆ Finset.Icc 1 M := by
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, le_trans hn.2 (Nat.floor_le_of_le hM)⟩
  unfold primeRampSz
  have h1 : (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, Λ n * (y / (n : ℝ) - 1)) =
      ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, Λ n * max (y / (n : ℝ) - 1) 0 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn.1)
    have hny : (n : ℝ) ≤ y := le_trans (by exact_mod_cast hn.2) (Nat.floor_le hy)
    have hnonneg : 0 ≤ y / (n : ℝ) - 1 := by
      rw [sub_nonneg, le_div_iff₀ hn_pos, one_mul]
      exact hny
    rw [max_eq_left hnonneg]
  rw [h1]
  refine Finset.sum_subset hsub fun n hn hn' => ?_
  rw [Finset.mem_Icc] at hn hn'
  have hgt : ⌊y⌋₊ < n := by omega
  have hyn : y < (n : ℝ) := (Nat.floor_lt hy).mp hgt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn.1)
  have hnonpos : y / (n : ℝ) - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_iff₀ hn_pos, one_mul]
    exact le_of_lt hyn
  rw [max_eq_right hnonpos, mul_zero]

/-- `primeRampSz` is continuous on `[0, ∞)`. -/
theorem continuousOn_primeRampSz : ContinuousOn primeRampSz (Ici (0 : ℝ)) := by
  intro y hy
  obtain ⟨M, hM⟩ := exists_nat_gt y
  have hcont_sum : Continuous (fun x : ℝ => ∑ n ∈ Finset.Icc 1 M, Λ n * max (x / (n : ℝ) - 1) 0) := by
    fun_prop
  have hnhds : Iio (M : ℝ) ∈ 𝓝[Ici (0 : ℝ)] y :=
    nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hM)
  have heq : primeRampSz =ᶠ[𝓝[Ici (0 : ℝ)] y]
      fun x : ℝ => ∑ n ∈ Finset.Icc 1 M, Λ n * max (x / (n : ℝ) - 1) 0 := by
    filter_upwards [self_mem_nhdsWithin, hnhds] with x hx0 hxM
    exact primeRampSz_eq_sum_max_of_le hx0 (le_of_lt hxM)
  exact hcont_sum.continuousWithinAt.congr_of_eventuallyEq heq
    (primeRampSz_eq_sum_max_of_le hy (le_of_lt hM))

/-- `primeRampG` is continuous on `(0, ∞)`. -/
theorem continuousOn_primeRampG : ContinuousOn primeRampG (Ioi (0 : ℝ)) := by
  unfold primeRampG
  have hSz : ContinuousOn primeRampSz (Ioi (0 : ℝ)) :=
    continuousOn_primeRampSz.mono Ioi_subset_Ici_self
  have hlog : ContinuousOn (fun y : ℝ => y * Real.log y) (Ioi (0 : ℝ)) :=
    continuousOn_id.mul (Real.continuousOn_log.mono fun _ hx => ne_of_gt hx)
  have hlin : ContinuousOn (fun y : ℝ => (1 + Real.eulerMascheroniConstant) * y) (Ioi (0 : ℝ)) :=
    continuousOn_const.mul continuousOn_id
  exact (hSz.sub hlog).add hlin

/-- `primeRampLog` is continuous on `[0, ∞)`. -/
theorem continuousOn_primeRampLog : ContinuousOn primeRampLog (Ici (0 : ℝ)) := by
  have hcomp : ContinuousOn (fun t : ℝ => primeRampG (Real.exp t)) (Ici (0 : ℝ)) :=
    continuousOn_primeRampG.comp Real.continuous_exp.continuousOn fun t _ => Real.exp_pos t
  refine hcomp.congr fun t ht => ?_
  simp [primeRampLog, mem_Ici.mp ht]

/-- `primeRampSz y` is always nonnegative. -/
theorem primeRampSz_nonneg (y : ℝ) : 0 ≤ primeRampSz y := by
  unfold primeRampSz
  refine Finset.sum_nonneg fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  have hfloor : 0 < ⌊y⌋₊ := lt_of_lt_of_le Nat.zero_lt_one (le_trans hn.1 hn.2)
  have hy0 : 0 ≤ y := by
    by_contra hneg
    push Not at hneg
    rw [Nat.floor_eq_zero.mpr (lt_trans hneg zero_lt_one)] at hfloor
    exact lt_irrefl 0 hfloor
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn.1)
  have hny : (n : ℝ) ≤ y := le_trans (by exact_mod_cast hn.2) (Nat.floor_le hy0)
  have hsub : 0 ≤ y / (n : ℝ) - 1 := by
    rw [sub_nonneg, le_div_iff₀ hn_pos, one_mul]
    exact hny
  exact mul_nonneg hΛ hsub

/-- Elementary harmonic-sum bound `∑_{n=1}^N 1/n ≤ 1 + log N` for `N ≥ 1`. -/
private lemma harmonic_Icc_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc, not_and, not_le]
      intro _; omega
    rw [hsplit, Finset.sum_insert hnotmem]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hdiv_pos : (0 : ℝ) < ((k : ℝ) + 1) / (k : ℝ) := div_pos hk1_pos hk_pos
      have hlog := Real.one_sub_inv_le_log_of_pos hdiv_pos
      have hsub_eq : 1 - (((k : ℝ) + 1) / (k : ℝ))⁻¹ = (1 : ℝ) / ((k : ℝ) + 1) := by
        field_simp [hk_pos.ne', hk1_pos.ne']
        ring
      have hlog_eq : Real.log (((k : ℝ) + 1) / (k : ℝ)) = Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) :=
        Real.log_div hk1_pos.ne' hk_pos.ne'
      push_cast
      linarith
    linarith

/-- Elementary upper bound `primeRampSz y ≤ y * (Real.log y + (Real.log y)^2)` for `y ≥ 1`. -/
theorem primeRampSz_le {y : ℝ} (hy : 1 ≤ y) :
    primeRampSz y ≤ y * Real.log y * (1 + Real.log y) := by
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hlog_nonneg : 0 ≤ Real.log y := Real.log_nonneg hy
  have hfl_ge1 : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy : ((1 : ℕ) : ℝ) ≤ y)
  have hfl_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy_pos.le
  have hfl_pos : (0 : ℝ) < (⌊y⌋₊ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hfl_ge1)
  calc
    primeRampSz y
        = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, Λ n * (y / (n : ℝ) - 1) := rfl
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (y * Real.log y) * ((1 : ℝ) / (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Finset.mem_Icc] at hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn.1)
          have hny : (n : ℝ) ≤ y := le_trans (by exact_mod_cast hn.2) hfl_le
          have hΛ_le : Λ n ≤ Real.log y :=
            le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_log hn_pos hny)
          have hramp_nonneg : 0 ≤ y / (n : ℝ) - 1 := by
            rw [sub_nonneg, le_div_iff₀ hn_pos, one_mul]; exact hny
          have hramp_le : y / (n : ℝ) - 1 ≤ y / (n : ℝ) := by linarith
          calc
            Λ n * (y / (n : ℝ) - 1)
                ≤ Real.log y * (y / (n : ℝ)) :=
                  mul_le_mul hΛ_le hramp_le hramp_nonneg hlog_nonneg
            _ = (y * Real.log y) * ((1 : ℝ) / (n : ℝ)) := by ring
    _ = (y * Real.log y) * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (1 : ℝ) / (n : ℝ) := by
          rw [Finset.mul_sum]
    _ ≤ (y * Real.log y) * (1 + Real.log (⌊y⌋₊ : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (harmonic_Icc_le_one_add_log hfl_ge1)
            (mul_nonneg hy_pos.le hlog_nonneg)
    _ ≤ (y * Real.log y) * (1 + Real.log y) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hy_pos.le hlog_nonneg)
          linarith [Real.log_le_log hfl_pos hfl_le]

/-- Elementary growth bound `|primeRampG y| ≤ (2 + |γ_E|) * (1 + (log y)^2) * y` for `y ≥ 1`. -/
theorem abs_primeRampG_le {y : ℝ} (hy : 1 ≤ y) :
    |primeRampG y| ≤ (2 + |Real.eulerMascheroniConstant|) * (1 + (Real.log y) ^ 2) * y := by
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hlog : 0 ≤ Real.log y := Real.log_nonneg hy
  have hSz0 : 0 ≤ primeRampSz y := primeRampSz_nonneg y
  have hSz1 : primeRampSz y ≤ y * Real.log y * (1 + Real.log y) := primeRampSz_le hy
  have hlog_le : Real.log y ≤ 1 + (Real.log y) ^ 2 := by nlinarith [sq_nonneg (Real.log y - 1)]
  have h1 : |primeRampG y| ≤ (primeRampSz y - y * Real.log y |> abs) + |(1 + Real.eulerMascheroniConstant) * y| := by
    unfold primeRampG
    exact abs_add_le _ _
  have h2 : |primeRampSz y - y * Real.log y| ≤ (1 + (Real.log y) ^ 2) * y := by
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  have h3 : |(1 + Real.eulerMascheroniConstant) * y| ≤ (1 + |Real.eulerMascheroniConstant|) * y := by
    rw [abs_mul, abs_of_pos hy_pos]
    have hab : |1 + Real.eulerMascheroniConstant| ≤ 1 + |Real.eulerMascheroniConstant| := by
      simpa using abs_add_le (1 : ℝ) Real.eulerMascheroniConstant
    exact mul_le_mul_of_nonneg_right hab hy_pos.le
  have h3' : (1 + |Real.eulerMascheroniConstant|) * y ≤
      (1 + |Real.eulerMascheroniConstant|) * (1 + (Real.log y) ^ 2) * y := by
    have h1log : 1 ≤ 1 + (Real.log y) ^ 2 := by nlinarith [sq_nonneg (Real.log y)]
    have hcoeff : 0 ≤ (1 + |Real.eulerMascheroniConstant|) * y := by
      nlinarith [abs_nonneg Real.eulerMascheroniConstant]
    calc
      (1 + |Real.eulerMascheroniConstant|) * y
          = (1 + |Real.eulerMascheroniConstant|) * y * 1 := by ring
      _ ≤ (1 + |Real.eulerMascheroniConstant|) * y * (1 + (Real.log y) ^ 2) :=
            mul_le_mul_of_nonneg_left h1log hcoeff
      _ = (1 + |Real.eulerMascheroniConstant|) * (1 + (Real.log y) ^ 2) * y := by ring
  linarith

/-- Elementary logarithmic-coordinate growth bound `|g(t)| ≤ (2 + |γ_E|) * (1 + t^2) * exp t`
(`PrimeJacobi §3.1`). -/
theorem abs_primeRampLog_le {t : ℝ} (ht : 0 ≤ t) :
    |primeRampLog t| ≤ (2 + |Real.eulerMascheroniConstant|) * (1 + t ^ 2) * Real.exp t := by
  have hexp : 1 ≤ Real.exp t := Real.one_le_exp ht
  have h := abs_primeRampG_le hexp
  simpa [primeRampLog, ht, Real.log_exp] using h

end ContinuityAndBounds

section GaussianReduction

/-- `gaussianPosRamp u` is nonnegative for `u ≥ 0`. -/
theorem gaussianPosRamp_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ gaussianPosRamp u := by
  unfold gaussianPosRamp
  refine intervalIntegral.integral_nonneg (by linarith) fun t _ => ?_
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (le_max_right _ _)

/-- Window-to-Gaussian positive-part bound (Lean holomorphic-approximant proof of `(P) ⇒ RH`):
if `Y ≥ 1`, `ε ≥ 0`, and `G(y) ≤ y^{1/2 + 9ε}` on `[Y, Y^{3/2}]`, then at `u = 5 log Y / 4`
we have `D(u) ≤ (2u / 5) * exp(54 ε u / 5)`. -/
theorem gaussianPosRamp_le_of_window {Y ε : ℝ} (hY : 1 ≤ Y) (hε : 0 ≤ ε)
    (hwin : ∀ y : ℝ, Y ≤ y → y ≤ Y ^ (3 / 2 : ℝ) → primeRampG y ≤ y ^ ((1 / 2 : ℝ) + 9 * ε)) :
    gaussianPosRamp (5 * Real.log Y / 4) ≤
      (2 * (5 * Real.log Y / 4) / 5) * Real.exp (54 * ε * (5 * Real.log Y / 4) / 5) := by
  set u : ℝ := 5 * Real.log Y / 4
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have ha_le_b : 4 * u / 5 ≤ 6 * u / 5 := by linarith
  have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have h4u : 4 * u / 5 = Real.log Y := by dsimp [u]; ring
  have h6u : 6 * u / 5 = (3 / 2 : ℝ) * Real.log Y := by dsimp [u]; ring
  have hint : IntervalIntegrable
      (fun t => gaussianWeight u t * Real.exp (-t / 2) * max (primeRampLog t) 0)
      volume (4 * u / 5) (6 * u / 5) := by
    refine ContinuousOn.intervalIntegrable ?_
    have hsub : uIcc (4 * u / 5) (6 * u / 5) ⊆ Ici (0 : ℝ) := by
      rw [uIcc_of_le ha_le_b]
      intro t ht
      exact le_trans (by linarith) ht.1
    have hw : ContinuousOn (fun t => gaussianWeight u t) (uIcc (4 * u / 5) (6 * u / 5)) := by
      unfold gaussianWeight
      exact (Real.continuous_exp.comp
        (((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).div_const u))).continuousOn
    have he : ContinuousOn (fun t => Real.exp (-t / 2)) (uIcc (4 * u / 5) (6 * u / 5)) :=
      (Real.continuous_exp.comp (continuous_id.neg.div_const 2)).continuousOn
    have hg : ContinuousOn (fun t => max (primeRampLog t) 0) (uIcc (4 * u / 5) (6 * u / 5)) :=
      (continuousOn_primeRampLog.mono hsub).sup continuousOn_const
    exact (hw.mul he).mul hg
  have hpt : ∀ t ∈ Icc (4 * u / 5) (6 * u / 5),
      gaussianWeight u t * Real.exp (-t / 2) * max (primeRampLog t) 0 ≤
        Real.exp (54 * ε * u / 5) := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans (by linarith) ht.1
    have hY_le : Y ≤ Real.exp t := by
      rw [← Real.exp_log hY_pos]
      exact Real.exp_le_exp.mpr (by linarith [ht.1, h4u])
    have hexp_le : Real.exp t ≤ Y ^ (3 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hY_pos]
      exact Real.exp_le_exp.mpr (by linarith [ht.2, h6u])
    have hG_le : primeRampLog t ≤ Real.exp (((1 / 2 : ℝ) + 9 * ε) * t) := by
      simp only [primeRampLog, ht0, ↓reduceIte]
      have h1 := hwin (Real.exp t) hY_le hexp_le
      rwa [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, mul_comm] at h1
    have hmax_le : max (primeRampLog t) 0 ≤ Real.exp (((1 / 2 : ℝ) + 9 * ε) * t) :=
      max_le hG_le (Real.exp_pos _).le
    have hw_le1 : gaussianWeight u t ≤ 1 := by
      unfold gaussianWeight
      rw [Real.exp_le_one_iff]
      by_cases hu0 : u = 0
      · simp [hu0]
      · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (t - u)]) hu_pos.le
    calc
      gaussianWeight u t * Real.exp (-t / 2) * max (primeRampLog t) 0
          ≤ 1 * Real.exp (-t / 2) * Real.exp (((1 / 2 : ℝ) + 9 * ε) * t) := by
            have h1 : gaussianWeight u t * Real.exp (-t / 2) ≤ 1 * Real.exp (-t / 2) :=
              mul_le_mul_of_nonneg_right hw_le1 (Real.exp_pos _).le
            exact mul_le_mul h1 hmax_le (le_max_right _ _) (by positivity)
      _ = Real.exp (9 * ε * t) := by
            rw [one_mul, ← Real.exp_add]
            congr 1; ring
      _ ≤ Real.exp (54 * ε * u / 5) := by
            refine Real.exp_le_exp.mpr ?_
            have ht_hi : t ≤ 6 * u / 5 := ht.2
            nlinarith
  have hmono := intervalIntegral.integral_mono_on ha_le_b hint intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hlen : 6 * u / 5 - 4 * u / 5 = 2 * u / 5 := by ring
  rw [hlen] at hmono
  exact hmono

/-- **`PrimeEstimate (2) → (3)` in Lean 4 (zero `sorry`s, `#hp_natural`-strict):**
The one-sided prime-ramp window inequality `PrimeRampWindow` unconditionally implies
`GaussianPosRampZero`. -/
theorem gaussianPosRampZero_of_primeRampWindow (hW : PrimeRampWindow) :
    GaussianPosRampZero := by
  obtain ⟨εstar, hεstar, hwin⟩ := hW
  intro δ hδ U₀
  set ε : ℝ := min (εstar / 2) (δ / 22)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_lt : ε < εstar := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_δ : 54 * ε / 5 < δ / 2 := by
    have h1 : ε ≤ δ / 22 := min_le_right _ _
    linarith
  set C : ℝ := δ / 2 + |Real.log (δ / 2)| + 1
  have hC_pos : 0 < C := by
    dsimp [C]; linarith [abs_nonneg (Real.log (δ / 2))]
  set U₁ : ℝ := max (max U₀ 1) (4 * C / δ)
  have hU₁_ge_U₀ : U₀ ≤ U₁ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hU₁_ge1 : 1 ≤ U₁ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hU₁_geC : 4 * C / δ ≤ U₁ := le_max_right _ _
  set Y₀ : ℝ := Real.exp (4 * U₁ / 5)
  have hY₀_ge1 : 1 ≤ Y₀ := Real.one_le_exp (by linarith)
  obtain ⟨Y, hY_ge, hY_win⟩ := hwin ε hε_pos hε_lt Y₀ hY₀_ge1
  have hY_ge1 : 1 ≤ Y := le_trans hY₀_ge1 hY_ge
  set u : ℝ := 5 * Real.log Y / 4
  have hu_ge_U₁ : U₁ ≤ u := by
    have hlog := Real.log_le_log (Real.exp_pos _) hY_ge
    rw [Real.log_exp] at hlog
    dsimp [u]; linarith
  have hu_ge_U₀ : U₀ ≤ u := le_trans hU₁_ge_U₀ hu_ge_U₁
  have hu_pos : 0 < u := lt_of_lt_of_le (by linarith) hu_ge_U₁
  have hDu : gaussianPosRamp u ≤ (2 * u / 5) * Real.exp (54 * ε * u / 5) :=
    gaussianPosRamp_le_of_window hY_ge1 hε_pos.le hY_win
  have hDu_nonneg : 0 ≤ gaussianPosRamp u := gaussianPosRamp_nonneg hu_pos.le
  have hexp_ge1 : 1 ≤ Real.exp (54 * ε * u / 5) := Real.one_le_exp (by positivity)
  have h1_add_le : 1 + gaussianPosRamp u ≤ (1 + 2 * u / 5) * Real.exp (54 * ε * u / 5) := by
    nlinarith
  have hlog_le : Real.log (1 + gaussianPosRamp u) ≤
      Real.log (1 + 2 * u / 5) + 54 * ε * u / 5 := by
    have h1 : Real.log (1 + gaussianPosRamp u) ≤
        Real.log ((1 + 2 * u / 5) * Real.exp (54 * ε * u / 5)) :=
      Real.log_le_log (by linarith) h1_add_le
    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at h1
    exact h1
  have hlog_lin : Real.log (1 + 2 * u / 5) ≤ δ * u / 5 + C := by
    have ha_pos : 0 < δ / 2 := by linarith
    have hx_pos : 0 < 1 + 2 * u / 5 := by linarith
    have h_mul : Real.log ((δ / 2) * (1 + 2 * u / 5)) ≤ (δ / 2) * (1 + 2 * u / 5) - 1 :=
      Real.log_le_sub_one_of_pos (mul_pos ha_pos hx_pos)
    rw [Real.log_mul ha_pos.ne' hx_pos.ne'] at h_mul
    have habs : -Real.log (δ / 2) ≤ |Real.log (δ / 2)| := neg_le_abs _
    dsimp [C]
    linarith
  have hC_le : C ≤ δ * u / 4 := by
    have h1 : 4 * C / δ ≤ u := le_trans hU₁_geC hu_ge_U₁
    have h2 : 4 * C ≤ δ * u := by
      have := (div_le_iff₀ hδ).mp h1
      linarith
    linarith
  have hlog_lt : Real.log (1 + gaussianPosRamp u) < δ * u := by
    have h54 : 54 * ε * u / 5 < (δ / 2) * u := by
      have := mul_lt_mul_of_pos_right hε_δ hu_pos
      linarith
    linarith
  refine ⟨u, hu_ge_U₀, hu_pos, ?_⟩
  exact (div_lt_iff₀ hu_pos).mpr hlog_lt

end GaussianReduction

/-! ### Strict `#hp_natural` Verification -/
#hp_natural primeRampSz
#hp_natural primeRampG
#hp_natural primeRampLog
#hp_natural gaussianWeight
#hp_natural gaussianPosRamp
#hp_natural PrimeRampWindow
#hp_natural GaussianPosRampZero
#hp_natural gaussianPosRampZero_of_primeRampWindow

end HilbertPolya
