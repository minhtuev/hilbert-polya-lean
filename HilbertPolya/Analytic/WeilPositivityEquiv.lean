import Challenge
import HilbertPolya.Analytic.ZeroSummability
import HilbertPolya.Analytic.WeilTestTransform
import HilbertPolya.Analytic.RectResidue
import HilbertPolya.Analytic.HorizontalBound
import HilbertPolya.Analytic.WeilExplicitFormula

/-!
# `HilbertPolya.Analytic.WeilPositivityEquiv`

Equivalence between Weil positivity and the critical-line condition.
-/

open Complex MeasureTheory Filter Metric
open scoped ENNReal Topology BigOperators

namespace HilbertPolya

/-! ### Part 1: Unconditional Full-Strip Zero Summability -/

section FullStripSummability

/-- Functional-equation reflection preserves nontrivial zeros:
`IsNontrivialZero (1 - ρ) ↔ IsNontrivialZero ρ`. -/
private theorem isNontrivialZero_one_sub_iff {ρ : ℂ} :
    IsNontrivialZero (1 - ρ) ↔ IsNontrivialZero ρ := by
  rw [← xiEntire_eq_zero_iff, ← xiEntire_eq_zero_iff, xiEntire_one_sub]

/-- `xiEntire` is not identically zero anywhere, so its analytic order is finite everywhere. -/
private theorem analyticOrderAt_xiEntire_ne_top (s : ℂ) :
    analyticOrderAt xiEntire s ≠ ⊤ := by
  have hAn : AnalyticOnNhd ℂ xiEntire Set.univ :=
    (differentiableOn_univ.mpr differentiable_xiEntire).analyticOnNhd isOpen_univ
  have h0 : analyticOrderAt xiEntire 0 ≠ ⊤ := by
    rw [(differentiable_xiEntire.analyticAt 0).analyticOrderAt_eq_zero.mpr (by simp)]
    exact ENat.natCast_ne_top 0
  exact hAn.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ 0) (Set.mem_univ s) h0

/-- Functional-equation symmetry of vanishing order at nontrivial zeros:
`zeroOrder (1 - ρ) = zeroOrder ρ`. -/
private theorem zeroOrder_one_sub {ρ : ℂ} (hρ : IsNontrivialZero ρ) :
    zeroOrder (1 - ρ) = zeroOrder ρ := by
  have h1ρ : IsNontrivialZero (1 - ρ) := isNontrivialZero_one_sub_iff.mpr hρ
  rw [← analyticOrderNatAt_xiEntire_eq_zeroOrder h1ρ,
    ← analyticOrderNatAt_xiEntire_eq_zeroOrder hρ]
  have hAn : AnalyticAt ℂ xiEntire (1 - ρ) := differentiable_xiEntire.analyticAt (1 - ρ)
  have hne_top : analyticOrderAt xiEntire (1 - ρ) ≠ ⊤ := analyticOrderAt_xiEntire_ne_top (1 - ρ)
  set n : ℕ := analyticOrderNatAt xiEntire (1 - ρ)
  have hord : analyticOrderAt xiEntire (1 - ρ) = (n : ℕ∞) :=
    (ENat.natCast_toNat hne_top).symm
  obtain ⟨g, hg_an, hg_ne, hg_eq⟩ := (hAn.analyticOrderAt_eq_natCast.mp hord)
  have hcomp_an : AnalyticAt ℂ (fun z : ℂ => ((-1 : ℂ) ^ n) * g (1 - z)) ρ := by
    have h1 : AnalyticAt ℂ (fun z : ℂ => (1 : ℂ) - z) ρ := analyticAt_const.sub analyticAt_id
    exact analyticAt_const.mul (hg_an.comp h1)
  have hcomp_ne : ((-1 : ℂ) ^ n) * g (1 - ρ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n (by norm_num)) hg_ne
  have hev : ∀ᶠ z in 𝓝 ρ, xiEntire z = (z - ρ) ^ n * (((-1 : ℂ) ^ n) * g (1 - z)) := by
    have hcont : ContinuousAt (fun z : ℂ => (1 : ℂ) - z) ρ :=
      (continuous_const.sub continuous_id).continuousAt
    filter_upwards [hcont.eventually hg_eq] with z hz
    rw [← xiEntire_one_sub z]
    rw [show (1 : ℂ) - z - (1 - ρ) = (-1 : ℂ) * (z - ρ) by ring, mul_pow] at hz
    simpa [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hz
  have hord_ρ : analyticOrderAt xiEntire ρ = (n : ℕ∞) := by
    rw [analyticOrderAt_congr hev]
    have hpow_an : AnalyticAt ℂ (fun z : ℂ => (z - ρ) ^ n) ρ := by fun_prop
    change analyticOrderAt ((fun z : ℂ => (z - ρ) ^ n) *
      (fun z : ℂ => ((-1 : ℂ) ^ n) * g (1 - z))) ρ = (n : ℕ∞)
    rw [analyticOrderAt_mul hpow_an hcomp_an,
      hcomp_an.analyticOrderAt_eq_zero.mpr hcomp_ne, add_zero]
    have hpow_ord : analyticOrderAt (fun z : ℂ => (z - ρ) ^ n) ρ = (n : ℕ∞) := by
      induction n with
      | zero =>
        simp
      | succ k ih =>
        have hsplit : (fun z : ℂ => (z - ρ) ^ (k + 1)) =
            (fun z : ℂ => (z - ρ) ^ k) * (fun z : ℂ => z - ρ) := by
          ext z; exact pow_succ (z - ρ) k
        rw [hsplit, analyticOrderAt_mul (by fun_prop) (by fun_prop), ih,
          analyticOrderAt_id_sub_const_self]
        push_cast
        ring
    exact hpow_ord
  have hnat : analyticOrderNatAt xiEntire ρ = n := by
    unfold analyticOrderNatAt
    rw [hord_ρ]
    simp
  exact hnat.symm

/-- Sphere upper bound for `riemannZeta₁` on `sphere (2 + k * I) (19 / 10)`. -/
private lemma norm_riemannZeta₁_le_on_sphere_strip (k : ℤ) {z : ℂ}
    (hz : z ∈ Metric.sphere ((2 : ℂ) + (k : ℂ) * Complex.I) (19 / 10 : ℝ)) :
    ‖riemannZeta₁ z‖ ≤ 12 * (|(k : ℝ)| + 5) ^ 2 := by
  set c : ℂ := (2 : ℂ) + (k : ℂ) * Complex.I
  have hdist : ‖z - c‖ = 19 / 10 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
  have hre : (1 / 10 : ℝ) ≤ z.re := by
    have hcre : c.re = 2 := by simp [c]
    have habs : |z.re - 2| ≤ 19 / 10 := by
      calc
        |z.re - 2| = |(z - c).re| := by simp [hcre]
        _ ≤ ‖z - c‖ := Complex.abs_re_le_norm _
        _ = 19 / 10 := hdist
    linarith [(abs_le.mp habs).1]
  have hc_norm : ‖c‖ ≤ 2 + |(k : ℝ)| := by
    calc
      ‖(2 : ℂ) + (k : ℂ) * Complex.I‖ ≤ ‖(2 : ℂ)‖ + ‖(k : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = 2 + |(k : ℝ)| := by simp [Complex.norm_I, Complex.norm_intCast]
  have hz_norm : ‖z‖ ≤ |(k : ℝ)| + 4 := by
    have htri : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - c) c
    linarith
  have hz1_norm : ‖z - 1‖ ≤ |(k : ℝ)| + 5 := by
    have htri : ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le z 1
    rw [norm_one] at htri
    linarith
  have hbound := norm_riemannZeta₁_le_of_re_ge hre
  have hx : 0 ≤ |(k : ℝ)| := abs_nonneg _
  have hmul : ‖z - 1‖ * (1 + 10 * ‖z‖) ≤ (|(k : ℝ)| + 5) * (1 + 10 * (|(k : ℝ)| + 4)) :=
    mul_le_mul hz1_norm (by linarith) (by positivity) (by positivity)
  nlinarith

private lemma analyticOrderAt_riemannZeta₁_eq_strip {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt riemannZeta₁ s = analyticOrderAt riemannZeta s := by
  have hev : riemannZeta₁ =ᶠ[𝓝 s] fun z : ℂ => (z - 1) * riemannZeta z := by
    have hmem : ({1}ᶜ : Set ℂ) ∈ 𝓝 s := isOpen_compl_singleton.mem_nhds hs
    refine Filter.eventually_of_mem hmem fun z hz => ?_
    have hz1 : z ≠ 1 := hz
    dsimp only
    rw [riemannZeta_eq_inv_sub_mul hz1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz1), one_mul]
  rw [analyticOrderAt_congr hev]
  have hA1 : AnalyticAt ℂ (fun z : ℂ => z - 1) s := analyticAt_id.sub analyticAt_const
  have hA2 : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs
  have hmul : (fun z : ℂ => (z - 1) * riemannZeta z) = (fun z : ℂ => z - 1) * riemannZeta := rfl
  rw [hmul, analyticOrderAt_mul hA1 hA2, hA1.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hs),
    zero_add]

private lemma divisor_riemannZeta₁_eq_zeroOrder_strip {U : Set ℂ} {s : ℂ}
    (hsU : s ∈ U) (hs1 : s ≠ 1) :
    MeromorphicOn.divisor riemannZeta₁ U s = (zeroOrder s : ℤ) := by
  have hAn : AnalyticOnNhd ℂ riemannZeta₁ U :=
    (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ U)
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hAn hsU, analyticOrderAt_riemannZeta₁_eq_strip hs1]
  unfold zeroOrder analyticOrderNatAt
  cases h : analyticOrderAt riemannZeta s with
  | top => simp
  | coe n => simp

/-- Right-half critical strip box bound: every nontrivial zero with `Re ρ ∈ [1/2, 1)` and
`|Im ρ - k| ≤ 1/2` lies inside `closedBall (2 + k * I) (8 / 5)`, yielding the exact Jensen bound. -/
private lemma sum_zeroOrder_halfStrip_box_le (k : ℤ) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, IsNontrivialZero ρ ∧ (1 / 2 : ℝ) ≤ ρ.re ∧ |ρ.im - (k : ℝ)| ≤ 1 / 2) :
    ∑ ρ ∈ S, (zeroOrder ρ : ℝ) ≤
      Real.log (48 * (|(k : ℝ)| + 5) ^ 2) / Real.log (19 / 16) := by
  set c : ℂ := (2 : ℂ) + (k : ℂ) * Complex.I
  let r₀ : ℝ := 8 / 5
  let R₀ : ℝ := 19 / 10
  let M : ℝ := 12 * (|(k : ℝ)| + 5) ^ 2
  have hr₀_pos : 0 < |r₀| := by norm_num [r₀]
  have hr₀_lt_R₀ : |r₀| < |R₀| := by norm_num [r₀, R₀]
  have hM : 1 ≤ M := by
    have hx : 0 ≤ |(k : ℝ)| := abs_nonneg _
    dsimp only [M]
    nlinarith
  have hAnR : AnalyticOnNhd ℂ riemannZeta₁ (Metric.closedBall c |R₀|) :=
    (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  have hAnr : AnalyticOnNhd ℂ riemannZeta₁ (Metric.closedBall c |r₀|) :=
    (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  have hc_ge : (1 / 4 : ℝ) ≤ ‖riemannZeta₁ c‖ := norm_riemannZeta₁_two_add_mul_I_ge k
  have hc_ne : riemannZeta₁ c ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hc_ge; norm_num at hc_ge
  have hf_bound : ∀ z ∈ Metric.sphere c |R₀|, ‖riemannZeta₁ z‖ ≤ M := by
    intro z hz
    have hRabs : |R₀| = 19 / 10 := by norm_num [R₀]
    rw [hRabs] at hz
    exact norm_riemannZeta₁_le_on_sphere_strip k hz
  have hjensen := hAnR.sum_divisor_le hr₀_pos hr₀_lt_R₀ hM hc_ne hf_bound
  have hS_mem : ∀ ρ ∈ S, ρ ∈ Metric.closedBall c |r₀| := by
    intro ρ hρ
    obtain ⟨hnt, hre_ge, him_le⟩ := hS ρ hρ
    rw [Metric.mem_closedBall, dist_eq_norm, show |r₀| = 8 / 5 by norm_num [r₀]]
    have hsq : ‖ρ - c‖ ^ 2 ≤ (8 / 5 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (ρ - c).re = ρ.re - 2 := by simp [c]
      have him : (ρ - c).im = ρ.im - (k : ℝ) := by simp [c]
      rw [hre, him]
      have hre_bounds : -3 / 2 ≤ ρ.re - 2 ∧ ρ.re - 2 ≤ -1 := by
        constructor <;> linarith [hre_ge, hnt.2.2]
      have him_bounds := abs_le.mp him_le
      nlinarith
    exact le_of_sq_le_sq hsq (by norm_num)
  have hS_ne1 : ∀ ρ ∈ S, ρ ≠ 1 := by
    intro ρ hρ h1
    have hlt := (hS ρ hρ).1.2.2
    rw [h1, Complex.one_re] at hlt
    exact lt_irrefl 1 hlt
  have hsupp_fin : (MeromorphicOn.divisor riemannZeta₁ (Metric.closedBall c |r₀|)).support.Finite :=
    (MeromorphicOn.divisor riemannZeta₁ (Metric.closedBall c |r₀|)).finiteSupport
      (isCompact_closedBall c |r₀|)
  have hdiv_nonneg : ∀ u : ℂ, 0 ≤ MeromorphicOn.divisor riemannZeta₁ (Metric.closedBall c |r₀|) u :=
    fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hAnr u
  have hsum_int :
      ∑ ρ ∈ S, (zeroOrder ρ : ℤ) ≤
        ∑ᶠ u, MeromorphicOn.divisor riemannZeta₁ (Metric.closedBall c |r₀|) u := by
    have hEq : ∑ ρ ∈ S, (zeroOrder ρ : ℤ) =
        ∑ u ∈ S, MeromorphicOn.divisor riemannZeta₁ (Metric.closedBall c |r₀|) u :=
      Finset.sum_congr rfl fun ρ hρ =>
        (divisor_riemannZeta₁_eq_zeroOrder_strip (hS_mem ρ hρ) (hS_ne1 ρ hρ)).symm
    rw [hEq, finsum_eq_sum _ hsupp_fin]
    let T : Finset ℂ := S ∪ hsupp_fin.toFinset
    calc
      ∑ u ∈ S, MeromorphicOn.divisor riemannZeta₁ (Metric.closedBall c |r₀|) u
        ≤ ∑ u ∈ T, MeromorphicOn.divisor riemannZeta₁ (Metric.closedBall c |r₀|) u :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun u _ _ => hdiv_nonneg u)
      _ = ∑ u ∈ hsupp_fin.toFinset,
            MeromorphicOn.divisor riemannZeta₁ (Metric.closedBall c |r₀|) u := by
          refine (Finset.sum_subset Finset.subset_union_right fun u _ hu => ?_).symm
          rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hu
          exact hu
  have hsum_real :
      ∑ ρ ∈ S, (zeroOrder ρ : ℝ) ≤
        ((∑ᶠ u, MeromorphicOn.divisor riemannZeta₁ (Metric.closedBall c |r₀|) u : ℤ) : ℝ) := by
    have hcast : (∑ ρ ∈ S, (zeroOrder ρ : ℝ)) = ((∑ ρ ∈ S, (zeroOrder ρ : ℤ) : ℤ) : ℝ) := by
      push_cast
      rfl
    rw [hcast]
    exact_mod_cast hsum_int
  have hlog_le : Real.log (M / ‖riemannZeta₁ c‖) / Real.log (R₀ / r₀) ≤
      Real.log (48 * (|(k : ℝ)| + 5) ^ 2) / Real.log (19 / 16) := by
    have hratio : R₀ / r₀ = (19 / 16 : ℝ) := by norm_num [R₀, r₀]
    rw [hratio]
    have hdenom_pos : 0 < Real.log (19 / 16 : ℝ) := Real.log_pos (by norm_num)
    refine div_le_div_of_nonneg_right ?_ hdenom_pos.le
    refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
    have hM_div : M / ‖riemannZeta₁ c‖ ≤ M / (1 / 4) :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) hc_ge
    calc
      M / ‖riemannZeta₁ c‖ ≤ M / (1 / 4) := hM_div
      _ = 48 * (|(k : ℝ)| + 5) ^ 2 := by dsimp only [M]; ring
  exact (hsum_real.trans hjensen).trans hlog_le

/-- Full-strip unit-height box bound: combining the right half-strip `Re ρ ≥ 1/2` and the
reflected left half-strip `ρ ↦ 1 - ρ` bounds ALL nontrivial zeros with `|Im ρ - k| ≤ 1/2` by
twice the half-strip Jensen bound. -/
private lemma sum_zeroOrder_strip_box_le (k : ℤ) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, IsNontrivialZero ρ ∧ |ρ.im - (k : ℝ)| ≤ 1 / 2) :
    ∑ ρ ∈ S, (zeroOrder ρ : ℝ) ≤
      2 * (Real.log (48 * (|(k : ℝ)| + 5) ^ 2) / Real.log (19 / 16)) := by
  classical
  let Sge : Finset ℂ := S.filter (fun ρ => (1 / 2 : ℝ) ≤ ρ.re)
  let Slt : Finset ℂ := S.filter (fun ρ => ¬ ((1 / 2 : ℝ) ≤ ρ.re))
  have hsplit : (∑ ρ ∈ S, (zeroOrder ρ : ℝ)) =
      (∑ ρ ∈ Sge, (zeroOrder ρ : ℝ)) + (∑ ρ ∈ Slt, (zeroOrder ρ : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not S (fun ρ => (1 / 2 : ℝ) ≤ ρ.re) _).symm
  have hge_le : (∑ ρ ∈ Sge, (zeroOrder ρ : ℝ)) ≤
      Real.log (48 * (|(k : ℝ)| + 5) ^ 2) / Real.log (19 / 16) := by
    refine sum_zeroOrder_halfStrip_box_le k Sge fun ρ hρ => ?_
    have hmem := Finset.mem_filter.mp hρ
    exact ⟨(hS ρ hmem.1).1, hmem.2, (hS ρ hmem.1).2⟩
  have hlt_eq : (∑ ρ ∈ Slt, (zeroOrder ρ : ℝ)) =
      ∑ w ∈ Slt.image (fun ρ : ℂ => 1 - ρ), (zeroOrder w : ℝ) := by
    rw [Finset.sum_image (fun x _ y _ h => by linear_combination -h)]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hnt := (hS ρ (Finset.mem_filter.mp hρ).1).1
    rw [zeroOrder_one_sub hnt]
  have hlt_le : (∑ w ∈ Slt.image (fun ρ : ℂ => 1 - ρ), (zeroOrder w : ℝ)) ≤
      Real.log (48 * (|(k : ℝ)| + 5) ^ 2) / Real.log (19 / 16) := by
    have hbox := sum_zeroOrder_halfStrip_box_le (-k) (Slt.image (fun ρ : ℂ => 1 - ρ)) (by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨ρ, hρ, rfl⟩
      have hmem := Finset.mem_filter.mp hρ
      have hnt := (hS ρ hmem.1).1
      have him := (hS ρ hmem.1).2
      have hre_lt : ρ.re < 1 / 2 := not_le.mp hmem.2
      refine ⟨isNontrivialZero_one_sub_iff.mpr hnt, ?_, ?_⟩
      · simp only [Complex.sub_re, Complex.one_re]; linarith
      · have heq : (1 - ρ).im - ((-k : ℤ) : ℝ) = -(ρ.im - (k : ℝ)) := by simp; ring
        rw [heq, abs_neg]
        exact him)
    simpa only [Int.cast_neg, abs_neg] using hbox
  linarith [hsplit, hge_le, hlt_eq, hlt_le]

private lemma log_48_mul_sq_le_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.log (48 * (x + 5) ^ 2) ≤ 52 * (x + 5) ^ (1 / 2 : ℝ) := by
  have hxp : 0 < x + 5 := by linarith
  have h1le : (1 : ℝ) ≤ (x + 5) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hlog48 : Real.log 48 ≤ 48 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 48)
    linarith
  have hlogx : Real.log (x + 5) ≤ 2 * (x + 5) ^ (1 / 2 : ℝ) := by
    have hrpow_pos : 0 < (x + 5) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxp _
    have h1 : Real.log ((x + 5) ^ (1 / 2 : ℝ)) ≤ (x + 5) ^ (1 / 2 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hrpow_pos
    rw [Real.log_rpow hxp] at h1
    linarith
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast
  linarith

/-- **Part 1 Headline Theorem (Unconditional Full-Strip Zero Summability):**
Without assuming `RiemannHypothesis`, the vanishing orders of ALL nontrivial zeros of `riemannZeta`
in the full open critical strip `0 < Re ρ < 1` are summable against `1 / (1 + (Im ρ) ^ 2)`. -/
theorem summable_strip_zeroOrder_div_one_add_im_sq :
    Summable (fun ρ : {z : ℂ // IsNontrivialZero z} =>
      (zeroOrder ρ.1 : ℝ) / (1 + ρ.1.im ^ 2)) := by
  classical
  let C : ℝ := 104 / Real.log (19 / 16)
  have hlog_pos : 0 < Real.log (19 / 16 : ℝ) := Real.log_pos (by norm_num)
  have hC_nonneg : 0 ≤ C := div_nonneg (by norm_num) hlog_pos.le
  have hwt_ineq : ∀ (k : ℤ) (r : ℝ), |r - (k : ℝ)| ≤ 1 / 2 →
      1 + (k : ℝ) ^ 2 ≤ 8 * (1 + r ^ 2) := by
    intro k r hr
    have hkr := abs_le.mp hr
    have hsq : (r - (k : ℝ)) ^ 2 ≤ 1 / 4 := by nlinarith [hkr.1, hkr.2]
    nlinarith [sq_nonneg (2 * r - (k : ℝ)), hsq]
  have hmaj_nat : Summable (fun n : ℕ => 8 * C * ((n : ℝ) + 5) ^ (1 / 2 : ℝ) / (1 + (n : ℝ) ^ 2)) := by
    have hp_sum : Summable (fun n : ℕ => (8 * C * (6 : ℝ) ^ (1 / 2 : ℝ)) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left _
    have hshift : Summable (fun n : ℕ =>
        8 * C * (((n + 1 : ℕ) : ℝ) + 5) ^ (1 / 2 : ℝ) / (1 + ((n + 1 : ℕ) : ℝ) ^ 2)) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
        (hp_sum.comp_injective fun _ _ h => Nat.succ.inj h)
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hnp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
      have hnum : (((n + 1 : ℕ) : ℝ) + 5) ^ (1 / 2 : ℝ) ≤
          (6 : ℝ) ^ (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.mul_rpow (by norm_num) hnp.le]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have hden : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 + ((n + 1 : ℕ) : ℝ) ^ 2 := by linarith
      calc
        8 * C * (((n + 1 : ℕ) : ℝ) + 5) ^ (1 / 2 : ℝ) / (1 + ((n + 1 : ℕ) : ℝ) ^ 2)
          ≤ 8 * C * ((6 : ℝ) ^ (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) /
              ((n + 1 : ℕ) : ℝ) ^ 2 :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity))
              (by positivity) hden
        _ = (8 * C * (6 : ℝ) ^ (1 / 2 : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            have hsq : ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ) = ((n + 1 : ℕ) : ℝ) ^ 2 := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            have hpow : ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 =
                (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
              rw [← hsq, ← Real.rpow_sub hnp, ← Real.rpow_neg hnp.le]
              congr 1
              norm_num
            calc
              8 * C * ((6 : ℝ) ^ (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) /
                  ((n + 1 : ℕ) : ℝ) ^ 2
                = (8 * C * (6 : ℝ) ^ (1 / 2 : ℝ)) *
                    (((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) := by ring
              _ = (8 * C * (6 : ℝ) ^ (1 / 2 : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
                  rw [hpow]
    exact (summable_nat_add_iff 1).mp hshift
  have hmaj_int :
      Summable (fun k : ℤ => 8 * C * (|(k : ℝ)| + 5) ^ (1 / 2 : ℝ) / (1 + (k : ℝ) ^ 2)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hmaj_nat.congr fun n => by simp, hmaj_nat.congr fun n => by simp⟩
  refine summable_of_sum_le
    (c := ∑' k : ℤ, 8 * C * (|(k : ℝ)| + 5) ^ (1 / 2 : ℝ) / (1 + (k : ℝ) ^ 2))
    (fun ρ => by positivity) (fun S => ?_)
  let bucket : {z : ℂ // IsNontrivialZero z} → ℤ := fun ρ => ⌊ρ.1.im + 1 / 2⌋
  let K : Finset ℤ := S.image bucket
  have hgroup :
      ∑ ρ ∈ S, (zeroOrder ρ.1 : ℝ) / (1 + ρ.1.im ^ 2) =
        ∑ k ∈ K, ∑ ρ ∈ S with bucket ρ = k, (zeroOrder ρ.1 : ℝ) / (1 + ρ.1.im ^ 2) :=
    (Finset.sum_fiberwise_of_maps_to (fun ρ hρ => Finset.mem_image_of_mem bucket hρ) _).symm
  rw [hgroup]
  have hfiber : ∀ k ∈ K,
      (∑ ρ ∈ S with bucket ρ = k, (zeroOrder ρ.1 : ℝ) / (1 + ρ.1.im ^ 2)) ≤
        8 * C * (|(k : ℝ)| + 5) ^ (1 / 2 : ℝ) / (1 + (k : ℝ) ^ 2) := by
    intro k _
    let Sk : Finset {z : ℂ // IsNontrivialZero z} := S.filter (fun ρ => bucket ρ = k)
    have hSk_im : ∀ ρ ∈ Sk, |ρ.1.im - (k : ℝ)| ≤ 1 / 2 := by
      intro ρ hρ
      have hb : ⌊ρ.1.im + 1 / 2⌋ = k := (Finset.mem_filter.mp hρ).2
      have h1 : (k : ℝ) ≤ ρ.1.im + 1 / 2 := hb ▸ Int.floor_le (ρ.1.im + 1 / 2)
      have h2 : ρ.1.im + 1 / 2 < (k : ℝ) + 1 := hb ▸ Int.lt_floor_add_one (ρ.1.im + 1 / 2)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hwt : ∀ ρ ∈ Sk,
        (zeroOrder ρ.1 : ℝ) / (1 + ρ.1.im ^ 2) ≤
          (8 / (1 + (k : ℝ) ^ 2)) * (zeroOrder ρ.1 : ℝ) := by
      intro ρ hρ
      have hden := hwt_ineq k ρ.1.im (hSk_im ρ hρ)
      have hinv : (1 + ρ.1.im ^ 2)⁻¹ ≤ 8 / (1 + (k : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + (k : ℝ) ^ 2),
          inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 1 + ρ.1.im ^ 2)]
        linarith
      rw [div_eq_mul_inv, mul_comm (8 / _)]
      exact mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
    have hsum_img : (∑ ρ ∈ Sk, (zeroOrder ρ.1 : ℝ)) =
        ∑ z ∈ Sk.image Subtype.val, (zeroOrder z : ℝ) := by
      rw [Finset.sum_image (fun x _ y _ h => Subtype.ext h)]
    have hbox : (∑ z ∈ Sk.image Subtype.val, (zeroOrder z : ℝ)) ≤
        2 * (Real.log (48 * (|(k : ℝ)| + 5) ^ 2) / Real.log (19 / 16)) := by
      refine sum_zeroOrder_strip_box_le k (Sk.image Subtype.val) ?_
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨ρ, hρ, rfl⟩
      exact ⟨ρ.2, hSk_im ρ hρ⟩
    calc
      ∑ ρ ∈ Sk, (zeroOrder ρ.1 : ℝ) / (1 + ρ.1.im ^ 2)
        ≤ ∑ ρ ∈ Sk, (8 / (1 + (k : ℝ) ^ 2)) * (zeroOrder ρ.1 : ℝ) := Finset.sum_le_sum hwt
      _ = (8 / (1 + (k : ℝ) ^ 2)) * ∑ ρ ∈ Sk, (zeroOrder ρ.1 : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (8 / (1 + (k : ℝ) ^ 2)) *
            (2 * (Real.log (48 * (|(k : ℝ)| + 5) ^ 2) / Real.log (19 / 16))) := by
          gcongr
          rw [hsum_img]
          exact hbox
      _ ≤ (8 / (1 + (k : ℝ) ^ 2)) * (C * (|(k : ℝ)| + 5) ^ (1 / 2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hlog := log_48_mul_sq_le_sqrt (abs_nonneg (k : ℝ))
          have hdiv : Real.log (48 * (|(k : ℝ)| + 5) ^ 2) / Real.log (19 / 16) ≤
              52 * (|(k : ℝ)| + 5) ^ (1 / 2 : ℝ) / Real.log (19 / 16) :=
            div_le_div_of_nonneg_right hlog hlog_pos.le
          have hrew : C * (|(k : ℝ)| + 5) ^ (1 / 2 : ℝ) =
              2 * (52 * (|(k : ℝ)| + 5) ^ (1 / 2 : ℝ) / Real.log (19 / 16)) := by
            dsimp only [C]; ring
          linarith
      _ = 8 * C * (|(k : ℝ)| + 5) ^ (1 / 2 : ℝ) / (1 + (k : ℝ) ^ 2) := by ring
  calc
    ∑ k ∈ K, ∑ ρ ∈ S with bucket ρ = k, (zeroOrder ρ.1 : ℝ) / (1 + ρ.1.im ^ 2)
      ≤ ∑ k ∈ K, 8 * C * (|(k : ℝ)| + 5) ^ (1 / 2 : ℝ) / (1 + (k : ℝ) ^ 2) :=
        Finset.sum_le_sum hfiber
    _ ≤ ∑' k : ℤ, 8 * C * (|(k : ℝ)| + 5) ^ (1 / 2 : ℝ) / (1 + (k : ℝ) ^ 2) :=
        hmaj_int.sum_le_tsum K (fun _ _ => by positivity)

/-- Every compact subset of `ℂ` contains only finitely many zeros of `xiEntire` (i.e. nontrivial
zeros of `riemannZeta`). -/
private theorem finite_nontrivialZeros_inter_isCompact {K : Set ℂ} (hK : IsCompact K) :
    (K ∩ {z : ℂ | IsNontrivialZero z}).Finite := by
  have hAn : AnalyticOnNhd ℂ xiEntire Set.univ :=
    (differentiableOn_univ.mpr differentiable_xiEntire).analyticOnNhd isOpen_univ
  have hnot_freq : ∀ z : ℂ, ¬ (∃ᶠ w in 𝓝[≠] z, xiEntire w = 0) := by
    intro z hfreq
    have heq : Set.EqOn xiEntire 0 Set.univ :=
      hAn.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ z) hfreq
    have h0 : xiEntire 0 = 0 := heq (Set.mem_univ 0)
    simp at h0
  classical
  have hloc : ∀ z ∈ K, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ ∀ w ∈ U, w ≠ z → xiEntire w ≠ 0 := by
    intro z _
    have hev : ∀ᶠ w in 𝓝[≠] z, xiEntire w ≠ 0 := Filter.not_frequently.mp (hnot_freq z)
    rw [eventually_nhdsWithin_iff, _root_.eventually_nhds_iff] at hev
    rcases hev with ⟨U, hU, hUopen, hzU⟩
    exact ⟨U, hUopen, hzU, fun w hw hne => hU w hw hne⟩
  choose U hUopen hzU hUzero using hloc
  let V : ℂ → Set ℂ := fun z => if hz : z ∈ K then U z hz else ∅
  have hVopen : ∀ z ∈ K, IsOpen (V z) := fun z hz => by simp [V, hz, hUopen z hz]
  have hcover : K ⊆ ⋃ z ∈ K, V z := fun z hz => Set.mem_biUnion hz (by simp [V, hz, hzU z hz])
  rcases hK.elim_finite_subcover_image hVopen hcover with ⟨t, htK, htfin, htcover⟩
  refine htfin.subset fun w hw => ?_
  have hwU := htcover hw.1
  rw [Set.mem_iUnion₂] at hwU
  rcases hwU with ⟨z, hzt, hwVz⟩
  have hzK : z ∈ K := htK hzt
  simp only [V, hzK, ↓reduceDIte] at hwVz
  by_cases hwz : w = z
  · exact hwz ▸ hzt
  · exact absurd (xiEntire_eq_zero_iff.mpr hw.2) (hUzero z hzK w hwVz hwz)

/-- There are only finitely many nontrivial zeros with `|Im ρ| ≤ T`. -/
private theorem finite_nontrivialZeros_im_le (T : ℝ) :
    {z : ℂ | IsNontrivialZero z ∧ |z.im| ≤ T}.Finite := by
  let K : Set ℂ := Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-T) T
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  refine (finite_nontrivialZeros_inter_isCompact hK).subset fun z hz => ?_
  refine ⟨⟨⟨hz.1.2.1.le, hz.1.2.2.le⟩, abs_le.mp hz.2⟩, hz.1⟩

/-- The subtype of all nontrivial zeros of `riemannZeta` is countable. -/
private theorem countable_nontrivialZeros :
    Countable {z : ℂ // IsNontrivialZero z} := by
  have hset : ({z : ℂ | IsNontrivialZero z}).Countable := by
    have hunion : {z : ℂ | IsNontrivialZero z} =
        ⋃ n : ℕ, {z : ℂ | IsNontrivialZero z ∧ |z.im| ≤ (n : ℝ)} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hz
        obtain ⟨n, hn⟩ := exists_nat_ge |z.im|
        exact ⟨n, hz, hn⟩
      · rintro ⟨_, hz, _⟩
        exact hz
    rw [hunion]
    exact Set.countable_iUnion fun n => (finite_nontrivialZeros_im_le (n : ℝ)).countable
  exact Set.countable_coe_iff.mpr hset

end FullStripSummability

/-! ### Part 2: Unconditional Full-Strip `C_c^2(ℝ)` Weil Explicit Formula (Diagonal & Bilinear) -/

section UnconditionalExplicitFormula

/-- Helper: summability of `(zeroOrder ρ : ℂ) * weilPhi f ρ` over all nontrivial zeros for
every `IsCc2Test f`. -/
private theorem summable_strip_zeroOrder_mul_weilPhi {f : ℝ → ℂ} (hf : IsCc2Test f) :
    Summable (fun ρ : {z : ℂ // IsNontrivialZero z} => (zeroOrder ρ.1 : ℂ) * weilPhi f ρ.1) := by
  obtain ⟨C_Φ, hCΦ_nonneg, hΦ_bound⟩ := exists_weilPhi_strip_bound hf 2
  refine Summable.of_norm_bounded (summable_strip_zeroOrder_div_one_add_im_sq.mul_left C_Φ) fun ρ => ?_
  have hre : |ρ.1.re| ≤ (2 : ℝ) := by
    rw [abs_of_pos ρ.2.2.1]
    linarith [ρ.2.2.2]
  have hφ := hΦ_bound ρ.1 hre
  have hden : (1 : ℝ) ≤ 1 + ρ.1.im ^ 2 := by nlinarith [sq_nonneg ρ.1.im]
  have hpos : (0 : ℝ) < 1 + ρ.1.im ^ 2 := by linarith
  have hφ1 : ‖weilPhi f ρ.1‖ ≤ C_Φ / (1 + ρ.1.im ^ 2) := by
    calc
      ‖weilPhi f ρ.1‖ ≤ C_Φ / (1 + ρ.1.im ^ 2) ^ 2 := hφ
      _ ≤ C_Φ / (1 + ρ.1.im ^ 2) :=
          div_le_div_of_nonneg_left hCΦ_nonneg hpos (by nlinarith)
  rw [norm_mul, Complex.norm_natCast]
  calc
    (zeroOrder ρ.1 : ℝ) * ‖weilPhi f ρ.1‖
      ≤ (zeroOrder ρ.1 : ℝ) * (C_Φ / (1 + ρ.1.im ^ 2)) :=
        mul_le_mul_of_nonneg_left hφ1 (Nat.cast_nonneg _)
    _ = C_Φ * ((zeroOrder ρ.1 : ℝ) / (1 + ρ.1.im ^ 2)) := by ring

/-- **Part 2a Headline Theorem (Unconditional Full-Strip `C_c^2(ℝ)` Weil Explicit Formula):**
For EVERY `f : ℝ → ℂ` with `IsCc2Test f` (and ZERO `RiemannHypothesis` assumption),
`weilFormZetaFull f = ∑' ρ : {z : ℂ // IsNontrivialZero z}, (zeroOrder ρ.1 : ℂ) * weilPhi f ρ.1`. -/
theorem weilExplicitFormula_unconditional {f : ℝ → ℂ} (hf : IsCc2Test f) :
    weilFormZetaFull f =
      ∑' ρ : {z : ℂ // IsNontrivialZero z}, (zeroOrder ρ.1 : ℂ) * weilPhi f ρ.1 := by
  classical
  obtain ⟨T, C_H, hCH_pos, hT_range, hT_zero, hT_bound⟩ :=
    exists_good_heights_logDeriv_completedRiemannZeta_bound
  obtain ⟨C_Φ, hCΦ_nonneg, hΦ_bound⟩ := exists_weilPhi_strip_bound hf 2
  have hT_pos : ∀ n : ℕ, 0 < T n := fun n => by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith [(hT_range n).1]
  have hT_tendsto : Tendsto T atTop atTop := by
    have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_atTop_mono (fun n => (hT_range n).1) hnat
  let vert : ℕ → ℂ := fun n =>
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t in (-T n)..(T n),
        (weilPhi f (2 + (t : ℂ) * Complex.I) + weilPhi f (-1 - (t : ℂ) * Complex.I)) *
          logDeriv completedRiemannZeta (2 + (t : ℂ) * Complex.I))
  let horiz : ℕ → ℂ := fun n =>
    (1 / (2 * Real.pi * Complex.I)) *
      ((∫ x in (-1 : ℝ)..2, weilPhi f ((x : ℂ) - (T n : ℂ) * Complex.I) *
         logDeriv completedRiemannZeta ((x : ℂ) - (T n : ℂ) * Complex.I)) -
       (∫ x in (-1 : ℝ)..2, weilPhi f ((x : ℂ) + (T n : ℂ) * Complex.I) *
         logDeriv completedRiemannZeta ((x : ℂ) + (T n : ℂ) * Complex.I)))
  -- Step 1: Horizontal-edge integrals tend to `0`.
  have hhoriz_tendsto : Tendsto horiz atTop (𝓝 0) := by
    have hbound : ∀ n : ℕ,
        ‖horiz n‖ ≤ ((12 / Real.pi) * C_Φ * C_H) * ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2 := by
      intro n
      let B : ℝ := (C_Φ / (1 + (T n) ^ 2) ^ 2) * (C_H * ((n : ℝ) + 4) ^ 2)
      have hsub_le :
          ‖∫ x in (-1 : ℝ)..2, weilPhi f ((x : ℂ) - (T n : ℂ) * Complex.I) *
            logDeriv completedRiemannZeta ((x : ℂ) - (T n : ℂ) * Complex.I)‖ ≤
            3 * B := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 2)
          (C := B) (f := fun x : ℝ =>
            weilPhi f ((x : ℂ) - (T n : ℂ) * Complex.I) *
              logDeriv completedRiemannZeta ((x : ℂ) - (T n : ℂ) * Complex.I)) fun x hx => by
          rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 2)] at hx
          have hxIcc : x ∈ Set.Icc (-1 : ℝ) 2 := ⟨hx.1.le, hx.2⟩
          have hre : |((x : ℂ) - (T n : ℂ) * Complex.I).re| ≤ (2 : ℝ) := by
            have : ((x : ℂ) - (T n : ℂ) * Complex.I).re = x := by simp
            rw [this, abs_le]
            exact ⟨by linarith [hxIcc.1], hxIcc.2⟩
          have him : ((x : ℂ) - (T n : ℂ) * Complex.I).im ^ 2 = (T n) ^ 2 := by
            have : ((x : ℂ) - (T n : ℂ) * Complex.I).im = -T n := by simp
            rw [this, neg_sq]
          have hφ := hΦ_bound ((x : ℂ) - (T n : ℂ) * Complex.I) hre
          rw [him] at hφ
          rw [norm_mul]
          exact mul_le_mul hφ (hT_bound n x hxIcc).2 (norm_nonneg _) (by positivity)
        have hlen : |(2 : ℝ) - (-1 : ℝ)| = 3 := by norm_num
        rw [hlen] at h1
        linarith
      have hadd_le :
          ‖∫ x in (-1 : ℝ)..2, weilPhi f ((x : ℂ) + (T n : ℂ) * Complex.I) *
            logDeriv completedRiemannZeta ((x : ℂ) + (T n : ℂ) * Complex.I)‖ ≤
            3 * B := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 2)
          (C := B) (f := fun x : ℝ =>
            weilPhi f ((x : ℂ) + (T n : ℂ) * Complex.I) *
              logDeriv completedRiemannZeta ((x : ℂ) + (T n : ℂ) * Complex.I)) fun x hx => by
          rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 2)] at hx
          have hxIcc : x ∈ Set.Icc (-1 : ℝ) 2 := ⟨hx.1.le, hx.2⟩
          have hre : |((x : ℂ) + (T n : ℂ) * Complex.I).re| ≤ (2 : ℝ) := by
            have : ((x : ℂ) + (T n : ℂ) * Complex.I).re = x := by simp
            rw [this, abs_le]
            exact ⟨by linarith [hxIcc.1], hxIcc.2⟩
          have him : ((x : ℂ) + (T n : ℂ) * Complex.I).im ^ 2 = (T n) ^ 2 := by
            have : ((x : ℂ) + (T n : ℂ) * Complex.I).im = T n := by simp
            rw [this]
          have hφ := hΦ_bound ((x : ℂ) + (T n : ℂ) * Complex.I) hre
          rw [him] at hφ
          rw [norm_mul]
          exact mul_le_mul hφ (hT_bound n x hxIcc).1 (norm_nonneg _) (by positivity)
        have hlen : |(2 : ℝ) - (-1 : ℝ)| = 3 := by norm_num
        rw [hlen] at h1
        linarith
      have hnorm_pref : ‖(1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)‖ = 1 / (2 * Real.pi) := by
        rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
      have hhoriz_B : ‖horiz n‖ ≤ (3 / Real.pi) * B := by
        dsimp only [horiz]
        rw [norm_mul, hnorm_pref]
        have hdiff :
            ‖(∫ x in (-1 : ℝ)..2, weilPhi f ((x : ℂ) - (T n : ℂ) * Complex.I) *
                logDeriv completedRiemannZeta ((x : ℂ) - (T n : ℂ) * Complex.I)) -
              (∫ x in (-1 : ℝ)..2, weilPhi f ((x : ℂ) + (T n : ℂ) * Complex.I) *
                logDeriv completedRiemannZeta ((x : ℂ) + (T n : ℂ) * Complex.I))‖ ≤ 6 * B := by
          calc
            _ ≤ ‖∫ x in (-1 : ℝ)..2, weilPhi f ((x : ℂ) - (T n : ℂ) * Complex.I) *
                  logDeriv completedRiemannZeta ((x : ℂ) - (T n : ℂ) * Complex.I)‖ +
                ‖∫ x in (-1 : ℝ)..2, weilPhi f ((x : ℂ) + (T n : ℂ) * Complex.I) *
                  logDeriv completedRiemannZeta ((x : ℂ) + (T n : ℂ) * Complex.I)‖ :=
              norm_sub_le _ _
            _ ≤ 3 * B + 3 * B := add_le_add hsub_le hadd_le
            _ = 6 * B := by ring
        have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
        calc
          1 / (2 * Real.pi) * _ ≤ 1 / (2 * Real.pi) * (6 * B) := hmul
          _ = (3 / Real.pi) * B := by ring
      have hratio :
          ((n : ℝ) + 4) ^ 2 / (1 + (T n) ^ 2) ^ 2 ≤ 4 * ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2 := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hTn : (n : ℝ) + 2 ≤ T n := (hT_range n).1
        have hnum : ((n : ℝ) + 4) ^ 2 ≤ 4 * (1 + (T n) ^ 2) := by nlinarith
        have hden1 : ((n : ℝ) + 1) ^ 2 ≤ 1 + (T n) ^ 2 := by nlinarith
        have hposT : (0 : ℝ) < 1 + (T n) ^ 2 := by positivity
        have hposN : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
        calc
          ((n : ℝ) + 4) ^ 2 / (1 + (T n) ^ 2) ^ 2
            ≤ (4 * (1 + (T n) ^ 2)) / (1 + (T n) ^ 2) ^ 2 :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = 4 / (1 + (T n) ^ 2) := by field_simp [hposT.ne']
          _ ≤ 4 / ((n : ℝ) + 1) ^ 2 := div_le_div_of_nonneg_left (by norm_num) hposN hden1
          _ = 4 * ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2 := by rw [one_div, inv_pow, div_eq_mul_inv]
      have hB_le : B ≤ 4 * C_Φ * C_H * ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2 := by
        have hrew : B = C_Φ * C_H * (((n : ℝ) + 4) ^ 2 / (1 + (T n) ^ 2) ^ 2) := by
          dsimp only [B]; ring
        rw [hrew]
        calc
          C_Φ * C_H * (((n : ℝ) + 4) ^ 2 / (1 + (T n) ^ 2) ^ 2)
            ≤ C_Φ * C_H * (4 * ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2) :=
              mul_le_mul_of_nonneg_left hratio (by positivity)
          _ = 4 * C_Φ * C_H * ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2 := by ring
      calc
        ‖horiz n‖ ≤ (3 / Real.pi) * B := hhoriz_B
        _ ≤ (3 / Real.pi) * (4 * C_Φ * C_H * ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left hB_le (by positivity)
        _ = ((12 / Real.pi) * C_Φ * C_H) * ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2 := by ring
    have hdom_tendsto :
        Tendsto (fun n : ℕ => ((12 / Real.pi) * C_Φ * C_H) * ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2)
          atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (h1.pow 2).const_mul ((12 / Real.pi) * C_Φ * C_H)
    exact squeeze_zero_norm hbound hdom_tendsto
  -- Step 2: Vertical-edge integrals tend to `weilFormZetaFull f - zetaPoleTerm f f`.
  have hvert_tendsto : Tendsto vert atTop (𝓝 (weilFormZetaFull f - zetaPoleTerm f f)) :=
    (tendsto_vertical_edges_weilFormZetaFull_sub_pole hf).comp hT_tendsto
  have hRHS_tendsto :
      Tendsto (fun n : ℕ => vert n + horiz n) atTop (𝓝 (weilFormZetaFull f - zetaPoleTerm f f)) := by
    simpa using hvert_tendsto.add hhoriz_tendsto
  -- Step 3: Full-strip zero sum converges unconditionally to the `tsum`.
  let g : {z : ℂ // IsNontrivialZero z} → ℂ := fun ρ => (zeroOrder ρ.1 : ℂ) * weilPhi f ρ.1
  have hg_summ : Summable g := summable_strip_zeroOrder_mul_weilPhi hf
  have hS_fin : ∀ n : ℕ, ({ρ : {z : ℂ // IsNontrivialZero z} | |ρ.1.im| < T n}).Finite := fun n => by
    have hfin := (finite_nontrivialZeros_im_le (T n)).preimage
      ((Subtype.val_injective (p := IsNontrivialZero)).injOn)
    refine hfin.subset fun ρ hρ => ⟨ρ.2, le_of_lt hρ⟩
  let S_sub : ℕ → Finset {z : ℂ // IsNontrivialZero z} := fun n => (hS_fin n).toFinset
  have hLHS_sum_tendsto :
      Tendsto (fun n : ℕ => ∑ ρ ∈ S_sub n, g ρ) atTop (𝓝 (∑' ρ, g ρ)) := by
    rw [Filter.tendsto_def]
    intro U hU
    have hhas : ∀ᶠ F : Finset {z : ℂ // IsNontrivialZero z} in atTop, (∑ ρ ∈ F, g ρ) ∈ U :=
      hg_summ.hasSum.eventually hU
    rw [Filter.eventually_atTop] at hhas
    obtain ⟨F₀, hF₀⟩ := hhas
    let B : ℝ := 1 + ∑ ρ ∈ F₀, |ρ.1.im|
    have hevT : ∀ᶠ n : ℕ in atTop, B < T n := hT_tendsto.eventually (Filter.eventually_gt_atTop B)
    filter_upwards [hevT] with n hn
    have hsub : F₀ ⊆ S_sub n := by
      intro ρ hρ
      rw [(hS_fin n).mem_toFinset]
      have habs : |ρ.1.im| ≤ ∑ x ∈ F₀, |x.1.im| :=
        Finset.single_le_sum (fun x _ => abs_nonneg x.1.im) hρ
      change |ρ.1.im| < T n
      linarith
    exact hF₀ (S_sub n) hsub
  have hLHS_tendsto :
      Tendsto (fun n : ℕ => (∑ ρ ∈ S_sub n, g ρ) - zetaPoleTerm f f) atTop
        (𝓝 ((∑' ρ, g ρ) - zetaPoleTerm f f)) :=
    hLHS_sum_tendsto.sub tendsto_const_nhds
  -- Step 4: Match LHS and RHS for every `n : ℕ` via `weil_rect_identity`.
  have heq_n : ∀ n : ℕ, (∑ ρ ∈ S_sub n, g ρ) - zetaPoleTerm f f = vert n + horiz n := by
    intro n
    let S : Finset ℂ := (S_sub n).image Subtype.val
    have hS : ∀ ρ : ℂ, ρ ∈ S ↔ IsNontrivialZero ρ ∧ |ρ.im| < T n := by
      intro ρ
      constructor
      · intro hρ
        rcases Finset.mem_image.mp hρ with ⟨z, hz, rfl⟩
        exact ⟨z.2, (hS_fin n).mem_toFinset.mp hz⟩
      · rintro ⟨hnt, him⟩
        exact Finset.mem_image.mpr ⟨⟨ρ, hnt⟩, (hS_fin n).mem_toFinset.mpr him, rfl⟩
    have hrect := weil_rect_identity (weilPhi_entire hf) (hT_pos n) (hT_zero n) S hS
    have hsum_S : (∑ ρ ∈ S, (zeroOrder ρ : ℂ) * weilPhi f ρ) = ∑ ρ ∈ S_sub n, g ρ := by
      dsimp only [S]
      rw [Finset.sum_image (fun x _ y _ h => Subtype.ext h)]
    have hpole : weilPhi f 0 + weilPhi f 1 = zetaPoleTerm f f := by
      rw [add_comm]
      exact weilPhi_one_add_zero f
    calc
      (∑ ρ ∈ S_sub n, g ρ) - zetaPoleTerm f f
        = (∑ ρ ∈ S, (zeroOrder ρ : ℂ) * weilPhi f ρ) - weilPhi f 0 - weilPhi f 1 := by
            rw [hsum_S, ← hpole]; ring
      _ = vert n + horiz n := hrect
  -- Step 5: Uniqueness of limits and cancellation of `zetaPoleTerm f f`.
  have hlim_eq : (∑' ρ, g ρ) - zetaPoleTerm f f = weilFormZetaFull f - zetaPoleTerm f f :=
    tendsto_nhds_unique (hLHS_tendsto.congr heq_n) hRHS_tendsto
  exact (sub_left_inj.mp hlim_eq).symm

/-- Exact full prime-side sesquilinear Weil form on compactly supported functions, with exact
cutoff `⌈exp (supportRadius f + supportRadius g)⌉₊` beyond which `shiftCorr f g (± log n) = 0`. -/
noncomputable def weilFormZetaFullBilin (f g : ℝ → ℂ) : ℂ :=
  weilFormZeta (Nat.ceil (Real.exp (supportRadius f + supportRadius g))) f g

/-- Sesquilinear bilateral Mellin / Laplace test-function transform associated to a pair `f, g`:
`weilPhiBilin f g s = poleEval f (1 / 2 - s) * star (poleEval g (star s - 1 / 2))`. -/
noncomputable def weilPhiBilin (f g : ℝ → ℂ) (s : ℂ) : ℂ :=
  poleEval f (1 / 2 - s) * star (poleEval g (star s - 1 / 2))

private lemma weilFormZetaFullBilin_self (f : ℝ → ℂ) :
    weilFormZetaFullBilin f f = weilFormZetaFull f := by
  unfold weilFormZetaFullBilin weilFormZetaFull
  rw [two_mul]

private lemma weilPhiBilin_self (f : ℝ → ℂ) (s : ℂ) :
    weilPhiBilin f f s = weilPhi f s := rfl

private lemma weilFormZetaFullBilin_conj_symm (f g : ℝ → ℂ) :
    star (weilFormZetaFullBilin f g) = weilFormZetaFullBilin g f := by
  unfold weilFormZetaFullBilin
  rw [weilFormZeta_conj_symm, add_comm (supportRadius f) (supportRadius g)]

private lemma supportRadius_nonneg {f : ℝ → ℂ} (hsupp : HasCompactSupport f) :
    0 ≤ supportRadius f := by
  have hbdd : BddAbove (insert (0 : ℝ) (abs '' tsupport f)) := by
    rcases hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ) with ⟨R, hR⟩
    refine ⟨max R 0, ?_⟩
    rintro y (rfl | ⟨x, hx, rfl⟩)
    · exact le_max_right R 0
    · have hx' : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hx
      exact hx'.trans (le_max_left R 0)
  exact le_csSup hbdd (Set.mem_insert 0 _)

private lemma eq_zero_of_outside_supportRadius {f : ℝ → ℂ} (hsupp : HasCompactSupport f)
    {x : ℝ} (hx : x ∉ Set.Icc (-supportRadius f) (supportRadius f)) : f x = 0 := by
  have hbdd : BddAbove (insert (0 : ℝ) (abs '' tsupport f)) := by
    rcases hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ) with ⟨R, hR⟩
    refine ⟨max R 0, ?_⟩
    rintro y (rfl | ⟨u, hu, rfl⟩)
    · exact le_max_right R 0
    · have hu' : |u| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hu
      exact hu'.trans (le_max_left R 0)
  by_contra hfx
  have hx_tsupp : x ∈ tsupport f := subset_tsupport f hfx
  have habs_le : |x| ≤ supportRadius f :=
    le_csSup hbdd (Set.mem_insert_of_mem 0 ⟨x, hx_tsupp, rfl⟩)
  exact hx (abs_le.mp habs_le)

private lemma shiftCorr_bilin_eq_zero_of_outside {L₁ L₂ t : ℝ} {f g : ℝ → ℂ}
    (hf : ∀ x, x ∉ Set.Icc (-L₁) L₁ → f x = 0)
    (hg : ∀ x, x ∉ Set.Icc (-L₂) L₂ → g x = 0)
    (ht : L₁ + L₂ < |t|) :
    shiftCorr f g t = 0 := by
  unfold shiftCorr
  have hzero : ∀ u : ℝ, f (u + t) * star (g u) = 0 := fun u => by
    by_cases hu : u ∈ Set.Icc (-L₂) L₂
    · have hut : u + t ∉ Set.Icc (-L₁) L₁ := fun hmem => by
        have h1 : t ≤ L₁ + L₂ := by linarith [hu.1, hmem.2]
        have h2 : -t ≤ L₁ + L₂ := by linarith [hu.2, hmem.1]
        have habs : |t| ≤ L₁ + L₂ := abs_le.mpr ⟨by linarith, h1⟩
        linarith
      rw [hf (u + t) hut, zero_mul]
    · rw [hg u hu, star_zero, mul_zero]
  simp_rw [hzero]
  simp

/-- Cutoff stability of `weilFormZetaFullBilin`: for any cutoff `M` above the support-sum
threshold, `weilFormZetaFullBilin f g = weilFormZeta M f g`. -/
private theorem weilFormZetaFullBilin_eq_weilFormZeta_of_le {f g : ℝ → ℂ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    {M : ℕ} (hM : Nat.ceil (Real.exp (supportRadius f + supportRadius g)) ≤ M) :
    weilFormZetaFullBilin f g = weilFormZeta M f g := by
  let M₀ : ℕ := Nat.ceil (Real.exp (supportRadius f + supportRadius g))
  unfold weilFormZetaFullBilin weilFormZeta weilForm
  congr 1
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hM) ?_
  intro n hn hn0
  have hn_ge2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn_gt : M₀ < n := by
    by_contra hle
    exact hn0 (Finset.mem_Icc.mpr ⟨hn_ge2, not_lt.mp hle⟩)
  have hexp_lt : Real.exp (supportRadius f + supportRadius g) < (n : ℝ) := by
    have h1 : Real.exp (supportRadius f + supportRadius g) ≤ (M₀ : ℝ) := Nat.le_ceil _
    have h2 : (M₀ : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn_gt
    linarith
  have hlog_gt : supportRadius f + supportRadius g < Real.log (n : ℝ) := by
    rw [← Real.log_exp (supportRadius f + supportRadius g)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hgt_pos : supportRadius f + supportRadius g < |Real.log (n : ℝ)| := by
    rwa [abs_of_pos hlog_pos]
  have hgt_neg : supportRadius f + supportRadius g < |-Real.log (n : ℝ)| := by
    rwa [abs_neg]
  rw [shiftCorr_bilin_eq_zero_of_outside (fun _ hx => eq_zero_of_outside_supportRadius hf hx)
        (fun _ hx => eq_zero_of_outside_supportRadius hg hx) hgt_pos,
      shiftCorr_bilin_eq_zero_of_outside (fun _ hx => eq_zero_of_outside_supportRadius hf hx)
        (fun _ hx => eq_zero_of_outside_supportRadius hg hx) hgt_neg,
      add_zero, mul_zero]

private lemma isCc2Test_add {f g : ℝ → ℂ} (hf : IsCc2Test f) (hg : IsCc2Test g) :
    IsCc2Test (f + g) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

private lemma isCc2Test_smul (c : ℂ) {f : ℝ → ℂ} (hf : IsCc2Test f) :
    IsCc2Test (c • f) :=
  ⟨hf.1.const_smul c, hf.2.smul_left⟩

private lemma isCc2Test_sub {f g : ℝ → ℂ} (hf : IsCc2Test f) (hg : IsCc2Test g) :
    IsCc2Test (f - g) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

private lemma poleEval_add {f₁ f₂ : ℝ → ℂ} (hf₁ : IsCc2Test f₁) (hf₂ : IsCc2Test f₂) (s : ℂ) :
    poleEval (f₁ + f₂) s = poleEval f₁ s + poleEval f₂ s := by
  unfold poleEval
  have h1 : Integrable (fun u : ℝ => f₁ u * Complex.exp (s * (u : ℂ))) :=
    (hf₁.1.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hf₁.2.mul_right
  have h2 : Integrable (fun u : ℝ => f₂ u * Complex.exp (s * (u : ℂ))) :=
    (hf₂.1.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hf₂.2.mul_right
  have hfun : (fun u : ℝ => (f₁ + f₂) u * Complex.exp (s * (u : ℂ))) =
      (fun u : ℝ => f₁ u * Complex.exp (s * (u : ℂ)) + f₂ u * Complex.exp (s * (u : ℂ))) := by
    ext u; simp [add_mul]
  rw [hfun, integral_add h1 h2]

private lemma poleEval_smul (c : ℂ) (f : ℝ → ℂ) (s : ℂ) :
    poleEval (c • f) s = c * poleEval f s := by
  unfold poleEval
  have hfun : (fun u : ℝ => (c • f) u * Complex.exp (s * (u : ℂ))) =
      fun u : ℝ => c * (f u * Complex.exp (s * (u : ℂ))) := by
    ext u; simp [mul_assoc]
  rw [hfun, integral_const_mul]

private lemma shiftCorr_add_left {f₁ f₂ g : ℝ → ℂ} (hf₁ : IsCc2Test f₁) (hf₂ : IsCc2Test f₂)
    (hg : IsCc2Test g) (t : ℝ) :
    shiftCorr (f₁ + f₂) g t = shiftCorr f₁ g t + shiftCorr f₂ g t := by
  unfold shiftCorr
  have h1 : Integrable (fun u : ℝ => f₁ (u + t) * star (g u)) :=
    ((hf₁.1.continuous.comp (continuous_id.add continuous_const)).mul
      (continuous_star.comp hg.1.continuous)).integrable_of_hasCompactSupport
      (hg.2.comp_left (star_zero ℂ)).mul_left
  have h2 : Integrable (fun u : ℝ => f₂ (u + t) * star (g u)) :=
    ((hf₂.1.continuous.comp (continuous_id.add continuous_const)).mul
      (continuous_star.comp hg.1.continuous)).integrable_of_hasCompactSupport
      (hg.2.comp_left (star_zero ℂ)).mul_left
  have hfun : (fun u : ℝ => (f₁ + f₂) (u + t) * star (g u)) =
      fun u : ℝ => f₁ (u + t) * star (g u) + f₂ (u + t) * star (g u) := by
    ext u; simp [add_mul]
  rw [hfun, integral_add h1 h2]

private lemma shiftCorr_smul_left (c : ℂ) (f g : ℝ → ℂ) (t : ℝ) :
    shiftCorr (c • f) g t = c * shiftCorr f g t := by
  unfold shiftCorr
  have hfun : (fun u : ℝ => (c • f) (u + t) * star (g u)) =
      fun u : ℝ => c * (f (u + t) * star (g u)) := by
    ext u; simp [mul_assoc]
  rw [hfun, integral_const_mul]

private lemma integrable_archKernZeta_mul_poleEval_pair {f g : ℝ → ℂ}
    (hf : IsCc2Test f) (hg : IsCc2Test g) :
    Integrable (fun r : ℝ =>
      (archKernZeta r : ℂ) *
        (poleEval f (-(r : ℂ) * Complex.I) * star (poleEval g (-(r : ℂ) * Complex.I)))) := by
  obtain ⟨Cf, hCf, hf_strip⟩ := exists_weilPhi_strip_bound hf 1
  obtain ⟨Cg, hCg, hg_strip⟩ := exists_weilPhi_strip_bound hg 1
  obtain ⟨A, B, hA, hB, harch_bound⟩ := exists_abs_archKernZeta_le_linear
  have hf_bound : ∀ r : ℝ, ‖poleEval f (-(r : ℂ) * Complex.I)‖ ≤ Real.sqrt Cf / (1 + r ^ 2) := by
    intro r
    have hre : |((1 / 2 : ℂ) + (r : ℂ) * Complex.I).re| ≤ (1 : ℝ) := by norm_num
    have h1 := hf_strip ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) hre
    have him : ((1 / 2 : ℂ) + (r : ℂ) * Complex.I).im = r := by simp
    rw [weilPhi_critLine, him, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)] at h1
    have hsq : ‖fourierEval f r‖ ^ 2 ≤ (Real.sqrt Cf / (1 + r ^ 2)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hCf]
      exact h1
    exact le_of_sq_le_sq hsq (by positivity)
  have hg_bound : ∀ r : ℝ, ‖poleEval g (-(r : ℂ) * Complex.I)‖ ≤ Real.sqrt Cg / (1 + r ^ 2) := by
    intro r
    have hre : |((1 / 2 : ℂ) + (r : ℂ) * Complex.I).re| ≤ (1 : ℝ) := by norm_num
    have h1 := hg_strip ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) hre
    have him : ((1 / 2 : ℂ) + (r : ℂ) * Complex.I).im = r := by simp
    rw [weilPhi_critLine, him, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)] at h1
    have hsq : ‖fourierEval g r‖ ^ 2 ≤ (Real.sqrt Cg / (1 + r ^ 2)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hCg]
      exact h1
    exact le_of_sq_le_sq hsq (by positivity)
  have hcont_f : Continuous (fun r : ℝ => poleEval f (-(r : ℂ) * Complex.I)) := by
    have hcont_pe : Continuous (fun r : ℝ => ∫ u : ℝ, f u * Complex.exp (-(r : ℂ) * Complex.I * (u : ℂ))) := by
      refine continuous_of_dominated (bound := fun u : ℝ => ‖f u‖) ?_ ?_ ?_ ?_
      · intro r
        exact (hf.1.continuous.mul (by fun_prop)).aestronglyMeasurable
      · intro r
        refine Eventually.of_forall fun u => ?_
        rw [norm_mul, Complex.norm_exp]
        have hre0 : (-(r : ℂ) * Complex.I * (u : ℂ)).re = 0 := by simp
        rw [hre0, Real.exp_zero, mul_one]
      · exact hf.1.continuous.norm.integrable_of_hasCompactSupport hf.2.norm
      · exact Eventually.of_forall fun u => continuous_const.mul (by fun_prop)
    exact hcont_pe
  have hcont_g : Continuous (fun r : ℝ => poleEval g (-(r : ℂ) * Complex.I)) := by
    refine continuous_of_dominated (bound := fun u : ℝ => ‖g u‖) ?_ ?_ ?_ ?_
    · intro r
      exact (hg.1.continuous.mul (by fun_prop)).aestronglyMeasurable
    · intro r
      refine Eventually.of_forall fun u => ?_
      rw [norm_mul, Complex.norm_exp]
      have hre0 : (-(r : ℂ) * Complex.I * (u : ℂ)).re = 0 := by simp
      rw [hre0, Real.exp_zero, mul_one]
    · exact hg.1.continuous.norm.integrable_of_hasCompactSupport hg.2.norm
    · exact Eventually.of_forall fun u => continuous_const.mul (by fun_prop)
  have hcont_all : Continuous (fun r : ℝ =>
      (archKernZeta r : ℂ) *
        (poleEval f (-(r : ℂ) * Complex.I) * star (poleEval g (-(r : ℂ) * Complex.I)))) :=
    (Complex.continuous_ofReal.comp archKernZeta_continuous).mul
      (hcont_f.mul (continuous_star.comp hcont_g))
  let K : ℝ := (A + 2 * B) * (Real.sqrt Cf * Real.sqrt Cg)
  refine (integrable_inv_one_add_sq.const_mul K).mono' hcont_all.aestronglyMeasurable
    (Eventually.of_forall fun r => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
  have hpos : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have habs_le : |r| ≤ 1 + r ^ 2 := by
    have := sq_nonneg (|r| - 1)
    have hsq : |r| ^ 2 = r ^ 2 := sq_abs r
    nlinarith
  have hlin : |archKernZeta r| ≤ (A + 2 * B) * (1 + r ^ 2) := by
    have h0 := harch_bound r
    have h1 : 1 ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg r]
    nlinarith
  have hprod : ‖poleEval f (-(r : ℂ) * Complex.I)‖ * ‖poleEval g (-(r : ℂ) * Complex.I)‖ ≤
      (Real.sqrt Cf * Real.sqrt Cg) / (1 + r ^ 2) ^ 2 := by
    calc
      ‖poleEval f (-(r : ℂ) * Complex.I)‖ * ‖poleEval g (-(r : ℂ) * Complex.I)‖
        ≤ (Real.sqrt Cf / (1 + r ^ 2)) * (Real.sqrt Cg / (1 + r ^ 2)) :=
          mul_le_mul (hf_bound r) (hg_bound r) (norm_nonneg _) (by positivity)
      _ = (Real.sqrt Cf * Real.sqrt Cg) / (1 + r ^ 2) ^ 2 := by
          rw [div_mul_div_comm, ← sq]
  calc
    |archKernZeta r| *
        (‖poleEval f (-(r : ℂ) * Complex.I)‖ * ‖poleEval g (-(r : ℂ) * Complex.I)‖)
      ≤ ((A + 2 * B) * (1 + r ^ 2)) * ((Real.sqrt Cf * Real.sqrt Cg) / (1 + r ^ 2) ^ 2) :=
        mul_le_mul hlin hprod (by positivity) (by positivity)
    _ = K * (1 + r ^ 2)⁻¹ := by
        dsimp only [K]
        field_simp [hpos.ne']

private lemma archIntegral_add_left {f₁ f₂ g : ℝ → ℂ} (hf₁ : IsCc2Test f₁)
    (hf₂ : IsCc2Test f₂) (hg : IsCc2Test g) :
    archIntegral archKernZeta (f₁ + f₂) g =
      archIntegral archKernZeta f₁ g + archIntegral archKernZeta f₂ g := by
  unfold archIntegral
  rw [← mul_add]
  congr 1
  rw [← integral_add (integrable_archKernZeta_mul_poleEval_pair hf₁ hg)
    (integrable_archKernZeta_mul_poleEval_pair hf₂ hg)]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [poleEval_add hf₁ hf₂]
  ring

private lemma archIntegral_smul_left (c : ℂ) (f g : ℝ → ℂ) :
    archIntegral archKernZeta (c • f) g = c * archIntegral archKernZeta f g := by
  unfold archIntegral
  have hfun : (fun r : ℝ =>
      (archKernZeta r : ℂ) *
        (poleEval (c • f) (-(r : ℂ) * Complex.I) * star (poleEval g (-(r : ℂ) * Complex.I)))) =
      fun r : ℝ => c * ((archKernZeta r : ℂ) *
        (poleEval f (-(r : ℂ) * Complex.I) * star (poleEval g (-(r : ℂ) * Complex.I)))) := by
    ext r
    rw [poleEval_smul]
    ring
  rw [hfun, integral_const_mul]
  ring

private lemma weilFormZetaFullBilin_add_left {f₁ f₂ g : ℝ → ℂ} (hf₁ : IsCc2Test f₁)
    (hf₂ : IsCc2Test f₂) (hg : IsCc2Test g) :
    weilFormZetaFullBilin (f₁ + f₂) g =
      weilFormZetaFullBilin f₁ g + weilFormZetaFullBilin f₂ g := by
  let M : ℕ :=
    max (Nat.ceil (Real.exp (supportRadius (f₁ + f₂) + supportRadius g)))
      (max (Nat.ceil (Real.exp (supportRadius f₁ + supportRadius g)))
        (Nat.ceil (Real.exp (supportRadius f₂ + supportRadius g))))
  rw [weilFormZetaFullBilin_eq_weilFormZeta_of_le (hf₁.2.add hf₂.2) hg.2 (le_max_left _ _),
      weilFormZetaFullBilin_eq_weilFormZeta_of_le hf₁.2 hg.2
        ((le_max_left _ _).trans (le_max_right _ _)),
      weilFormZetaFullBilin_eq_weilFormZeta_of_le hf₂.2 hg.2
        ((le_max_right _ _).trans (le_max_right _ _))]
  unfold weilFormZeta weilForm archZeta zetaPoleTerm
  rw [poleEval_add hf₁ hf₂, poleEval_add hf₁ hf₂, archIntegral_add_left hf₁ hf₂ hg]
  have hsum :
      (∑ n ∈ Finset.Icc 2 M,
        ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          (shiftCorr (f₁ + f₂) g (Real.log (n : ℝ)) + shiftCorr (f₁ + f₂) g (-Real.log (n : ℝ)))) =
      (∑ n ∈ Finset.Icc 2 M,
        ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          (shiftCorr f₁ g (Real.log (n : ℝ)) + shiftCorr f₁ g (-Real.log (n : ℝ)))) +
      (∑ n ∈ Finset.Icc 2 M,
        ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          (shiftCorr f₂ g (Real.log (n : ℝ)) + shiftCorr f₂ g (-Real.log (n : ℝ)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [shiftCorr_add_left hf₁ hf₂ hg, shiftCorr_add_left hf₁ hf₂ hg]
    ring
  rw [hsum]
  ring

private lemma weilFormZetaFullBilin_smul_left (c : ℂ) {f g : ℝ → ℂ} (hf : IsCc2Test f)
    (hg : IsCc2Test g) :
    weilFormZetaFullBilin (c • f) g = c * weilFormZetaFullBilin f g := by
  let M : ℕ :=
    max (Nat.ceil (Real.exp (supportRadius (c • f) + supportRadius g)))
      (Nat.ceil (Real.exp (supportRadius f + supportRadius g)))
  rw [weilFormZetaFullBilin_eq_weilFormZeta_of_le (isCc2Test_smul c hf).2 hg.2 (le_max_left _ _),
      weilFormZetaFullBilin_eq_weilFormZeta_of_le hf.2 hg.2 (le_max_right _ _)]
  unfold weilFormZeta weilForm archZeta zetaPoleTerm
  rw [poleEval_smul, poleEval_smul, archIntegral_smul_left]
  have hsum :
      (∑ n ∈ Finset.Icc 2 M,
        ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          (shiftCorr (c • f) g (Real.log (n : ℝ)) + shiftCorr (c • f) g (-Real.log (n : ℝ)))) =
      c * ∑ n ∈ Finset.Icc 2 M,
        ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          (shiftCorr f g (Real.log (n : ℝ)) + shiftCorr f g (-Real.log (n : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [shiftCorr_smul_left, shiftCorr_smul_left]
    ring
  rw [hsum]
  ring

private lemma weilFormZetaFullBilin_add_right {f g₁ g₂ : ℝ → ℂ} (hf : IsCc2Test f)
    (hg₁ : IsCc2Test g₁) (hg₂ : IsCc2Test g₂) :
    weilFormZetaFullBilin f (g₁ + g₂) =
      weilFormZetaFullBilin f g₁ + weilFormZetaFullBilin f g₂ := by
  have h := congrArg star (weilFormZetaFullBilin_add_left hg₁ hg₂ hf)
  simpa only [weilFormZetaFullBilin_conj_symm, star_add] using h

private lemma weilFormZetaFullBilin_smul_right (c : ℂ) {f g : ℝ → ℂ} (hf : IsCc2Test f)
    (hg : IsCc2Test g) :
    weilFormZetaFullBilin f (c • g) = star c * weilFormZetaFullBilin f g := by
  have h := congrArg star (weilFormZetaFullBilin_smul_left c hg hf)
  simpa only [weilFormZetaFullBilin_conj_symm, star_mul, mul_comm] using h

private lemma weilFormZetaFullBilin_sub_left {f₁ f₂ g : ℝ → ℂ} (hf₁ : IsCc2Test f₁)
    (hf₂ : IsCc2Test f₂) (hg : IsCc2Test g) :
    weilFormZetaFullBilin (f₁ - f₂) g =
      weilFormZetaFullBilin f₁ g - weilFormZetaFullBilin f₂ g := by
  have hrew : f₁ - f₂ = f₁ + (-1 : ℂ) • f₂ := by ext x; simp [sub_eq_add_neg]
  rw [hrew, weilFormZetaFullBilin_add_left hf₁ (isCc2Test_smul (-1) hf₂) hg,
      weilFormZetaFullBilin_smul_left (-1) hf₂ hg]
  ring

private lemma weilFormZetaFullBilin_sub_right {f g₁ g₂ : ℝ → ℂ} (hf : IsCc2Test f)
    (hg₁ : IsCc2Test g₁) (hg₂ : IsCc2Test g₂) :
    weilFormZetaFullBilin f (g₁ - g₂) =
      weilFormZetaFullBilin f g₁ - weilFormZetaFullBilin f g₂ := by
  have hrew : g₁ - g₂ = g₁ + (-1 : ℂ) • g₂ := by ext x; simp [sub_eq_add_neg]
  rw [hrew, weilFormZetaFullBilin_add_right hf hg₁ (isCc2Test_smul (-1) hg₂),
      weilFormZetaFullBilin_smul_right (-1) hf hg₂]
  simp [sub_eq_add_neg]

private lemma polarization_weilFormZetaFullBilin {f g : ℝ → ℂ} (hf : IsCc2Test f)
    (hg : IsCc2Test g) :
    4 * weilFormZetaFullBilin f g =
      weilFormZetaFull (f + g) - weilFormZetaFull (f - g) +
        Complex.I * (weilFormZetaFull (f + Complex.I • g) -
          weilFormZetaFull (f - Complex.I • g)) := by
  have hIg : IsCc2Test (Complex.I • g) := isCc2Test_smul Complex.I hg
  rw [← weilFormZetaFullBilin_self (f + g), ← weilFormZetaFullBilin_self (f - g),
      ← weilFormZetaFullBilin_self (f + Complex.I • g),
      ← weilFormZetaFullBilin_self (f - Complex.I • g)]
  rw [weilFormZetaFullBilin_add_left hf hg (isCc2Test_add hf hg),
      weilFormZetaFullBilin_add_right hf hf hg, weilFormZetaFullBilin_add_right hg hf hg,
      weilFormZetaFullBilin_sub_left hf hg (isCc2Test_sub hf hg),
      weilFormZetaFullBilin_sub_right hf hf hg, weilFormZetaFullBilin_sub_right hg hf hg,
      weilFormZetaFullBilin_add_left hf hIg (isCc2Test_add hf hIg),
      weilFormZetaFullBilin_add_right hf hf hIg, weilFormZetaFullBilin_add_right hIg hf hIg,
      weilFormZetaFullBilin_sub_left hf hIg (isCc2Test_sub hf hIg),
      weilFormZetaFullBilin_sub_right hf hf hIg, weilFormZetaFullBilin_sub_right hIg hf hIg,
      weilFormZetaFullBilin_smul_left Complex.I hg hf,
      weilFormZetaFullBilin_smul_left Complex.I hg hIg,
      weilFormZetaFullBilin_smul_right Complex.I hf hg,
      weilFormZetaFullBilin_smul_right Complex.I hg hg]
  have hstarI : star Complex.I = -Complex.I := by simp
  rw [hstarI]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma polarization_weilPhiBilin {f g : ℝ → ℂ} (hf : IsCc2Test f) (hg : IsCc2Test g)
    (s : ℂ) :
    4 * weilPhiBilin f g s =
      weilPhi (f + g) s - weilPhi (f - g) s +
        Complex.I * (weilPhi (f + Complex.I • g) s - weilPhi (f - Complex.I • g) s) := by
  have hIg : IsCc2Test (Complex.I • g) := isCc2Test_smul Complex.I hg
  have hsub_pe : ∀ (u v : ℝ → ℂ) (hu : IsCc2Test u) (hv : IsCc2Test v) (z : ℂ),
      poleEval (u - v) z = poleEval u z - poleEval v z := fun u v hu hv z => by
    have hrew : u - v = u + (-1 : ℂ) • v := by ext x; simp [sub_eq_add_neg]
    rw [hrew, poleEval_add hu (isCc2Test_smul (-1) hv), poleEval_smul]
    ring
  unfold weilPhi weilPhiBilin
  rw [poleEval_add hf hg, poleEval_add hf hg, hsub_pe f g hf hg, hsub_pe f g hf hg,
      poleEval_add hf hIg, poleEval_add hf hIg, hsub_pe f (Complex.I • g) hf hIg,
      hsub_pe f (Complex.I • g) hf hIg, poleEval_smul, poleEval_smul]
  simp only [star_add, star_sub, star_mul, Complex.star_def, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Part 2b Headline Theorem (Unconditional Bilinear/Sesquilinear `C_c^2(ℝ)` Weil Explicit Formula):**
For EVERY pair `f, g` with `IsCc2Test f` and `IsCc2Test g` (ZERO `RiemannHypothesis` assumption),
`weilFormZetaFullBilin f g = ∑' ρ : {z : ℂ // IsNontrivialZero z}, (zeroOrder ρ.1 : ℂ) * weilPhiBilin f g ρ.1`. -/
theorem weilExplicitFormula_bilin_unconditional {f g : ℝ → ℂ} (hf : IsCc2Test f)
    (hg : IsCc2Test g) :
    weilFormZetaFullBilin f g =
      ∑' ρ : {z : ℂ // IsNontrivialZero z}, (zeroOrder ρ.1 : ℂ) * weilPhiBilin f g ρ.1 := by
  have hIg : IsCc2Test (Complex.I • g) := isCc2Test_smul Complex.I hg
  have h1 := isCc2Test_add hf hg
  have h2 := isCc2Test_sub hf hg
  have h3 := isCc2Test_add hf hIg
  have h4 := isCc2Test_sub hf hIg
  have hs1 := summable_strip_zeroOrder_mul_weilPhi h1
  have hs2 := summable_strip_zeroOrder_mul_weilPhi h2
  have hs3 := summable_strip_zeroOrder_mul_weilPhi h3
  have hs4 := summable_strip_zeroOrder_mul_weilPhi h4
  have h4eq :
      4 * weilFormZetaFullBilin f g =
        4 * ∑' ρ : {z : ℂ // IsNontrivialZero z}, (zeroOrder ρ.1 : ℂ) * weilPhiBilin f g ρ.1 := by
    rw [polarization_weilFormZetaFullBilin hf hg,
        weilExplicitFormula_unconditional h1, weilExplicitFormula_unconditional h2,
        weilExplicitFormula_unconditional h3, weilExplicitFormula_unconditional h4,
        ← hs1.tsum_sub hs2, ← hs3.tsum_sub hs4, ← tsum_mul_left,
        ← (hs1.sub hs2).tsum_add ((hs3.sub hs4).mul_left Complex.I),
        ← tsum_mul_left]
    refine tsum_congr fun ρ => ?_
    have hpol := polarization_weilPhiBilin hf hg ρ.1
    linear_combination -(zeroOrder ρ.1 : ℂ) * hpol
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4eq

end UnconditionalExplicitFormula

/-! ### Part 3: Weil's 1952 Converse (`WeilPositivity ↔ RiemannHypothesis`) -/

section WeilCriterion

private lemma isCc2Test_translate {f : ℝ → ℂ} (hf : IsCc2Test f) (t : ℝ) :
    IsCc2Test (fun x : ℝ => f (x - t)) := by
  refine ⟨hf.1.comp (contDiff_id.sub contDiff_const), ?_⟩
  rcases hf.2.isCompact.isBounded.subset_closedBall (0 : ℝ) with ⟨R, hR⟩
  let L : ℝ := max R 0 + |t| + 1
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -L) (b := L)) ?_
  intro x hx
  rw [Function.mem_support] at hx
  have hxt : x - t ∈ tsupport f := subset_tsupport f hx
  have habs : |x - t| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hxt
  have hx_le : |x| ≤ L := by
    calc
      |x| = |(x - t) + t| := by ring_nf
      _ ≤ |x - t| + |t| := abs_add_le _ _
      _ ≤ R + |t| := by linarith
      _ ≤ L := by dsimp only [L]; linarith [le_max_left R 0]
  exact abs_le.mp hx_le

private lemma poleEval_translate (f : ℝ → ℂ) (t : ℝ) (s : ℂ) :
    poleEval (fun x : ℝ => f (x - t)) s = Complex.exp (s * (t : ℂ)) * poleEval f s := by
  unfold poleEval
  rw [← integral_add_right_eq_self (fun u : ℝ => f (u - t) * Complex.exp (s * (u : ℂ))) t]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  have hsub : u + t - t = u := by ring
  rw [hsub]
  have hexp : Complex.exp (s * ((u + t : ℝ) : ℂ)) =
      Complex.exp (s * (t : ℂ)) * Complex.exp (s * (u : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

private lemma weilPhi_translate (f : ℝ → ℂ) (t : ℝ) (s : ℂ) :
    weilPhi (fun x : ℝ => f (x - t)) s = weilPhi f s := by
  unfold weilPhi
  rw [poleEval_translate, poleEval_translate, star_mul, Complex.star_def, ← Complex.exp_conj]
  have hconj : (starRingEnd ℂ) (((starRingEnd ℂ) s - 1 / 2) * (t : ℂ)) = (s - 1 / 2) * (t : ℂ) := by
    simp only [map_mul, map_sub, map_div₀, map_one, map_ofNat, Complex.conj_conj,
      Complex.conj_ofReal]
  rw [hconj]
  have hexp : Complex.exp ((1 / 2 - s) * (t : ℂ)) * Complex.exp ((s - 1 / 2) * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have h0 : (1 / 2 - s) * (t : ℂ) + (s - 1 / 2) * (t : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  calc
    Complex.exp ((1 / 2 - s) * (t : ℂ)) * poleEval f (1 / 2 - s) *
        ((starRingEnd ℂ) (poleEval f ((starRingEnd ℂ) s - 1 / 2)) *
          Complex.exp ((s - 1 / 2) * (t : ℂ)))
      = (Complex.exp ((1 / 2 - s) * (t : ℂ)) * Complex.exp ((s - 1 / 2) * (t : ℂ))) *
          (poleEval f (1 / 2 - s) * (starRingEnd ℂ) (poleEval f ((starRingEnd ℂ) s - 1 / 2))) := by
        ring
    _ = poleEval f (1 / 2 - s) * (starRingEnd ℂ) (poleEval f ((starRingEnd ℂ) s - 1 / 2)) := by
        rw [hexp, one_mul]

private lemma weilPhiBilin_translate_left (f g : ℝ → ℂ) (t : ℝ) (s : ℂ) :
    weilPhiBilin (fun x : ℝ => f (x - t)) g s =
      Complex.exp ((1 / 2 - s) * (t : ℂ)) * weilPhiBilin f g s := by
  unfold weilPhiBilin
  rw [poleEval_translate, mul_assoc]

/-- Translation invariance of `weilFormZetaFull` for every `IsCc2Test f`. -/
private lemma weilFormZetaFull_translate {f : ℝ → ℂ} (hf : IsCc2Test f) (t : ℝ) :
    weilFormZetaFull (fun x : ℝ => f (x - t)) = weilFormZetaFull f := by
  rw [weilExplicitFormula_unconditional (isCc2Test_translate hf t),
      weilExplicitFormula_unconditional hf]
  refine tsum_congr fun ρ => ?_
  rw [weilPhi_translate]

/-- Cauchy–Schwarz inequality for `weilFormZetaFullBilin` under Weil positivity. -/
private lemma norm_sq_weilFormZetaFullBilin_le
    (hPos : ∀ h : ℝ → ℂ, IsCc2Test h → 0 ≤ (weilFormZetaFull h).re)
    {f g : ℝ → ℂ} (hf : IsCc2Test f) (hg : IsCc2Test g) :
    ‖weilFormZetaFullBilin f g‖ ^ 2 ≤ (weilFormZetaFull f).re * (weilFormZetaFull g).re := by
  set a : ℝ := (weilFormZetaFull f).re
  set d : ℝ := (weilFormZetaFull g).re
  set z : ℂ := weilFormZetaFullBilin f g
  have ha : 0 ≤ a := hPos f hf
  have hd : 0 ≤ d := hPos g hg
  by_cases hz : z = 0
  · rw [hz, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg ha hd
  have hznorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hquad : ∀ r : ℝ, 0 ≤ a + 2 * r * ‖z‖ + r ^ 2 * d := by
    intro r
    let u : ℂ := z / (‖z‖ : ℂ)
    let c : ℂ := (r : ℂ) * u
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hznorm_pos,
        div_self hznorm_pos.ne']
    have hcu_mul : star c * z = ((r * ‖z‖ : ℝ) : ℂ) := by
      dsimp only [c, u]
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, map_div₀, Complex.conj_ofReal]
      have hcz : (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hznorm_pos.ne'
      calc
        ((starRingEnd ℂ) z / (‖z‖ : ℂ)) * (r : ℂ) * z
          = (r : ℂ) * (((starRingEnd ℂ) z * z) / (‖z‖ : ℂ)) := by ring
        _ = (r : ℂ) * (((‖z‖ ^ 2 : ℝ) : ℂ) / (‖z‖ : ℂ)) := by rw [hcz]
        _ = ((r * ‖z‖ : ℝ) : ℂ) := by push_cast; field_simp [hne]
    have hcc : c * star c = ((r ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hc_norm : ‖c‖ = |r| := by
        dsimp only [c]
        rw [norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [hc_norm, sq_abs]
    have hW_expand :
        weilFormZetaFull (f + c • g) =
          weilFormZetaFull f + star c * z + c * star z + (c * star c) * weilFormZetaFull g := by
      have hcg : IsCc2Test (c • g) := isCc2Test_smul c hg
      rw [← weilFormZetaFullBilin_self (f + c • g),
          weilFormZetaFullBilin_add_left hf hcg (isCc2Test_add hf hcg),
          weilFormZetaFullBilin_add_right hf hf hcg,
          weilFormZetaFullBilin_add_right hcg hf hcg,
          weilFormZetaFullBilin_smul_right c hf hg,
          weilFormZetaFullBilin_smul_left c hg hf,
          weilFormZetaFullBilin_smul_left c hg hcg,
          weilFormZetaFullBilin_smul_right c hg hg,
          weilFormZetaFullBilin_self f, weilFormZetaFullBilin_self g,
          ← weilFormZetaFullBilin_conj_symm f g]
      dsimp only [z]
      ring
    have hre_nonneg := hPos (f + c • g) (isCc2Test_add hf (isCc2Test_smul c hg))
    rw [hW_expand] at hre_nonneg
    have hterm2 : (star c * z).re = r * ‖z‖ := by rw [hcu_mul, Complex.ofReal_re]
    have hterm3 : (c * star z).re = r * ‖z‖ := by
      have hconj : c * star z = star (star c * z) := by rw [star_mul, star_star, mul_comm]
      rw [hconj, hcu_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_re]
    have hterm4 : ((c * star c) * weilFormZetaFull g).re = r ^ 2 * d := by
      rw [hcc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp only [Complex.add_re] at hre_nonneg
    linarith [hterm2, hterm3, hterm4]
  rcases eq_or_lt_of_le hd with hd0 | hd_pos
  · exfalso
    have hbad := hquad (-(a + 1) / (2 * ‖z‖))
    rw [← hd0, mul_zero, add_zero] at hbad
    have hsimp : 2 * (-(a + 1) / (2 * ‖z‖)) * ‖z‖ = -(a + 1) := by
      field_simp [hznorm_pos.ne']
    linarith
  · have hmin := hquad (-‖z‖ / d)
    have hsimp : a + 2 * (-‖z‖ / d) * ‖z‖ + (-‖z‖ / d) ^ 2 * d = a - ‖z‖ ^ 2 / d := by
      field_simp [hd_pos.ne']
      ring
    rw [hsimp] at hmin
    have hle : ‖z‖ ^ 2 / d ≤ a := by linarith
    exact (div_le_iff₀ hd_pos).mp hle

/-- Strict positivity of `∫ u, bump3532 u * Real.exp (α * u)` for every real `α`. -/
private lemma integral_bump3532_mul_exp_pos (α : ℝ) :
    0 < ∫ u : ℝ, bump3532 u * Real.exp (α * u) := by
  have hint_b : Integrable bump3532 :=
    bump3532_contDiff.continuous.integrable_of_hasCompactSupport bump3532_hasCompactSupport
  have hint_be : Integrable (fun u : ℝ => bump3532 u * Real.exp (α * u)) :=
    (bump3532_contDiff.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
      bump3532_hasCompactSupport.mul_right
  have hle : (∫ u : ℝ, Real.exp (-|α|) * bump3532 u) ≤ ∫ u : ℝ, bump3532 u * Real.exp (α * u) := by
    refine integral_mono (hint_b.const_mul _) hint_be fun u => ?_
    by_cases hu : |u| ≤ 1
    · have hαu : -|α| ≤ α * u := by
        have h1 : |α * u| ≤ |α| := by
          rw [abs_mul]
          calc |α| * |u| ≤ |α| * 1 := mul_le_mul_of_nonneg_left hu (abs_nonneg α)
            _ = |α| := mul_one _
        exact (abs_le.mp h1).1
      rw [mul_comm (Real.exp (-|α|))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hαu) (bump3532_nonneg u)
    · have h0 : bump3532 u = 0 := bump3532_eq_zero_of_gt_one (lt_of_not_ge hu)
      simp [h0]
  rw [integral_const_mul, integral_bump3532, mul_one] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- The modulated even `bump3532` test function `b_γ(x) = bump3532 x * exp (i γ x)` satisfies
`IsCc2Test` and has strictly nonzero `weilPhi` at any `ρ` with `ρ.im = γ`. -/
private lemma modulated_bump_isCc2Test (γ : ℝ) :
    IsCc2Test (fun x : ℝ => ((bump3532 x : ℝ) : ℂ) * Complex.exp ((γ : ℂ) * (x : ℂ) * Complex.I)) := by
  refine ⟨?_, ?_⟩
  · have h1 : ContDiff ℝ 2 (fun x : ℝ => ((bump3532 x : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp bump3532_contDiff
    have h2 : ContDiff ℝ 2 (fun x : ℝ => Complex.exp ((γ : ℂ) * (x : ℂ) * Complex.I)) := by
      have hlin : ContDiff ℝ 2 (fun x : ℝ => (γ : ℂ) * (x : ℂ) * Complex.I) :=
        (contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const
      exact Complex.contDiff_exp.comp hlin
    exact h1.mul h2
  · exact (bump3532_hasCompactSupport.comp_left Complex.ofReal_zero).mul_right

private lemma weilPhi_modulated_bump_ne_zero (ρ : ℂ) :
    weilPhi (fun x : ℝ => ((bump3532 x : ℝ) : ℂ) *
      Complex.exp ((ρ.im : ℂ) * (x : ℂ) * Complex.I)) ρ ≠ 0 := by
  let b : ℝ → ℂ := fun x =>
    ((bump3532 x : ℝ) : ℂ) * Complex.exp ((ρ.im : ℂ) * (x : ℂ) * Complex.I)
  have hpe1 : poleEval b (1 / 2 - ρ) =
      (((∫ u : ℝ, bump3532 u * Real.exp ((1 / 2 - ρ.re) * u) : ℝ) : ℂ)) := by
    unfold poleEval
    trans (∫ u : ℝ, ((bump3532 u * Real.exp ((1 / 2 - ρ.re) * u) : ℝ) : ℂ))
    · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only [b]
      rw [mul_assoc, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_exp]
      congr 2
      apply Complex.ext <;> simp
    · exact integral_ofReal
  have hpe2 : poleEval b (star ρ - 1 / 2) =
      (((∫ u : ℝ, bump3532 u * Real.exp ((ρ.re - 1 / 2) * u) : ℝ) : ℂ)) := by
    unfold poleEval
    trans (∫ u : ℝ, ((bump3532 u * Real.exp ((ρ.re - 1 / 2) * u) : ℝ) : ℂ))
    · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only [b]
      rw [mul_assoc, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_exp]
      congr 2
      apply Complex.ext <;> simp
    · exact integral_ofReal
  unfold weilPhi
  rw [hpe1, hpe2]
  have h1 : (∫ u : ℝ, bump3532 u * Real.exp ((1 / 2 - ρ.re) * u)) ≠ 0 :=
    (integral_bump3532_mul_exp_pos (1 / 2 - ρ.re)).ne'
  have h2 : (∫ u : ℝ, bump3532 u * Real.exp ((ρ.re - 1 / 2) * u)) ≠ 0 :=
    (integral_bump3532_mul_exp_pos (ρ.re - 1 / 2)).ne'
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr h1) ?_
  rw [Complex.star_def, Complex.conj_ofReal]
  exact Complex.ofReal_ne_zero.mpr h2

/-- Elementary Laplace integral `∫ t in Ioi 0, exp (-z * t) = 1 / z` for `0 < z.re`. -/
private lemma setIntegral_Ioi_cexp_neg_mul {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) = 1 / z := by
  have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  let F : ℝ → ℂ := fun t => -Complex.exp (-z * (t : ℂ)) / z
  have hF_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt F (Complex.exp (-z * (t : ℂ))) t := by
    intro t _
    have hlin : HasDerivAt (fun x : ℝ => -z * (x : ℂ)) (-z) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
    have hexp : HasDerivAt (fun x : ℝ => Complex.exp (-z * (x : ℂ)))
        (Complex.exp (-z * (t : ℂ)) * (-z)) t := hlin.cexp
    have hdiv := (hexp.neg).div_const z
    exact hdiv.congr_deriv (by field_simp [hz0])
  have hF_cont : ContinuousWithinAt F (Set.Ici 0) 0 := by
    have hcont : Continuous F := by fun_prop
    exact hcont.continuousWithinAt
  have hint : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) := by
    refine (exp_neg_integrableOn_Ioi 0 hz).mono'
      (by fun_prop : Continuous fun t : ℝ => Complex.exp (-z * (t : ℂ))).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t _ => ?_)
    rw [Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
    rw [hre]
  have htend : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun t : ℝ => Real.exp (-z.re * t) / ‖z‖) ?_ ?_
    · intro t
      dsimp only [F]
      rw [norm_div, norm_neg, Complex.norm_exp]
      have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
      rw [hre]
    · have h1 : Tendsto (fun t : ℝ => -z.re * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hz) tendsto_id
      have h2 : Tendsto (fun t : ℝ => Real.exp (-z.re * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp h1
      simpa using h2.div_const ‖z‖
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv hint htend
  rw [hval]
  dsimp only [F]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_sub, neg_div, neg_neg]

/-- Elementary real Laplace integral `∫ t in Ioi 0, exp (-α * t) = 1 / α` for `0 < α`. -/
private lemma setIntegral_Ioi_rexp_neg_mul {α : ℝ} (hα : 0 < α) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) = 1 / α := by
  have h := congrArg Complex.re (setIntegral_Ioi_cexp_neg_mul (z := (α : ℂ)) (by simpa using hα))
  have hLHS : (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(α : ℂ) * (t : ℂ))).re =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) := by
    have heq : (fun t : ℝ => Complex.exp (-(α : ℂ) * (t : ℂ))) =
        fun t : ℝ => ((Real.exp (-α * t) : ℝ) : ℂ) := by
      ext t
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    have hof : (∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-α * t) : ℝ) : ℂ)) =
        (((∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) : ℝ) : ℂ)) := integral_ofReal
    rw [heq, hof, Complex.ofReal_re]
  rw [hLHS] at h
  rw [h]
  have hdiv : ((1 : ℂ) / (α : ℂ)) = (((1 / α : ℝ) : ℂ)) := by push_cast; rfl
  rw [hdiv, Complex.ofReal_re]

/-- **Part 3a Headline Theorem (Weil's 1952 Converse: `WeilPositivity → RiemannHypothesis`):**
If `(weilFormZetaFull f).re ≥ 0` for every `f ∈ C_c^2(ℝ, ℂ)`, then `RiemannHypothesis` holds. -/
theorem riemannHypothesis_of_weilPositivity
    (hPos : ∀ f : ℝ → ℂ, IsCc2Test f → 0 ≤ (weilFormZetaFull f).re) :
    RiemannHypothesis := by
  classical
  intro s hζ htriv _
  -- First show `s` is a nontrivial zero in the open critical strip `0 < Re s < 1`.
  have hs_nt : IsNontrivialZero s := by
    have hs_lt : s.re < 1 := by
      by_contra h
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hζ
    have hs_ne0 : s ≠ 0 := by
      intro h0; rw [h0, riemannZeta_zero] at hζ; norm_num at hζ
    have hs_pos : 0 < s.re := by
      by_contra hle
      have hre : 1 ≤ (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith [not_lt.mp hle]
      have h1s_ne0 : 1 - s ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp only [Complex.zero_re] at this; linarith
      have hζ1 : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hre
      rw [riemannZeta_def_of_ne_zero h1s_ne0] at hζ1
      have hΛ1 : completedRiemannZeta (1 - s) ≠ 0 :=
        left_ne_zero_of_mul (by simpa [div_eq_mul_inv] using hζ1)
      have hΛ : completedRiemannZeta s ≠ 0 := by rwa [completedRiemannZeta_one_sub] at hΛ1
      rw [riemannZeta_def_of_ne_zero hs_ne0] at hζ
      have hΓℝ : s.Gammaℝ = 0 := (div_eq_zero_iff.mp hζ).resolve_left hΛ
      rw [Complex.Gammaℝ_def] at hΓℝ
      have hpi : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]
        intro h; exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp h.1)
      have hΓ : Complex.Gamma (s / 2) = 0 := (mul_eq_zero.mp hΓℝ).resolve_left hpi
      rcases (Complex.Gamma_eq_zero_iff (s / 2)).mp hΓ with ⟨m, hm⟩
      have hsm : s = -2 * (m : ℂ) := by
        have := congrArg (fun z : ℂ => 2 * z) hm; ring_nf at this ⊢; simpa using this
      cases m with
      | zero => simp at hsm; exact hs_ne0 hsm
      | succ n => exact htriv ⟨n, by push_cast at hsm ⊢; exact hsm⟩
    exact ⟨hζ, hs_pos, hs_lt⟩
  -- Prove `s.re = 1 / 2` by contradiction.
  by_contra hne_half
  -- Step 1: Obtain a nontrivial zero `ρ₀` with `ρ₀.re < 1 / 2`.
  have hex_lt : ∃ ρ₀ : ℂ, IsNontrivialZero ρ₀ ∧ ρ₀.re < 1 / 2 := by
    rcases lt_or_gt_of_ne hne_half with hlt | hgt
    · exact ⟨s, hs_nt, hlt⟩
    · refine ⟨1 - s, isNontrivialZero_one_sub_iff.mpr hs_nt, ?_⟩
      simp only [Complex.sub_re, Complex.one_re]
      linarith
  obtain ⟨ρ₀, hρ₀_nt, hρ₀_lt⟩ := hex_lt
  -- Step 2: Among the finitely many nontrivial zeros on the horizontal line `Im ρ = ρ₀.im`,
  -- choose `ρs` minimizing `ρ.re` (maximizing `(1 / 2 - ρ).re`).
  have hline_fin : ({ρ : ℂ | IsNontrivialZero ρ ∧ ρ.im = ρ₀.im}).Finite :=
    (finite_nontrivialZeros_im_le |ρ₀.im|).subset fun ρ hρ => ⟨hρ.1, by rw [hρ.2]⟩
  let F_line : Finset ℂ := hline_fin.toFinset
  have hF_line_ne : F_line.Nonempty := ⟨ρ₀, hline_fin.mem_toFinset.mpr ⟨hρ₀_nt, rfl⟩⟩
  obtain ⟨ρs, hρs_mem, hρs_min⟩ := F_line.exists_min_image Complex.re hF_line_ne
  have hρs_nt : IsNontrivialZero ρs := (hline_fin.mem_toFinset.mp hρs_mem).1
  have hρs_im : ρs.im = ρ₀.im := (hline_fin.mem_toFinset.mp hρs_mem).2
  have hρs_re_le : ρs.re ≤ ρ₀.re := hρs_min ρ₀ (hline_fin.mem_toFinset.mpr ⟨hρ₀_nt, rfl⟩)
  have hρs_lt : ρs.re < 1 / 2 := lt_of_le_of_lt hρs_re_le hρ₀_lt
  set w₀ : ℂ := 1 / 2 - ρs
  have hw₀_re_pos : 0 < w₀.re := by simp [w₀]; linarith
  have hw₀_re_lt : w₀.re < 1 / 2 := by simp [w₀]; linarith [hρs_nt.2.1]
  have hw₀_im : w₀.im = -ρs.im := by simp [w₀]
  -- Step 3: Build the modulated bump `b`, translated family `T t`, and bounded correlation `K t`.
  let b : ℝ → ℂ := fun x =>
    ((bump3532 x : ℝ) : ℂ) * Complex.exp ((ρs.im : ℂ) * (x : ℂ) * Complex.I)
  have hb : IsCc2Test b := modulated_bump_isCc2Test ρs.im
  let T : ℝ → ℝ → ℂ := fun t x => b (x - t)
  have hT : ∀ t : ℝ, IsCc2Test (T t) := fun t => isCc2Test_translate hb t
  let K : ℝ → ℂ := fun t => weilFormZetaFullBilin (T t) b
  let M : ℝ := (weilFormZetaFull b).re
  have hM_nonneg : 0 ≤ M := hPos b hb
  have hK_bound : ∀ t : ℝ, ‖K t‖ ≤ M := by
    intro t
    have hcs := norm_sq_weilFormZetaFullBilin_le hPos (hT t) hb
    rw [weilFormZetaFull_translate hb t] at hcs
    have hsq : ‖K t‖ ^ 2 ≤ M ^ 2 := by simpa only [K, M, sq] using hcs
    exact le_of_sq_le_sq hsq hM_nonneg
  let a : {z : ℂ // IsNontrivialZero z} → ℂ := fun ρ => (zeroOrder ρ.1 : ℂ) * weilPhi b ρ.1
  have ha_summ : Summable (fun ρ : {z : ℂ // IsNontrivialZero z} => ‖a ρ‖) := by
    obtain ⟨C_Φ, hCΦ, hΦ_bound⟩ := exists_weilPhi_strip_bound hb 2
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ρ => ?_)
      (summable_strip_zeroOrder_div_one_add_im_sq.mul_left C_Φ)
    have hre : |ρ.1.re| ≤ (2 : ℝ) := by
      rw [abs_of_pos ρ.2.2.1]; linarith [ρ.2.2.2]
    have hpos : (0 : ℝ) < 1 + ρ.1.im ^ 2 := by positivity
    have hφ1 : ‖weilPhi b ρ.1‖ ≤ C_Φ / (1 + ρ.1.im ^ 2) :=
      (hΦ_bound ρ.1 hre).trans
        (div_le_div_of_nonneg_left hCΦ hpos (by nlinarith [sq_nonneg ρ.1.im]))
    dsimp only [a]
    rw [norm_mul, Complex.norm_natCast]
    calc
      (zeroOrder ρ.1 : ℝ) * ‖weilPhi b ρ.1‖
        ≤ (zeroOrder ρ.1 : ℝ) * (C_Φ / (1 + ρ.1.im ^ 2)) :=
          mul_le_mul_of_nonneg_left hφ1 (Nat.cast_nonneg _)
      _ = C_Φ * ((zeroOrder ρ.1 : ℝ) / (1 + ρ.1.im ^ 2)) := by ring
  have hK_eq : ∀ t : ℝ,
      K t = ∑' ρ : {z : ℂ // IsNontrivialZero z}, a ρ * Complex.exp ((1 / 2 - ρ.1) * (t : ℂ)) := by
    intro t
    dsimp only [K, T]
    rw [weilExplicitFormula_bilin_unconditional (hT t) hb]
    refine tsum_congr fun ρ => ?_
    rw [weilPhiBilin_translate_left b b t ρ.1, weilPhiBilin_self]
    dsimp only [a]
    ring
  have hK_cont : Continuous K := by
    rw [continuous_iff_continuousAt]
    intro t₀
    let Rrad : ℝ := |t₀| + 1
    have hmem : Set.Icc (-Rrad) Rrad ∈ 𝓝 t₀ :=
      Icc_mem_nhds (by dsimp only [Rrad]; linarith [neg_abs_le t₀])
        (by dsimp only [Rrad]; linarith [le_abs_self t₀])
    have hunif : TendstoUniformlyOn
        (fun F : Finset {z : ℂ // IsNontrivialZero z} =>
          fun t : ℝ => ∑ ρ ∈ F, a ρ * Complex.exp ((1 / 2 - ρ.1) * (t : ℂ)))
        K atTop (Set.Icc (-Rrad) Rrad) := by
      have htu := tendstoUniformlyOn_tsum (s := Set.Icc (-Rrad) Rrad)
        (u := fun ρ : {z : ℂ // IsNontrivialZero z} => ‖a ρ‖ * Real.exp (Rrad / 2))
        (f := fun ρ (t : ℝ) => a ρ * Complex.exp ((1 / 2 - ρ.1) * (t : ℂ)))
        (ha_summ.mul_right _) (by
          intro ρ t ht
          rw [norm_mul, Complex.norm_exp]
          have hre : ((1 / 2 - ρ.1) * (t : ℂ)).re ≤ Rrad / 2 := by
            have h1 : ((1 / 2 - ρ.1) * (t : ℂ)).re = (1 / 2 - ρ.1.re) * t := by simp
            rw [h1]
            have habs1 : |1 / 2 - ρ.1.re| ≤ 1 / 2 := abs_le.mpr
              ⟨by linarith [ρ.2.2.2], by linarith [ρ.2.2.1]⟩
            have habs2 : |t| ≤ Rrad := abs_le.mpr ht
            calc
              (1 / 2 - ρ.1.re) * t ≤ |(1 / 2 - ρ.1.re) * t| := le_abs_self _
              _ = |1 / 2 - ρ.1.re| * |t| := abs_mul _ _
              _ ≤ (1 / 2) * Rrad := mul_le_mul habs1 habs2 (abs_nonneg _) (by norm_num)
              _ = Rrad / 2 := by ring
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg _))
      exact htu.congr_right fun t _ => (hK_eq t).symm
    have hcontOn : ContinuousOn K (Set.Icc (-Rrad) Rrad) := by
      refine hunif.continuousOn (Frequently.of_forall fun F => ?_)
      induction F using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert ρ F' hρ ih =>
        have hterm : ContinuousOn (fun t : ℝ => a ρ * Complex.exp ((1 / 2 - ρ.1) * (t : ℂ)))
            (Set.Icc (-Rrad) Rrad) :=
          (continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))).continuousOn
        have hadd : ContinuousOn
            (fun t : ℝ => a ρ * Complex.exp ((1 / 2 - ρ.1) * (t : ℂ)) +
              ∑ x ∈ F', a x * Complex.exp ((1 / 2 - x.1) * (t : ℂ))) (Set.Icc (-Rrad) Rrad) :=
          hterm.add ih
        simpa only [Finset.sum_insert hρ] using hadd
    exact hcontOn.continuousAt hmem
  -- Step 4: One-sided Laplace transform `L w = ∫ t in Ioi 0, K t * exp (-w * t)` is holomorphic
  -- on the open right half-plane `{w | 0 < w.re}`.
  let L : ℂ → ℂ := fun w => ∫ t in Set.Ioi (0 : ℝ), K t * Complex.exp (-w * (t : ℂ))
  have hL_diff : DifferentiableOn ℂ L {w : ℂ | 0 < w.re} := by
    intro w hw
    have hw_pos : 0 < w.re := hw
    let r : ℝ := w.re / 2
    have hr_pos : 0 < r := half_pos hw_pos
    let F : ℂ → ℝ → ℂ := fun z t => K t * Complex.exp (-z * (t : ℂ))
    let F' : ℂ → ℝ → ℂ := fun z t => K t * (-(t : ℂ)) * Complex.exp (-z * (t : ℂ))
    let bound : ℝ → ℝ := fun t => M * t * Real.exp (-r * t)
    have hF_meas : ∀ᶠ z in 𝓝 w, AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi 0)) :=
      Eventually.of_forall fun z => (hK_cont.mul (by fun_prop)).aestronglyMeasurable
    have hF_int : Integrable (F w) (volume.restrict (Set.Ioi 0)) := by
      refine ((exp_neg_integrableOn_Ioi 0 hw_pos).const_mul M).mono'
        (hK_cont.mul (by fun_prop)).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t _ => ?_)
      dsimp only [F]
      rw [norm_mul, Complex.norm_exp]
      have hre : (-w * (t : ℂ)).re = -w.re * t := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_right (hK_bound t) (Real.exp_pos _).le
    have hF'_meas : AEStronglyMeasurable (F' w) (volume.restrict (Set.Ioi 0)) :=
      ((hK_cont.mul Complex.continuous_ofReal.neg).mul (by fun_prop)).aestronglyMeasurable
    have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) := by
      have hr2_pos : 0 < r / 2 := half_pos hr_pos
      refine ((exp_neg_integrableOn_Ioi 0 hr2_pos).const_mul (M * (2 / r))).mono'
        (by fun_prop : Continuous bound).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht_pos : 0 < t := ht
      dsimp only [bound]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hexp_ge : r * t / 2 ≤ Real.exp (r * t / 2) := by
        linarith [Real.add_one_le_exp (r * t / 2)]
      have ht_le : t * Real.exp (-r * t) ≤ (2 / r) * Real.exp (-(r / 2) * t) := by
        have hmul : (r / 2) * t * Real.exp (-r * t) ≤
            Real.exp (r * t / 2) * Real.exp (-r * t) := by
          have : (r / 2) * t = r * t / 2 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos _).le
        rw [← Real.exp_add] at hmul
        have harg : r * t / 2 + -r * t = -(r / 2) * t := by ring
        rw [harg] at hmul
        have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 2 / r)
        have hlhs : 2 / r * (r / 2 * t * Real.exp (-r * t)) = t * Real.exp (-r * t) := by
          field_simp [hr_pos.ne']
        linarith
      calc
        M * t * Real.exp (-r * t) = M * (t * Real.exp (-r * t)) := by ring
        _ ≤ M * ((2 / r) * Real.exp (-(r / 2) * t)) := mul_le_mul_of_nonneg_left ht_le hM_nonneg
        _ = M * (2 / r) * Real.exp (-(r / 2) * t) := by ring
    have hle : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ∀ z ∈ ball w r, ‖F' z t‖ ≤ bound t := by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht z hz => ?_)
      have ht_pos : 0 < t := ht
      have hz_re : r ≤ z.re := by
        have hdist : ‖z - w‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have habs : |z.re - w.re| < r :=
          lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (z - w)) hdist
        have hlo := (abs_lt.mp habs).1
        dsimp only [r] at *
        linarith
      dsimp only [F', bound]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos,
        Complex.norm_exp]
      have hre : (-z * (t : ℂ)).re ≤ -r * t := by
        have : (-z * (t : ℂ)).re = -z.re * t := by simp
        rw [this]
        nlinarith
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hK_bound t) ht_pos.le)
        (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (by positivity)
    have hderiv : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
        ∀ z ∈ ball w r, HasDerivAt (fun ζ => F ζ t) (F' z t) z := by
      refine Eventually.of_forall fun t z _ => ?_
      have hlin : HasDerivAt (fun ζ : ℂ => -ζ * (t : ℂ)) (-(t : ℂ)) z := by
        simpa using (hasDerivAt_id z).neg.mul_const (t : ℂ)
      have hexp := hlin.cexp
      have hfull := hexp.const_mul (K t)
      convert hfull using 1
      dsimp only [F']
      ring
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (ball_mem_nhds w hr_pos) hF_meas hF_int hF'_meas hle hbound_int hderiv
    exact hmain.2.differentiableAt.differentiableWithinAt
  -- Step 5: For `1 < w.re`, Fubini matches `L w` with the meromorphic zero series `R w`.
  have : Countable {z : ℂ // IsNontrivialZero z} := countable_nontrivialZeros
  have hL_eq_R : ∀ w : ℂ, 1 < w.re →
      L w = ∑' ρ : {z : ℂ // IsNontrivialZero z}, a ρ / (w - (1 / 2 - ρ.1)) := by
    intro w hw
    let G : {z : ℂ // IsNontrivialZero z} → ℝ → ℂ := fun ρ t =>
      a ρ * Complex.exp (-(w - (1 / 2 - ρ.1)) * (t : ℂ))
    have hα_ge : ∀ ρ : {z : ℂ // IsNontrivialZero z}, (1 / 2 : ℝ) < (w - (1 / 2 - ρ.1)).re := by
      intro ρ
      have hre : (w - (1 / 2 - ρ.1)).re = w.re - 1 / 2 + ρ.1.re := by simp; ring
      rw [hre]
      linarith [ρ.2.2.1]
    have hG_int : ∀ ρ, Integrable (G ρ) (volume.restrict (Set.Ioi 0)) := fun ρ => by
      have hα : 0 < (w - (1 / 2 - ρ.1)).re := lt_trans (by norm_num) (hα_ge ρ)
      refine ((exp_neg_integrableOn_Ioi 0 hα).const_mul ‖a ρ‖).mono'
        (by fun_prop : Continuous (G ρ)).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t _ => ?_)
      dsimp only [G]
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(w - (1 / 2 - ρ.1)) * (t : ℂ)).re = -(w - (1 / 2 - ρ.1)).re * t := by simp
      rw [hre]
    have hG_norm_sum : Summable (fun ρ => ∫ t in Set.Ioi (0 : ℝ), ‖G ρ t‖) := by
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun ρ => ?_) (ha_summ.mul_left 2)
      have hα : (1 / 2 : ℝ) < (w - (1 / 2 - ρ.1)).re := hα_ge ρ
      have heq : (fun t : ℝ => ‖G ρ t‖) = fun t : ℝ =>
          ‖a ρ‖ * Real.exp (-(w - (1 / 2 - ρ.1)).re * t) := by
        ext t
        dsimp only [G]
        rw [norm_mul, Complex.norm_exp]
        have hre : (-(w - (1 / 2 - ρ.1)) * (t : ℂ)).re = -(w - (1 / 2 - ρ.1)).re * t := by simp
        rw [hre]
      rw [heq, integral_const_mul, setIntegral_Ioi_rexp_neg_mul (lt_trans (by norm_num) hα)]
      have hinv : 1 / (w - (1 / 2 - ρ.1)).re ≤ 2 := by
        rw [div_le_iff₀ (lt_trans (by norm_num) hα)]
        linarith
      calc
        ‖a ρ‖ * (1 / (w - (1 / 2 - ρ.1)).re) ≤ ‖a ρ‖ * 2 :=
          mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
        _ = 2 * ‖a ρ‖ := by ring
    have hpt : (fun t : ℝ => K t * Complex.exp (-w * (t : ℂ))) = fun t : ℝ => ∑' ρ, G ρ t := by
      ext t
      rw [hK_eq t, ← tsum_mul_right]
      refine tsum_congr fun ρ => ?_
      dsimp only [G]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      ring
    dsimp only [L]
    rw [hpt, ← integral_tsum_of_summable_integral_norm hG_int hG_norm_sum]
    refine tsum_congr fun ρ => ?_
    dsimp only [G]
    rw [integral_const_mul, setIntegral_Ioi_cexp_neg_mul (lt_trans (by norm_num) (hα_ge ρ)),
      mul_one_div]
  -- Step 6: Construct the unpunctured convex open half-strip `U` around `w₀` uniformly separated
  -- from all other poles `1 / 2 - ρ` (`ρ ≠ ρs`).
  have hother_fin : ({ρ : ℂ | IsNontrivialZero ρ ∧ |ρ.im - ρs.im| ≤ 1 ∧ ρ ≠ ρs}).Finite := by
    refine (finite_nontrivialZeros_im_le (|ρs.im| + 1)).subset fun ρ hρ => ⟨hρ.1, ?_⟩
    have h1 := abs_sub_abs_le_abs_sub ρ.im ρs.im
    linarith [hρ.2.1]
  let F_other : Finset ℂ := hother_fin.toFinset
  let S_im : Finset ℝ :=
    (F_other.filter (fun ρ => ρ.im ≠ ρs.im)).image (fun ρ => |ρ.im - ρs.im|) ∪ {1 / 2}
  have hS_im_ne : S_im.Nonempty := ⟨1 / 2, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  let ε_im : ℝ := S_im.min' hS_im_ne
  have hε_im_pos : 0 < ε_im := by
    dsimp only [ε_im]
    have hmem := Finset.min'_mem S_im hS_im_ne
    rcases Finset.mem_union.mp hmem with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨ρ, hρ, hval⟩
      rw [← hval]
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hρ).2)
    · rw [Finset.mem_singleton.mp h2]; norm_num
  have hε_im_le_half : ε_im ≤ 1 / 2 :=
    Finset.min'_le S_im (1 / 2) (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  let S_re : Finset ℝ :=
    (F_other.filter (fun ρ => ρ.im = ρs.im)).image (fun ρ => ρ.re - ρs.re) ∪ {w₀.re}
  have hS_re_ne : S_re.Nonempty := ⟨w₀.re, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  let ε_re : ℝ := S_re.min' hS_re_ne
  have hε_re_pos : 0 < ε_re := by
    dsimp only [ε_re]
    have hmem := Finset.min'_mem S_re hS_re_ne
    rcases Finset.mem_union.mp hmem with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨ρ, hρ, hval⟩
      rw [← hval]
      have hflt := Finset.mem_filter.mp hρ
      have hoth := hother_fin.mem_toFinset.mp hflt.1
      have hle : ρs.re ≤ ρ.re := hρs_min ρ (hline_fin.mem_toFinset.mpr ⟨hoth.1, hflt.2.trans hρs_im⟩)
      have hne_re : ρ.re ≠ ρs.re := fun hre => hoth.2.2 (Complex.ext hre hflt.2)
      exact sub_pos.mpr (lt_of_le_of_ne hle hne_re.symm)
    · rw [Finset.mem_singleton.mp h2]; exact hw₀_re_pos
  have hε_re_le : ε_re ≤ w₀.re :=
    Finset.min'_le S_re w₀.re (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  let U : Set ℂ := {w : ℂ | w₀.re - ε_re / 2 < w.re ∧ |w.im - w₀.im| < ε_im / 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt ((Complex.continuous_im.sub continuous_const).abs) continuous_const)
  have hU_pre : IsPreconnected U := by
    refine Convex.isPreconnected fun x hx y hy c₁ c₂ hc₁ hc₂ hsum => ?_
    have hre : (c₁ • x + c₂ • y).re = c₁ * x.re + c₂ * y.re := by
      simp [Complex.add_re, Complex.real_smul]
    have him : (c₁ • x + c₂ • y).im - w₀.im = c₁ * (x.im - w₀.im) + c₂ * (y.im - w₀.im) := by
      have h1 : (c₁ • x + c₂ • y).im = c₁ * x.im + c₂ * y.im := by
        simp [Complex.add_im, Complex.real_smul]
      rw [h1]
      linear_combination w₀.im * hsum
    refine ⟨?_, ?_⟩
    · change w₀.re - ε_re / 2 < (c₁ • x + c₂ • y).re
      rw [hre]
      rcases eq_or_lt_of_le hc₁ with rfl | hc₁'
      · simp at hsum; subst hsum; simpa using hy.1
      · nlinarith [hx.1, hy.1]
    · change |(c₁ • x + c₂ • y).im - w₀.im| < ε_im / 2
      rw [him]
      calc
        |c₁ * (x.im - w₀.im) + c₂ * (y.im - w₀.im)|
          ≤ |c₁ * (x.im - w₀.im)| + |c₂ * (y.im - w₀.im)| := abs_add_le _ _
        _ = c₁ * |x.im - w₀.im| + c₂ * |y.im - w₀.im| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂]
        _ < c₁ * (ε_im / 2) + c₂ * (ε_im / 2) := by
            rcases eq_or_lt_of_le hc₁ with rfl | hc₁'
            · simp at hsum; subst hsum; simpa using hy.2
            · nlinarith [hx.2, hy.2]
        _ = ε_im / 2 := by linear_combination (ε_im / 2) * hsum
  have hU_posRe : U ⊆ {w : ℂ | 0 < w.re} := fun w hw => by
    change 0 < w.re
    linarith [hw.1, hε_re_le, hw₀_re_pos]
  let η : ℝ := min (ε_re / 2) (ε_im / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε_re_pos) (half_pos hε_im_pos)
  -- Uniform lower bound on `‖w - (1 / 2 - ρ)‖` for all `w ∈ U` and all `ρ ≠ ρs`.
  have hsep : ∀ (ρ : {z : ℂ // IsNontrivialZero z}), ρ.1 ≠ ρs → ∀ w ∈ U,
      η ≤ ‖w - (1 / 2 - ρ.1)‖ := by
    intro ρ hne w hw
    by_cases him_far : 1 < |ρ.1.im - ρs.im|
    · have him_eq : (w - (1 / 2 - ρ.1)).im = (w.im - w₀.im) + (ρ.1.im - ρs.im) := by
        simp [w₀]
      have h1 : |ρ.1.im - ρs.im| - |w.im - w₀.im| ≤ |(w - (1 / 2 - ρ.1)).im| := by
        have htri := abs_add_le ((w.im - w₀.im) + (ρ.1.im - ρs.im)) (-(w.im - w₀.im))
        have hsimp : (w.im - w₀.im) + (ρ.1.im - ρs.im) + -(w.im - w₀.im) = ρ.1.im - ρs.im := by ring
        rw [hsimp, abs_neg] at htri
        rw [him_eq]
        linarith
      have h2 : η ≤ |(w - (1 / 2 - ρ.1)).im| := by
        have hη_le : η ≤ ε_im / 2 := min_le_right _ _
        linarith [hw.2, hε_im_le_half, him_far, h1, hη_le]
      exact h2.trans (Complex.abs_im_le_norm _)
    · push Not at him_far
      have hρ_other : ρ.1 ∈ F_other := hother_fin.mem_toFinset.mpr ⟨ρ.2, him_far, hne⟩
      by_cases him_ne : ρ.1.im ≠ ρs.im
      · have hge : ε_im ≤ |ρ.1.im - ρs.im| :=
          Finset.min'_le S_im _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨ρ.1, Finset.mem_filter.mpr ⟨hρ_other, him_ne⟩, rfl⟩))
        have him_eq : (w - (1 / 2 - ρ.1)).im = (w.im - w₀.im) + (ρ.1.im - ρs.im) := by
          simp [w₀]
        have h1 : |ρ.1.im - ρs.im| - |w.im - w₀.im| ≤ |(w - (1 / 2 - ρ.1)).im| := by
          have htri := abs_add_le ((w.im - w₀.im) + (ρ.1.im - ρs.im)) (-(w.im - w₀.im))
          have hsimp : (w.im - w₀.im) + (ρ.1.im - ρs.im) + -(w.im - w₀.im) = ρ.1.im - ρs.im := by ring
          rw [hsimp, abs_neg] at htri
          rw [him_eq]
          linarith
        have h2 : η ≤ |(w - (1 / 2 - ρ.1)).im| := by
          have hη_le : η ≤ ε_im / 2 := min_le_right _ _
          linarith [hw.2, hge, h1, hη_le]
        exact h2.trans (Complex.abs_im_le_norm _)
      · push Not at him_ne
        have hge : ε_re ≤ ρ.1.re - ρs.re :=
          Finset.min'_le S_re _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨ρ.1, Finset.mem_filter.mpr ⟨hρ_other, him_ne⟩, rfl⟩))
        have hre_eq : (w - (1 / 2 - ρ.1)).re = (w.re - w₀.re) + (ρ.1.re - ρs.re) := by
          simp [w₀]; ring
        have hre_ge : η ≤ (w - (1 / 2 - ρ.1)).re := by
          have hη_le : η ≤ ε_re / 2 := min_le_left _ _
          linarith [hw.1, hge, hre_eq, hη_le]
        exact hre_ge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  -- Step 7: Show the remainder series `R_rest` is holomorphic on `U` by uniform convergence.
  let Irest := {ρ : {z : ℂ // IsNontrivialZero z} // ρ.1 ≠ ρs}
  let R_rest : ℂ → ℂ := fun w => ∑' ρ : Irest, a ρ.1 / (w - (1 / 2 - ρ.1.1))
  have hR_rest_diff : DifferentiableOn ℂ R_rest U := by
    have hu_summ : Summable (fun ρ : Irest => ‖a ρ.1‖ / η) :=
      (ha_summ.comp_injective Subtype.val_injective).div_const η
    have hunif : TendstoUniformlyOn
        (fun F : Finset Irest => fun w : ℂ => ∑ ρ ∈ F, a ρ.1 / (w - (1 / 2 - ρ.1.1)))
        R_rest atTop U :=
      tendstoUniformlyOn_tsum hu_summ fun ρ w hw => by
        rw [norm_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hη_pos (hsep ρ.1 ρ.2 w hw)
    refine hunif.tendstoLocallyUniformlyOn.differentiableOn ?_ hU_open
    refine Eventually.of_forall fun F => ?_
    refine DifferentiableOn.fun_sum fun ρ _ => ?_
    refine (differentiableOn_const (a ρ.1)).div
      (differentiableOn_id.sub (differentiableOn_const _)) fun w hw => ?_
    have hnorm := hsep ρ.1 ρ.2 w hw
    intro h0
    rw [h0, norm_zero] at hnorm
    linarith
  -- Step 8: Define `G(w) = (w - w₀) * L w - a ⟨ρs, hρs_nt⟩ - (w - w₀) * R_rest w` on `U`,
  -- prove `G = 0` on a neighborhood of `w_far := 2 + w₀.im * I ∈ U`, and conclude `G(w₀) = 0`.
  let ρs_sub : {z : ℂ // IsNontrivialZero z} := ⟨ρs, hρs_nt⟩
  let G : ℂ → ℂ := fun w => (w - w₀) * L w - a ρs_sub - (w - w₀) * R_rest w
  have hG_diff : DifferentiableOn ℂ G U :=
    (((differentiableOn_id.sub (differentiableOn_const w₀)).mul (hL_diff.mono hU_posRe)).sub
      (differentiableOn_const (a ρs_sub))).sub
      ((differentiableOn_id.sub (differentiableOn_const w₀)).mul hR_rest_diff)
  have hG_an : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  have hG_zero_of_gt_one : ∀ w ∈ U, 1 < w.re → G w = 0 := by
    intro w hw hw1
    have hterm_summ : Summable (fun ρ : {z : ℂ // IsNontrivialZero z} =>
        a ρ / (w - (1 / 2 - ρ.1))) := by
      refine Summable.of_norm_bounded (ha_summ.mul_left 2) fun ρ => ?_
      rw [norm_div]
      have hre_ge : (1 / 2 : ℝ) < (w - (1 / 2 - ρ.1)).re := by
        have : (w - (1 / 2 - ρ.1)).re = w.re - 1 / 2 + ρ.1.re := by simp; ring
        rw [this]; linarith [ρ.2.2.1]
      have hnorm_ge : (1 / 2 : ℝ) ≤ ‖w - (1 / 2 - ρ.1)‖ :=
        (hre_ge.le).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      calc
        ‖a ρ‖ / ‖w - (1 / 2 - ρ.1)‖ ≤ ‖a ρ‖ / (1 / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hnorm_ge
        _ = 2 * ‖a ρ‖ := by ring
    have hsplit_R :
        (∑' ρ : {z : ℂ // IsNontrivialZero z}, a ρ / (w - (1 / 2 - ρ.1))) =
          a ρs_sub / (w - w₀) + R_rest w := by
      have h1 := hterm_summ.tsum_eq_add_tsum_ite ρs_sub
      rw [h1]
      congr 1
      have h2 : (∑' ρ : {z : ℂ // IsNontrivialZero z},
          if ρ = ρs_sub then (0 : ℂ) else a ρ / (w - (1 / 2 - ρ.1))) =
          ∑' ρ : {ρ : {z : ℂ // IsNontrivialZero z} // ρ ≠ ρs_sub},
            a ρ.1 / (w - (1 / 2 - ρ.1.1)) := by
        let f_ite : {z : ℂ // IsNontrivialZero z} → ℂ :=
          fun ρ => if ρ = ρs_sub then (0 : ℂ) else a ρ / (w - (1 / 2 - ρ.1))
        have hsub := tsum_subtype_eq_of_support_subset (f := f_ite) (s := {ρ | ρ ≠ ρs_sub}) (by
          intro ρ hρ
          rw [Function.mem_support] at hρ
          change ρ ≠ ρs_sub
          intro heq
          exact hρ (by simp [f_ite, heq]))
        rw [← hsub]
        refine tsum_congr fun ρ => ?_
        have hne : ρ.1 ≠ ρs_sub := ρ.2
        simp [f_ite, hne]
      rw [h2]
      let e : {ρ : {z : ℂ // IsNontrivialZero z} // ρ ≠ ρs_sub} ≃ Irest :=
        { toFun := fun x => ⟨x.1, fun h => x.2 (Subtype.ext h)⟩
          invFun := fun x => ⟨x.1, fun h => x.2 (congrArg Subtype.val h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e.tsum_eq (fun ρ : Irest => a ρ.1 / (w - (1 / 2 - ρ.1.1)))
    have hne : w - w₀ ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.zero_re] at hre
      linarith
    dsimp only [G]
    rw [hL_eq_R w hw1, hsplit_R, mul_add, mul_div_cancel₀ _ hne]
    ring
  let w_far : ℂ := (2 : ℂ) + (w₀.im : ℂ) * Complex.I
  have hw_far_mem : w_far ∈ U := by
    refine ⟨?_, ?_⟩
    · have : w_far.re = 2 := by simp [w_far]
      linarith
    · have : w_far.im = w₀.im := by simp [w_far]
      rw [this, sub_self, abs_zero]
      exact half_pos hε_im_pos
  have hG_ev : G =ᶠ[𝓝 w_far] 0 := by
    let δ_far : ℝ := min (1 / 2) (ε_im / 2)
    have hδ_pos : 0 < δ_far := lt_min (by norm_num) (half_pos hε_im_pos)
    filter_upwards [ball_mem_nhds w_far hδ_pos] with w hw
    have hdist : ‖w - w_far‖ < δ_far := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hre_dist : |w.re - 2| < 1 / 2 := by
      have h1 : |w.re - 2| ≤ ‖w - w_far‖ := by simpa [w_far] using Complex.abs_re_le_norm (w - w_far)
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hdist (min_le_left _ _))
    have him_dist : |w.im - w₀.im| < ε_im / 2 := by
      have h1 : |w.im - w₀.im| ≤ ‖w - w_far‖ := by
        simpa [w_far] using Complex.abs_im_le_norm (w - w_far)
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hdist (min_le_right _ _))
    have hw1 : 1 < w.re := by linarith [(abs_lt.mp hre_dist).1]
    have hwU : w ∈ U := ⟨by linarith, him_dist⟩
    exact hG_zero_of_gt_one w hwU hw1
  have hG_zero_U : Set.EqOn G 0 U :=
    hG_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_pre hw_far_mem hG_ev
  have hw₀_mem : w₀ ∈ U := ⟨by linarith, by simp [half_pos hε_im_pos]⟩
  have hGw₀ : G w₀ = 0 := hG_zero_U hw₀_mem
  have ha_zero : a ρs_sub = 0 := by
    dsimp only [G] at hGw₀
    simp only [sub_self, zero_mul, zero_sub, sub_zero, neg_eq_zero] at hGw₀
    exact hGw₀
  -- Step 9: Contradiction with `0 < zeroOrder ρs` and `weilPhi b ρs ≠ 0`!
  have hord_pos : 0 < zeroOrder ρs := by
    rw [← analyticOrderNatAt_xiEntire_eq_zeroOrder hρs_nt]
    have hne_top : analyticOrderAt xiEntire ρs ≠ ⊤ := analyticOrderAt_xiEntire_ne_top ρs
    have hne_zero : analyticOrderAt xiEntire ρs ≠ 0 := by
      intro h0
      exact ((differentiable_xiEntire.analyticAt ρs).analyticOrderAt_eq_zero.mp h0)
        (xiEntire_eq_zero_iff.mpr hρs_nt)
    unfold analyticOrderNatAt
    cases h : analyticOrderAt xiEntire ρs with
    | top => exact absurd h hne_top
    | coe n =>
      cases n with
      | zero => exact absurd h hne_zero
      | succ k =>
        change 0 < ENat.toNat ((k + 1 : ℕ) : ℕ∞)
        rw [ENat.toNat_natCast]
        exact Nat.succ_pos k
  have ha_ne_zero : a ρs_sub ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hord_pos.ne') (weilPhi_modulated_bump_ne_zero ρs)
  exact ha_ne_zero ha_zero

/-- **Part 3b Headline Theorem (Weil's 1952 Criterion — Exact Bi-Implication):**
Classical Weil positivity on `C_c^2(ℝ, ℂ)` holds if and only if Mathlib's `RiemannHypothesis`
holds (completely proved, unconditional, zero extra hypotheses, standard axioms only). -/
theorem weilPositivity_iff_riemannHypothesis :
    (∀ f : ℝ → ℂ, IsCc2Test f → 0 ≤ (weilFormZetaFull f).re) ↔ RiemannHypothesis :=
  ⟨riemannHypothesis_of_weilPositivity, fun hRH _ hf => weilPositivity_of_rh hRH hf⟩

end WeilCriterion

end HilbertPolya
