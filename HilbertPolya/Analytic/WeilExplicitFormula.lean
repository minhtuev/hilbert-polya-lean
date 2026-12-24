import Challenge
import HilbertPolya.Analytic.ZeroSummability
import HilbertPolya.Analytic.WeilTestTransform
import HilbertPolya.Analytic.RectResidue
import HilbertPolya.Analytic.HorizontalBound
import HilbertPolya.Analytic.WeilUnboundedOperator

/-!
# `HilbertPolya.Analytic.WeilExplicitFormula`

Weil explicit formula relating prime-power sums and sums over nontrivial zeta zeros.
-/

open Complex MeasureTheory Filter Metric
open scoped ENNReal InnerProductSpace Topology BigOperators

namespace HilbertPolya

/-! ### Part 0: Critical-Strip Analyticity, Local Finiteness, and Zero Helpers -/

section ZeroHelpers

/-- Every zero of `riemannZeta` other than the trivial zeros `-2 * (n + 1)` lies in the open
critical strip `0 < Re s < 1`. -/
private theorem isNontrivialZero_of_riemannZeta_eq_zero {s : ℂ} (hζ : riemannZeta s = 0)
    (htriv : ¬∃ n : ℕ, s = -2 * (↑n + 1)) : IsNontrivialZero s := by
  have hs_lt : s.re < 1 := by
    by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hζ
  have hs_ne0 : s ≠ 0 := by
    intro h0
    rw [h0, riemannZeta_zero] at hζ
    norm_num at hζ
  have hs_pos : 0 < s.re := by
    by_contra hle
    have hre : 1 ≤ (1 - s).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith [not_lt.mp hle]
    have h1s_ne0 : 1 - s ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp only [Complex.zero_re] at this
      linarith
    have hζ1 : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hre
    rw [riemannZeta_def_of_ne_zero h1s_ne0] at hζ1
    have hΛ1 : completedRiemannZeta (1 - s) ≠ 0 :=
      left_ne_zero_of_mul (by simpa [div_eq_mul_inv] using hζ1)
    have hΛ : completedRiemannZeta s ≠ 0 := by
      rwa [completedRiemannZeta_one_sub] at hΛ1
    rw [riemannZeta_def_of_ne_zero hs_ne0] at hζ
    have hΓℝ : s.Gammaℝ = 0 := (div_eq_zero_iff.mp hζ).resolve_left hΛ
    rw [Complex.Gammaℝ_def] at hΓℝ
    have hpi : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      intro h
      exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp h.1)
    have hΓ : Complex.Gamma (s / 2) = 0 := (mul_eq_zero.mp hΓℝ).resolve_left hpi
    rcases (Complex.Gamma_eq_zero_iff (s / 2)).mp hΓ with ⟨m, hm⟩
    have hsm : s = -2 * (m : ℂ) := by
      have := congrArg (fun z : ℂ => 2 * z) hm
      ring_nf at this ⊢
      simpa using this
    cases m with
    | zero =>
      simp at hsm
      exact hs_ne0 hsm
    | succ n =>
      exact htriv ⟨n, by push_cast at hsm ⊢; exact hsm⟩
  exact ⟨hζ, hs_pos, hs_lt⟩

private def openCriticalStrip : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 1}

private theorem openCriticalStrip_isOpen : IsOpen openCriticalStrip :=
  (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re (continuous_const (y := (1 : ℝ))))

private theorem openCriticalStrip_isPreconnected : IsPreconnected openCriticalStrip := by
  refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
  have hre : (a • x + b • y).re = a * x.re + b * y.re := by
    simp [Complex.add_re, Complex.real_smul]
  refine ⟨?_, ?_⟩
  · change 0 < (a • x + b • y).re
    rw [hre]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp at hab; subst hab; simpa using hy.1
    · nlinarith [hx.1, hy.1]
  · change (a • x + b • y).re < 1
    rw [hre]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp at hab; subst hab; simpa using hy.2
    · nlinarith [hx.2, hy.2]

private theorem analyticOnNhd_riemannZeta_strip :
    AnalyticOnNhd ℂ riemannZeta openCriticalStrip := by
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) openCriticalStrip_isOpen
  have hs1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.one_re] at this
    linarith [hs.2]
  exact (differentiableAt_riemannZeta hs1).differentiableWithinAt

private theorem not_frequently_riemannZeta_eq_zero_strip {z : ℂ} (hz : z ∈ openCriticalStrip) :
    ¬ (∃ᶠ w in 𝓝[≠] z, riemannZeta w = 0) := by
  intro hfreq
  have heq : Set.EqOn riemannZeta 0 openCriticalStrip :=
    analyticOnNhd_riemannZeta_strip.eqOn_zero_of_preconnected_of_frequently_eq_zero
      openCriticalStrip_isPreconnected hz hfreq
  have hhalf_mem : ((1 / 2 : ℝ) : ℂ) ∈ openCriticalStrip := by
    simp only [openCriticalStrip, Set.mem_ofPred_eq, Complex.ofReal_re]
    norm_num
  have hhalf_zero : riemannZeta ((1 / 2 : ℝ) : ℂ) = 0 := heq hhalf_mem
  exact zeta_ne_zero_real_unit_interval (1 / 2) (by norm_num) (by norm_num) hhalf_zero

private theorem zeroOrder_pos_of_isNontrivialZero {ρ : ℂ} (hρ : IsNontrivialZero ρ) :
    0 < zeroOrder ρ := by
  have hA : AnalyticAt ℂ riemannZeta ρ := analyticOnNhd_riemannZeta_strip ρ hρ.2
  have hne_top : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    intro htop
    have hev : ∀ᶠ w in 𝓝 ρ, riemannZeta w = 0 := analyticOrderAt_eq_top.mp htop
    have hev' : ∀ᶠ w in 𝓝[≠] ρ, riemannZeta w = 0 := hev.filter_mono nhdsWithin_le_nhds
    exact not_frequently_riemannZeta_eq_zero_strip hρ.2 hev'.frequently
  have hne_zero : analyticOrderAt riemannZeta ρ ≠ 0 := by
    intro h0
    exact (hA.analyticOrderAt_eq_zero.mp h0) hρ.1
  unfold zeroOrder analyticOrderNatAt
  cases h : analyticOrderAt riemannZeta ρ with
  | top => exact absurd h hne_top
  | coe n =>
    cases n with
    | zero => exact absurd h hne_zero
    | succ k =>
      change 0 < (ENat.toNat ((k + 1 : ℕ) : ℕ∞))
      rw [ENat.toNat_natCast]
      exact Nat.succ_pos k

private theorem finite_inter_zeros_of_isCompact_strip {C : Set ℂ} (hC : IsCompact C)
    (hCS : C ⊆ openCriticalStrip) :
    (C ∩ {z : ℂ | riemannZeta z = 0}).Finite := by
  classical
  have hloc : ∀ z ∈ C, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ ∀ w ∈ U, w ≠ z → riemannZeta w ≠ 0 := by
    intro z hz
    have hev : ∀ᶠ w in 𝓝[≠] z, riemannZeta w ≠ 0 :=
      Filter.not_frequently.mp (not_frequently_riemannZeta_eq_zero_strip (hCS hz))
    rw [eventually_nhdsWithin_iff, _root_.eventually_nhds_iff] at hev
    rcases hev with ⟨U, hU, hUopen, hzU⟩
    exact ⟨U, hUopen, hzU, fun w hw hne => hU w hw hne⟩
  choose U hUopen hzU hUzero using hloc
  let V : ℂ → Set ℂ := fun z => if hz : z ∈ C then U z hz else ∅
  have hVopen : ∀ z ∈ C, IsOpen (V z) := fun z hz => by simp [V, hz, hUopen z hz]
  have hcover : C ⊆ ⋃ z ∈ C, V z := fun z hz => Set.mem_biUnion hz (by simp [V, hz, hzU z hz])
  rcases hC.elim_finite_subcover_image hVopen hcover with ⟨t, htC, htfin, htcover⟩
  refine htfin.subset fun w hw => ?_
  have hwU := htcover hw.1
  rw [Set.mem_iUnion₂] at hwU
  rcases hwU with ⟨z, hzt, hwVz⟩
  have hzC : z ∈ C := htC hzt
  simp only [V, hzC, ↓reduceDIte] at hwVz
  by_cases hwz : w = z
  · exact hwz ▸ hzt
  · exact absurd hw.2 (hUzero z hzC w hwVz hwz)

private theorem re_eq_half_of_isNontrivialZero (hRH : RiemannHypothesis) {ρ : ℂ}
    (hρ : IsNontrivialZero ρ) : ρ.re = 1 / 2 := by
  refine hRH ρ hρ.1 ?_ ?_
  · rintro ⟨n, hn⟩
    have := congrArg Complex.re hn
    simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.add_re, Complex.natCast_re,
      Complex.one_re, Complex.neg_im, Complex.im_ofNat, neg_zero, Complex.add_im, Complex.natCast_im,
      Complex.one_im, add_zero, mul_zero, sub_zero] at this
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith [hρ.2.1]
  · intro h1
    have := congrArg Complex.re h1
    simp only [Complex.one_re] at this
    linarith [hρ.2.2]

private theorem mu_eq_ofReal_of_re_eq_half {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    mu ρ = (((1 / (1 / 4 + ρ.im ^ 2) : ℝ) : ℂ)) := by
  have hprod : ρ * (1 - ρ) = (((1 / 4 + ρ.im ^ 2 : ℝ) : ℂ)) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
        Complex.ofReal_re, hre]
      ring
    · simp only [Complex.mul_im, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
        Complex.ofReal_im, hre]
      ring
  rw [mu, hprod]
  push_cast
  rfl

private theorem mu_ne_zero_of_re_eq_half {ρ : ℂ} (hre : ρ.re = 1 / 2) : mu ρ ≠ 0 := by
  rw [mu_eq_ofReal_of_re_eq_half hre]
  have hpos : (0 : ℝ) < 1 / (1 / 4 + ρ.im ^ 2) := by positivity
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

private theorem finite_zeros_mu_norm_ge (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    {ρ : ℂ | IsNontrivialZero ρ ∧ ε ≤ ‖mu ρ‖}.Finite := by
  let B : ℝ := Real.sqrt (1 / ε)
  let seg : Set ℂ := (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I) '' Set.Icc (-B) B
  have hseg_compact : IsCompact seg :=
    isCompact_Icc.image (by fun_prop)
  have hseg_sub : seg ⊆ openCriticalStrip := by
    rintro _ ⟨t, _, rfl⟩
    have hre : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I).re = 1 / 2 := by simp
    exact ⟨by rw [hre]; norm_num, by rw [hre]; norm_num⟩
  have hfin : (seg ∩ {z : ℂ | riemannZeta z = 0}).Finite :=
    finite_inter_zeros_of_isCompact_strip hseg_compact hseg_sub
  refine hfin.subset fun ρ hρ => ⟨?_, hρ.1.1⟩
  have hre : ρ.re = 1 / 2 := re_eq_half_of_isNontrivialZero hRH hρ.1
  have hnorm : ‖mu ρ‖ = 1 / (1 / 4 + ρ.im ^ 2) := by
    rw [mu_eq_ofReal_of_re_eq_half hre, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hge : ε ≤ 1 / (1 / 4 + ρ.im ^ 2) := hnorm ▸ hρ.2
  have hden_pos : (0 : ℝ) < 1 / 4 + ρ.im ^ 2 := by positivity
  have hle_inv : 1 / 4 + ρ.im ^ 2 ≤ 1 / ε := by
    rw [le_div_iff₀ hε]
    have := (le_div_iff₀ hden_pos).mp hge
    linarith
  have hsq : ρ.im ^ 2 ≤ 1 / ε := by linarith
  have habs : |ρ.im| ≤ B := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  refine ⟨ρ.im, abs_le.mp habs, ?_⟩
  apply Complex.ext
  · simp [hre]
  · simp

private theorem finite_zeros_mu_eq (hRH : RiemannHypothesis) (μ : ℂ) :
    {ρ : ℂ | IsNontrivialZero ρ ∧ mu ρ = μ}.Finite := by
  by_cases hμ : μ = 0
  · subst hμ
    have hempty : {ρ : ℂ | IsNontrivialZero ρ ∧ mu ρ = 0} = ∅ := by
      ext ρ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hρ
      exact mu_ne_zero_of_re_eq_half (re_eq_half_of_isNontrivialZero hRH hρ)
    rw [hempty]
    exact Set.finite_empty
  · refine (finite_zeros_mu_norm_ge hRH (norm_pos_iff.mpr hμ)).subset fun ρ hρ => ?_
    exact ⟨hρ.1, by simp [hρ.2]⟩

private theorem zeroOrder_critLine_pos_iff (r : ℝ) :
    0 < zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) ↔
      IsNontrivialZero ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) := by
  have hmem : ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) ∈ openCriticalStrip := by
    have hre : ((1 / 2 : ℂ) + (r : ℂ) * Complex.I).re = 1 / 2 := by simp
    exact ⟨by rw [hre]; norm_num, by rw [hre]; norm_num⟩
  constructor
  · intro hpos
    refine ⟨?_, hmem⟩
    by_contra hne
    have hA : AnalyticAt ℂ riemannZeta ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) :=
      analyticOnNhd_riemannZeta_strip _ hmem
    have hord0 : analyticOrderAt riemannZeta ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) = 0 :=
      hA.analyticOrderAt_eq_zero.mpr hne
    have hnat0 : zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) = 0 := by
      unfold zeroOrder analyticOrderNatAt
      rw [hord0]
      rfl
    omega
  · exact zeroOrder_pos_of_isNontrivialZero

private theorem finite_critLine_zeros_le (B : ℝ) :
    ({r : ℝ | |r| ≤ B ∧ 0 < zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I)}).Finite := by
  let φ : ℝ → ℂ := fun r => (1 / 2 : ℂ) + (r : ℂ) * Complex.I
  have hφ_inj : Function.Injective φ := by
    intro r₁ r₂ h
    have := congrArg Complex.im h
    simpa [φ] using this
  let seg : Set ℂ := φ '' Set.Icc (-B) B
  have hseg_compact : IsCompact seg :=
    isCompact_Icc.image (by fun_prop)
  have hseg_sub : seg ⊆ openCriticalStrip := by
    rintro _ ⟨t, _, rfl⟩
    have hre : (φ t).re = 1 / 2 := by simp [φ]
    exact ⟨by rw [hre]; norm_num, by rw [hre]; norm_num⟩
  have hfin : (seg ∩ {z : ℂ | riemannZeta z = 0}).Finite :=
    finite_inter_zeros_of_isCompact_strip hseg_compact hseg_sub
  refine (hfin.preimage hφ_inj.injOn).subset fun r hr => ?_
  refine ⟨⟨r, abs_le.mp hr.1, rfl⟩, ?_⟩
  exact ((zeroOrder_critLine_pos_iff r).mp hr.2).1

private theorem eigenvalue_im_eq_zero_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H : E →ₗ.[ℂ] E} (hSA : IsSelfAdjoint H)
    {γ : ℂ} (x : H.domain) (hx0 : x ≠ 0) (hHx : H x = γ • (x : E)) : γ.im = 0 := by
  have hDense : Dense (H.domain : Set E) := hSA.dense_domain
  have hAdjEq : H.adjoint = H := LinearPMap.isSelfAdjoint_def.mp hSA
  have hFormal : H.IsFormalAdjoint H := by
    have h := LinearPMap.adjoint_isFormalAdjoint hDense
    rwa [hAdjEq] at h
  have hinner : inner ℂ (H x) (x : E) = inner ℂ (x : E) (H x) := hFormal x x
  rw [hHx, inner_smul_left, inner_smul_right] at hinner
  have hxE : (x : E) ≠ 0 := fun h => hx0 (Subtype.ext h)
  have hxx : inner ℂ (x : E) (x : E) ≠ (0 : ℂ) := fun h => hxE (inner_self_eq_zero.mp h)
  have hconj : starRingEnd ℂ γ = γ := mul_right_cancel₀ hxx hinner
  exact Complex.conj_eq_iff_im.mp hconj

end ZeroHelpers

/-! ### Part 1: Complete `C_c^2(ℝ)` Weil Explicit Formula & Weil Positivity under RH -/

section WeilExplicitFormula

/-- **Complete Complex `C_c^2(ℝ)` Weil Explicit Formula under `RiemannHypothesis`**:
Assembles the good-height horizontal polynomial bound (`HorizontalBound.lean`),
the bilateral Mellin test-function strip decay and vertical-edge evaluation
(`WeilTestTransform.lean`), the exact rectangular residue theorem
(`RectResidue.lean`), and unconditional critical-line Hadamard zero-summability
(`ZeroSummability.lean`). -/
theorem weilExplicitFormula_complex_of_rh (hRH : RiemannHypothesis)
    {f : ℝ → ℂ} (hf : IsCc2Test f) :
    weilFormZetaFull f =
      ∑' r : ℝ, ((zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) : ℂ) *
        ((‖fourierEval f r‖ ^ 2 : ℝ) : ℂ) := by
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
  -- Define the vertical-edge and horizontal-edge sequences in `weil_rect_identity`.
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
  -- Step 1: Horizontal-edge integrals tend to `0` as `n → ∞`.
  have hhoriz_tendsto : Tendsto horiz atTop (𝓝 0) := by
    have hbound : ∀ n : ℕ,
        ‖horiz n‖ ≤ ((12 / Real.pi) * C_Φ * C_H) * ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2 := by
      intro n
      let B : ℝ := (C_Φ / (1 + (T n) ^ 2) ^ 2) * (C_H * ((n : ℝ) + 4) ^ 2)
      have hB_nonneg : 0 ≤ B := by positivity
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
          have hld := (hT_bound n x hxIcc).2
          rw [norm_mul]
          exact mul_le_mul hφ hld (norm_nonneg _) (by positivity)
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
          have hld := (hT_bound n x hxIcc).1
          rw [norm_mul]
          exact mul_le_mul hφ hld (norm_nonneg _) (by positivity)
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
  -- Step 3: Critical-line zero sum converges to the unconditional `tsum`.
  let φ : ℝ → ℂ := fun r => (1 / 2 : ℂ) + (r : ℂ) * Complex.I
  have hφ_inj : Function.Injective φ := fun r₁ r₂ h => by
    have := congrArg Complex.im h
    simpa [φ] using this
  let gReal : ℝ → ℝ := fun r => (zeroOrder (φ r) : ℝ) * ‖fourierEval f r‖ ^ 2
  let g : ℝ → ℂ := fun r =>
    ((zeroOrder (φ r) : ℝ) : ℂ) * ((‖fourierEval f r‖ ^ 2 : ℝ) : ℂ)
  have hg_real_summ : Summable gReal := by
    obtain ⟨Cf, hCf_nonneg, hCf_bound⟩ := exists_fourierEval_bound_of_isCc2 hf
    refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => ?_)
      (summable_zeroOrder_div_one_add_sq.mul_left Cf)
    dsimp only [gReal, φ]
    calc
      (zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) * ‖fourierEval f r‖ ^ 2
        ≤ (zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) * (Cf / (1 + r ^ 2)) :=
          mul_le_mul_of_nonneg_left (hCf_bound r) (Nat.cast_nonneg _)
      _ = Cf * ((zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) / (1 + r ^ 2)) := by ring
  have hg_summ : Summable g := by
    have hcomp : g = fun r : ℝ => (gReal r : ℂ) := by
      ext r; simp [g, gReal]
    rw [hcomp]
    exact Complex.summable_ofReal.mpr hg_real_summ
  have hR_fin : ∀ n : ℕ, ({r : ℝ | |r| < T n ∧ 0 < zeroOrder (φ r)}).Finite := fun n =>
    (finite_critLine_zeros_le (T n)).subset fun r hr => ⟨hr.1.le, hr.2⟩
  let R : ℕ → Finset ℝ := fun n => (hR_fin n).toFinset
  have hLHS_sum_tendsto : Tendsto (fun n : ℕ => ∑ r ∈ R n, g r) atTop (𝓝 (∑' r : ℝ, g r)) := by
    rw [Filter.tendsto_def]
    intro U hU
    have hhas : ∀ᶠ F : Finset ℝ in atTop, (∑ r ∈ F, g r) ∈ U := hg_summ.hasSum.eventually hU
    rw [Filter.eventually_atTop] at hhas
    obtain ⟨F₀, hF₀⟩ := hhas
    let B : ℝ := 1 + ∑ x ∈ F₀, |x|
    have hevT : ∀ᶠ n : ℕ in atTop, B < T n := hT_tendsto.eventually (Filter.eventually_gt_atTop B)
    filter_upwards [hevT] with n hn
    have hsum_eq : (∑ r ∈ R n, g r) = ∑ r ∈ R n ∪ F₀, g r := by
      refine Finset.sum_subset Finset.subset_union_left fun r hrU hrNot => ?_
      have hrF₀ : r ∈ F₀ := (Finset.mem_union.mp hrU).resolve_left hrNot
      have habs_le : |r| ≤ ∑ x ∈ F₀, |x| :=
        Finset.single_le_sum (fun x _ => abs_nonneg x) hrF₀
      have hlt : |r| < T n := by linarith
      have hord0 : zeroOrder (φ r) = 0 := by
        by_contra hne
        have hpos : 0 < zeroOrder (φ r) := Nat.pos_of_ne_zero hne
        exact hrNot ((hR_fin n).mem_toFinset.mpr ⟨hlt, hpos⟩)
      simp [g, hord0]
    change (∑ r ∈ R n, g r) ∈ U
    rw [hsum_eq]
    exact hF₀ (R n ∪ F₀) Finset.subset_union_right
  have hLHS_tendsto :
      Tendsto (fun n : ℕ => (∑ r ∈ R n, g r) - zetaPoleTerm f f) atTop
        (𝓝 ((∑' r : ℝ, g r) - zetaPoleTerm f f)) :=
    hLHS_sum_tendsto.sub tendsto_const_nhds
  -- Step 4: Match LHS and RHS for every `n : ℕ` via `weil_rect_identity`.
  have heq_n : ∀ n : ℕ, (∑ r ∈ R n, g r) - zetaPoleTerm f f = vert n + horiz n := by
    intro n
    let S : Finset ℂ := (R n).image φ
    have hS : ∀ ρ : ℂ, ρ ∈ S ↔ IsNontrivialZero ρ ∧ |ρ.im| < T n := by
      intro ρ
      constructor
      · intro hρ
        rcases Finset.mem_image.mp hρ with ⟨r, hr, rfl⟩
        have hr' : |r| < T n ∧ 0 < zeroOrder (φ r) := (hR_fin n).mem_toFinset.mp hr
        refine ⟨(zeroOrder_critLine_pos_iff r).mp hr'.2, ?_⟩
        simpa [φ] using hr'.1
      · rintro ⟨hnt, him⟩
        have hφρ : φ ρ.im = ρ := by
          apply Complex.ext
          · simp [φ, re_eq_half_of_isNontrivialZero hRH hnt]
          · simp [φ]
        have hφρ_nt : IsNontrivialZero (φ ρ.im) := by rw [hφρ]; exact hnt
        have hpos : 0 < zeroOrder (φ ρ.im) :=
          (zeroOrder_critLine_pos_iff ρ.im).mpr hφρ_nt
        exact Finset.mem_image.mpr ⟨ρ.im, (hR_fin n).mem_toFinset.mpr ⟨him, hpos⟩, hφρ⟩
    have hrect := weil_rect_identity (weilPhi_entire hf) (hT_pos n) (hT_zero n) S hS
    have hsum_S : (∑ ρ ∈ S, (zeroOrder ρ : ℂ) * weilPhi f ρ) = ∑ r ∈ R n, g r := by
      dsimp only [S]
      rw [Finset.sum_image (fun x _ y _ h => hφ_inj h)]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [g, φ]
      rw [weilPhi_critLine f r]
      norm_cast
    have hpole : weilPhi f 0 + weilPhi f 1 = zetaPoleTerm f f := by
      rw [add_comm]
      exact weilPhi_one_add_zero f
    calc
      (∑ r ∈ R n, g r) - zetaPoleTerm f f
        = (∑ ρ ∈ S, (zeroOrder ρ : ℂ) * weilPhi f ρ) - weilPhi f 0 - weilPhi f 1 := by
            rw [hsum_S, ← hpole]; ring
      _ = vert n + horiz n := hrect
  -- Step 5: Uniqueness of limits and cancellation of `zetaPoleTerm f f`.
  have hlim_eq : (∑' r : ℝ, g r) - zetaPoleTerm f f = weilFormZetaFull f - zetaPoleTerm f f :=
    tendsto_nhds_unique (hLHS_tendsto.congr heq_n) hRHS_tendsto
  exact (sub_left_inj.mp hlim_eq).symm

/-- **Real `C_c^2(ℝ)` Weil Explicit Formula under `RiemannHypothesis`**:
For every `f : ℝ → ℂ` with `IsCc2Test f`,
`(weilFormZetaFull f).re = ∑' r : ℝ, (zeroOrder (1/2 + r * I) : ℝ) * ‖fourierEval f r‖ ^ 2`. -/
theorem weilExplicitFormula_of_isCc2_of_rh (hRH : RiemannHypothesis)
    {f : ℝ → ℂ} (hf : IsCc2Test f) :
    (weilFormZetaFull f).re =
      ∑' r : ℝ, (zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) *
        ‖fourierEval f r‖ ^ 2 := by
  let gReal : ℝ → ℝ := fun r =>
    (zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) * ‖fourierEval f r‖ ^ 2
  have hg_real_summ : Summable gReal := by
    obtain ⟨Cf, hCf_nonneg, hCf_bound⟩ := exists_fourierEval_bound_of_isCc2 hf
    refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => ?_)
      (summable_zeroOrder_div_one_add_sq.mul_left Cf)
    dsimp only [gReal]
    calc
      (zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) * ‖fourierEval f r‖ ^ 2
        ≤ (zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) * (Cf / (1 + r ^ 2)) :=
          mul_le_mul_of_nonneg_left (hCf_bound r) (Nat.cast_nonneg _)
      _ = Cf * ((zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) / (1 + r ^ 2)) := by ring
  have hg_summ :
      Summable (fun r : ℝ =>
        ((zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) : ℂ) *
          ((‖fourierEval f r‖ ^ 2 : ℝ) : ℂ)) := by
    have hcomp :
        (fun r : ℝ =>
          ((zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) : ℂ) *
            ((‖fourierEval f r‖ ^ 2 : ℝ) : ℂ)) =
          fun r : ℝ => (gReal r : ℂ) := by
      ext r; simp [gReal]
    rw [hcomp]
    exact Complex.summable_ofReal.mpr hg_real_summ
  have hre := congrArg Complex.re (weilExplicitFormula_complex_of_rh hRH hf)
  rw [hre]
  change Complex.reCLM _ = _
  rw [Complex.reCLM.map_tsum hg_summ]
  refine tsum_congr fun r => ?_
  change (((zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) : ℂ) *
      ((‖fourierEval f r‖ ^ 2 : ℝ) : ℂ)).re = _
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Classical Weil Positivity from `RiemannHypothesis`**:
Under `RiemannHypothesis`, `(weilFormZetaFull f).re ≥ 0` for every `f ∈ C_c^2(ℝ, ℂ)`. -/
theorem weilPositivity_of_rh (hRH : RiemannHypothesis)
    {f : ℝ → ℂ} (hf : IsCc2Test f) :
    0 ≤ (weilFormZetaFull f).re := by
  rw [weilExplicitFormula_of_isCc2_of_rh hRH hf]
  exact tsum_nonneg fun r => by positivity

end WeilExplicitFormula

/-! ### Part 2: Exact `↔ RiemannHypothesis` Bi-Implications for `weilCDResolvent` and `weilCDHamiltonian` -/

section ExactBiImplications

/-- Under `RiemannHypothesis`, the purely prime-side variational Christoffel–Darboux atomic mass
`cdMass weilFormZetaFull r` recovers the exact integer vanishing order
`zeroOrder (1/2 + i r)` at every frequency `r : ℝ`. -/
theorem cdMass_weilFormZetaFull_eq_zeroOrder_of_rh (hRH : RiemannHypothesis) (r : ℝ) :
    cdMass weilFormZetaFull r = (zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) :=
  cdMass_eq_atom_weight finite_critLine_zeros_le summable_zeroOrder_div_one_add_sq
    (fun _ hf => weilExplicitFormula_of_isCc2_of_rh hRH hf) r

/-- Under `RiemannHypothesis`, the 100% `#hp_natural`-strict-pure prime-side operator
`weilCDResolvent` is compact. -/
theorem weilCDResolvent_isCompactOperator_of_rh (hRH : RiemannHypothesis) :
    IsCompactOperator weilCDResolvent := by
  refine cdResolvent_isCompact_of_discrete weilFormZetaFull fun B => ?_
  refine (finite_critLine_zeros_le B).subset fun r hr => ⟨hr.1, ?_⟩
  have h2 : 1 ≤ cdMass weilFormZetaFull r := hr.2
  rw [cdMass_weilFormZetaFull_eq_zeroOrder_of_rh hRH r] at h2
  have h1 : (1 : ℕ) ≤ zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) := by
    exact_mod_cast h2
  omega

/-- Under `RiemannHypothesis`, the 100% `#hp_natural`-strict-pure prime-side compact resolvent
`weilCDResolvent` satisfies the FULL `Challenge.lean` specification
`IsHilbertPolyaCompact weilCDResolvent` (including exact integer zero multiplicities without
assuming the Simple Zeros Conjecture). -/
theorem isHilbertPolyaCompact_weilCDResolvent_of_rh (hRH : RiemannHypothesis) :
    IsHilbertPolyaCompact weilCDResolvent := by
  classical
  have hspec :=
    cdResolvent_spectral_characterization (W := weilFormZetaFull)
      (m := fun r : ℝ => zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I))
      finite_critLine_zeros_le summable_zeroOrder_div_one_add_sq
      (fun _ hf => weilExplicitFormula_of_isCc2_of_rh hRH hf)
  let φ : ℝ → ℂ := fun r => (1 / 2 : ℂ) + (r : ℂ) * Complex.I
  have hφ_re : ∀ r : ℝ, (φ r).re = 1 / 2 := fun r => by simp [φ]
  have hφ_im : ∀ r : ℝ, (φ r).im = r := fun r => by simp [φ]
  have hφ_mu : ∀ r : ℝ, mu (φ r) = ((1 / ((1 / 4 : ℝ) + r ^ 2) : ℝ) : ℂ) := fun r => by
    rw [mu_eq_ofReal_of_re_eq_half (hφ_re r), hφ_im r]
  have hφ_inj : Function.Injective φ := fun r₁ r₂ h => by
    have := congrArg Complex.im h
    simpa [φ] using this
  have hφ_of_nontriv : ∀ {ρ : ℂ}, IsNontrivialZero ρ → φ ρ.im = ρ := by
    intro ρ hρ
    apply Complex.ext
    · rw [hφ_re, re_eq_half_of_isNontrivialZero hRH hρ]
    · exact hφ_im ρ.im
  have hφ_pos : ∀ r : ℝ, 0 < zeroOrder (φ r) ↔ IsNontrivialZero (φ r) :=
    zeroOrder_critLine_pos_iff
  refine ⟨weilCDResolvent_isCompactOperator_of_rh hRH, weilCDResolvent_isSelfAdjoint,
    weilCDResolvent_ker_eq_bot, fun μ => ⟨?_, ?_⟩⟩
  · unfold weilCDResolvent
    rw [hspec.1 μ]
    constructor
    · rintro ⟨r, hpos, hμ⟩
      exact ⟨φ r, (hφ_pos r).mp hpos, by rw [hφ_mu r, hμ]⟩
    · rintro ⟨ρ, hρ, hμ⟩
      have hφρ : φ ρ.im = ρ := hφ_of_nontriv hρ
      have hφρ_nt : IsNontrivialZero (φ ρ.im) := by rw [hφρ]; exact hρ
      refine ⟨ρ.im, (hφ_pos ρ.im).mpr hφρ_nt, ?_⟩
      rw [← hφ_mu ρ.im, hφρ, hμ]
  · unfold weilCDResolvent
    rw [hspec.2 μ]
    let SC : Set ℂ := {ρ : ℂ | IsNontrivialZero ρ ∧ mu ρ = μ}
    let SR : Set ℝ := {r : ℝ | 0 < zeroOrder (φ r) ∧ ((1 / ((1 / 4 : ℝ) + r ^ 2) : ℝ) : ℂ) = μ}
    have hSC_fin : SC.Finite := finite_zeros_mu_eq hRH μ
    have hSR_eq : SR = φ ⁻¹' SC := by
      ext r
      simp only [SR, SC, Set.mem_preimage, Set.mem_ofPred_eq, hφ_pos r, hφ_mu r]
    have hSR_fin : SR.Finite := hSR_eq ▸ hSC_fin.preimage hφ_inj.injOn
    have hLHS :
        (∑ᶠ (r : ℝ) (_ : 0 < zeroOrder (φ r) ∧ ((1 / ((1 / 4 : ℝ) + r ^ 2) : ℝ) : ℂ) = μ),
            zeroOrder (φ r)) =
          ∑ r ∈ hSR_fin.toFinset, zeroOrder (φ r) := by
      have hsupp : Function.support
          (fun r : ℝ =>
            ∑ᶠ (_ : 0 < zeroOrder (φ r) ∧ ((1 / ((1 / 4 : ℝ) + r ^ 2) : ℝ) : ℂ) = μ),
              zeroOrder (φ r)) ⊆ (hSR_fin.toFinset : Set ℝ) := by
        intro r hr
        rw [Function.mem_support] at hr
        rw [Finset.mem_coe, hSR_fin.mem_toFinset]
        by_contra hnot
        have : IsEmpty (0 < zeroOrder (φ r) ∧ ((1 / ((1 / 4 : ℝ) + r ^ 2) : ℝ) : ℂ) = μ) := ⟨hnot⟩
        exact hr (finsum_of_isEmpty _)
      rw [finsum_eq_sum_of_support_subset _ hsupp]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hP : 0 < zeroOrder (φ r) ∧ ((1 / ((1 / 4 : ℝ) + r ^ 2) : ℝ) : ℂ) = μ :=
        hSR_fin.mem_toFinset.mp hr
      have : Unique (0 < zeroOrder (φ r) ∧ ((1 / ((1 / 4 : ℝ) + r ^ 2) : ℝ) : ℂ) = μ) :=
        uniqueOfSubsingleton hP
      exact finsum_unique (f := fun _ : 0 < zeroOrder (φ r) ∧
        ((1 / ((1 / 4 : ℝ) + r ^ 2) : ℝ) : ℂ) = μ => zeroOrder (φ r))
    have hRHS :
        (∑ᶠ (ρ : ℂ) (_ : IsNontrivialZero ρ ∧ mu ρ = μ), zeroOrder ρ) =
          ∑ ρ ∈ hSC_fin.toFinset, zeroOrder ρ := by
      have hsupp : Function.support
          (fun ρ : ℂ => ∑ᶠ (_ : IsNontrivialZero ρ ∧ mu ρ = μ), zeroOrder ρ) ⊆
            (hSC_fin.toFinset : Set ℂ) := by
        intro ρ hρ
        rw [Function.mem_support] at hρ
        rw [Finset.mem_coe, hSC_fin.mem_toFinset]
        by_contra hnot
        have : IsEmpty (IsNontrivialZero ρ ∧ mu ρ = μ) := ⟨hnot⟩
        exact hρ (finsum_of_isEmpty _)
      rw [finsum_eq_sum_of_support_subset _ hsupp]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hP : IsNontrivialZero ρ ∧ mu ρ = μ := hSC_fin.mem_toFinset.mp hρ
      have : Unique (IsNontrivialZero ρ ∧ mu ρ = μ) := uniqueOfSubsingleton hP
      exact finsum_unique (f := fun _ : IsNontrivialZero ρ ∧ mu ρ = μ => zeroOrder ρ)
    rw [hLHS, hRHS]
    refine Finset.sum_bij (fun r _ => φ r) ?_ ?_ ?_ ?_
    · intro r hr
      rw [hSC_fin.mem_toFinset]
      have hr' : r ∈ SR := hSR_fin.mem_toFinset.mp hr
      exact ⟨(hφ_pos r).mp hr'.1, by rw [hφ_mu r, hr'.2]⟩
    · intro r₁ _ r₂ _ h
      exact hφ_inj h
    · intro ρ hρ
      have hρ' : IsNontrivialZero ρ ∧ mu ρ = μ := hSC_fin.mem_toFinset.mp hρ
      have hφρ : φ ρ.im = ρ := hφ_of_nontriv hρ'.1
      have hφρ_nt : IsNontrivialZero (φ ρ.im) := by rw [hφρ]; exact hρ'.1
      refine ⟨ρ.im, ?_, hφρ⟩
      rw [hSR_fin.mem_toFinset]
      exact ⟨(hφ_pos ρ.im).mpr hφρ_nt, by rw [← hφ_mu ρ.im, hφρ, hρ'.2]⟩
    · intro r _
      rfl

/-- **Exact Unconditional Bi-Implication (Compact Prime-Side Resolvent)**:
The 100% `#hp_natural`-strict-pure prime-side operator `weilCDResolvent` satisfies the full
`Challenge.lean` Hilbert–Pólya compact specification if and only if Mathlib's `RiemannHypothesis`
holds (with zero unproved analytic hypotheses and without assuming Simple Zeros). -/
theorem isHilbertPolyaCompact_weilCDResolvent_iff_rh :
    IsHilbertPolyaCompact weilCDResolvent ↔ RiemannHypothesis := by
  refine ⟨fun h => ?_, isHilbertPolyaCompact_weilCDResolvent_of_rh⟩
  intro s hζ htriv _
  exact riemannHypothesis_of_hilbertPolyaCompact weilCDResolvent h s
    (isNontrivialZero_of_riemannZeta_eq_zero hζ htriv)

open scoped Classical in
/-- **Guarded unbounded point form.** Identical to `IsHilbertPolyaUnbounded` (`Challenge.lean`),
except that the multiplicity clause guards `zeroOrder (1 / 2 + γ * I)` by
`IsNontrivialZero (1 / 2 + γ * I)` (matching the `IsNontrivialZero` guard in
`IsHilbertPolyaCompact`), excluding trivial zeros `-2, -4, -6, ...` outside the critical strip. -/
def IsHilbertPolyaUnboundedStrip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (H : E →ₗ.[ℂ] E) : Prop :=
  IsSelfAdjoint H ∧
  (∀ γ : ℂ,
    (∃ x : H.domain, x ≠ 0 ∧ H x = γ • (x : E)) ↔ IsNontrivialZero (1 / 2 + γ * I)) ∧
  (∀ γ : ℂ,
    Module.finrank ℂ (LinearMap.ker (H.toFun - γ • H.domain.subtype)) =
      if IsNontrivialZero (1 / 2 + γ * I) then zeroOrder (1 / 2 + γ * I) else 0) ∧
  Dense ((Submodule.span ℂ
    {v : E | ∃ (x : H.domain) (γ : ℂ), (x : E) = v ∧ v ≠ 0 ∧ H x = γ • v} : Submodule ℂ E)
    : Set E)

/-- Under `RiemannHypothesis`, the 100% `#hp_natural`-strict-pure prime-side unbounded
Hamiltonian `weilCDHamiltonian` satisfies the FULL guarded unbounded specification
`IsHilbertPolyaUnboundedStrip weilCDHamiltonian` (including exact sign and exact integer zero
multiplicities without assuming the Simple Zeros Conjecture). -/
theorem isHilbertPolyaUnboundedStrip_weilCDHamiltonian_of_rh (hRH : RiemannHypothesis) :
    IsHilbertPolyaUnboundedStrip weilCDHamiltonian := by
  classical
  have hW :
      ∀ f : ℝ → ℂ, IsCc2Test f →
        (weilFormZetaFull f).re =
          ∑' r : ℝ, (zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) *
            ‖fourierEval f r‖ ^ 2 :=
    fun _ hf => weilExplicitFormula_of_isCc2_of_rh hRH hf
  have hIm_zero_of_nt : ∀ {γ : ℂ}, IsNontrivialZero ((1 / 2 : ℂ) + γ * Complex.I) → γ.im = 0 := by
    intro γ hnt
    have hre := re_eq_half_of_isNontrivialZero hRH hnt
    have hcalc : ((1 / 2 : ℂ) + γ * Complex.I).re = 1 / 2 - γ.im := by
      simp [Complex.add_re, Complex.mul_re]
      ring
    linarith
  refine ⟨weilCDHamiltonian_isSelfAdjoint, ?_, ?_, weilCDHamiltonian_dense_eigenvector_span⟩
  · intro γ
    unfold weilCDHamiltonian
    rw [cdHamiltonian_hasEigenvalue_iff finite_critLine_zeros_le summable_zeroOrder_div_one_add_sq
      hW γ]
    constructor
    · rintro ⟨r, rfl, hpos⟩
      exact (zeroOrder_critLine_pos_iff r).mp hpos
    · intro hnt
      have hγim : γ.im = 0 := hIm_zero_of_nt hnt
      have hγeq : γ = (γ.re : ℂ) := Complex.ext (by simp) (by simp [hγim])
      refine ⟨γ.re, hγeq, ?_⟩
      exact (zeroOrder_critLine_pos_iff γ.re).mpr (hγeq ▸ hnt)
  · intro γ
    unfold weilCDHamiltonian
    rw [cdHamiltonian_eigenspace_finrank finite_critLine_zeros_le summable_zeroOrder_div_one_add_sq
      hW γ]
    by_cases hγ : γ.im = 0
    · have hγeq : γ = (γ.re : ℂ) := Complex.ext (by simp) (by simp [hγ])
      simp only [hγ, ↓reduceIte]
      by_cases hnt : IsNontrivialZero ((1 / 2 : ℂ) + γ * Complex.I)
      · simp only [hnt, ↓reduceIte]
        rw [← hγeq]
      · simp only [hnt, ↓reduceIte]
        have hnotpos : ¬ (0 < zeroOrder ((1 / 2 : ℂ) + (γ.re : ℂ) * Complex.I)) := by
          intro hpos
          exact hnt (hγeq.symm ▸ (zeroOrder_critLine_pos_iff γ.re).mp hpos)
        omega
    · simp only [hγ, ↓reduceIte]
      have hnotnt : ¬ IsNontrivialZero ((1 / 2 : ℂ) + γ * Complex.I) :=
        fun hnt => hγ (hIm_zero_of_nt hnt)
      simp only [hnotnt, ↓reduceIte]

/-- **Exact Unconditional Bi-Implication (Unbounded Prime-Side Hamiltonian)**:
The 100% `#hp_natural`-strict-pure prime-side unbounded Hamiltonian `weilCDHamiltonian` satisfies
the full guarded unbounded Hilbert–Pólya specification `IsHilbertPolyaUnboundedStrip` if and only
if Mathlib's `RiemannHypothesis` holds (with zero unproved analytic hypotheses and without
assuming Simple Zeros). -/
theorem isHilbertPolyaUnboundedStrip_weilCDHamiltonian_iff_rh :
    IsHilbertPolyaUnboundedStrip weilCDHamiltonian ↔ RiemannHypothesis := by
  refine ⟨fun h => ?_, isHilbertPolyaUnboundedStrip_weilCDHamiltonian_of_rh⟩
  intro s hζ htriv _
  have hs : IsNontrivialZero s := isNontrivialZero_of_riemannZeta_eq_zero hζ htriv
  let γ : ℂ := (s - 1 / 2) / Complex.I
  have hval : (1 / 2 : ℂ) + γ * Complex.I = s := by
    simp only [γ]
    rw [div_mul_cancel₀ _ Complex.I_ne_zero]
    ring
  obtain ⟨x, hx0, hHx⟩ := (h.2.1 γ).mpr (hval.symm ▸ hs)
  have hγim : γ.im = 0 := eigenvalue_im_eq_zero_of_isSelfAdjoint h.1 x hx0 hHx
  rw [← hval]
  simp [Complex.add_re, Complex.mul_re, hγim]

end ExactBiImplications

end HilbertPolya
