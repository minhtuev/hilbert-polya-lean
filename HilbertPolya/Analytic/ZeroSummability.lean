import Challenge

/-!
# `HilbertPolya.Analytic.ZeroSummability`

Riemann--von Mangoldt zero-counting and reciprocal-square summability of nontrivial zeta zeros.
-/

open Complex MeasureTheory Filter Metric
open scoped Topology BigOperators

namespace HilbertPolya

/-! ### Part 1: Elementary 1-step Euler–Maclaurin continuation on `Re s > 0` -/

/-- The indicator of `(1, ∞)` multiplied by the fractional part `{t}` as a `ℂ`-valued function. -/
private noncomputable def fractInd : ℝ → ℂ :=
  Set.indicator (Set.Ioi (1 : ℝ)) (fun x : ℝ => ((Int.fract x : ℝ) : ℂ))

private lemma norm_fractInd_le_one (t : ℝ) : ‖fractInd t‖ ≤ 1 := by
  unfold fractInd
  by_cases ht : t ∈ Set.Ioi (1 : ℝ)
  · rw [Set.indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Int.fract_nonneg t)]
    exact (Int.fract_lt_one t).le
  · rw [Set.indicator_of_notMem ht, norm_zero]
    exact zero_le_one

private lemma measurable_fractInd : Measurable fractInd :=
  (Complex.continuous_ofReal.measurable.comp measurable_fract).indicator measurableSet_Ioi

private lemma locallyIntegrableOn_fractInd :
    LocallyIntegrableOn fractInd (Set.Ioi (0 : ℝ)) := by
  have hloc : LocallyIntegrable fractInd := fun x =>
    ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
      (integrableOn_const (by simp : volume (Set.Ioo (x - 1) (x + 1)) ≠ ⊤)).mono'
        measurable_fractInd.aestronglyMeasurable (Eventually.of_forall norm_fractInd_le_one)⟩
  exact hloc.locallyIntegrableOn _

private lemma mellin_fractInd_eq_setIntegral (s : ℂ) :
    mellin fractInd (-s) = ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * ((Int.fract t : ℝ) : ℂ) := by
  rw [mellin]
  have hsub : Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi zero_le_one
  have hfn : (fun t : ℝ => (t : ℂ) ^ (-s - 1) • fractInd t) =
      Set.indicator (Set.Ioi (1 : ℝ))
        (fun t : ℝ => (t : ℂ) ^ (-s - 1) * ((Int.fract t : ℝ) : ℂ)) := by
    funext t
    by_cases ht : t ∈ Set.Ioi (1 : ℝ) <;> simp [fractInd, ht]
  rw [hfn, MeasureTheory.setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr hsub]

private lemma differentiableAt_mellin_fractInd_neg {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => mellin fractInd (-z)) s := by
  have hf_top : fractInd =O[atTop] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
    simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact norm_fractInd_le_one t
  have hf_bot : fractInd =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (-(-s.re - 1))) := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    refine Asymptotics.IsBigO.of_bound 0 (Filter.eventually_of_mem hmem fun t ht => ?_)
    have hnot : t ∉ Set.Ioi (1 : ℝ) := not_lt.mpr ht.2.le
    simp [fractInd, hnot]
  have hs_top : (-s).re < (0 : ℝ) := by simp [hs]
  have hs_bot : -s.re - 1 < (-s).re := by simp
  have hdiff : DifferentiableAt ℂ (mellin fractInd) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow locallyIntegrableOn_fractInd hf_top hs_top hf_bot hs_bot
  exact hdiff.comp s differentiableAt_id.neg

private lemma setIntegral_fract_div_rpow_eq_termTSum {σ : ℝ} (hσ : 1 < σ) :
    (∫ t in Set.Ioi (1 : ℝ), Int.fract t / t ^ (σ + 1)) = ZetaAsymptotics.termTSum σ := by
  let S : ℕ → Set ℝ := fun n => Set.Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)
  have hUnion : (⋃ n : ℕ, S n) = Set.Ioi (1 : ℝ) := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi, S]
    constructor
    · rintro ⟨n, hn, _⟩
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      exact lt_of_le_of_lt h1 hn
    · intro ht
      have hm2 : 2 ≤ ⌈t⌉₊ := by
        by_contra h
        push Not at h
        have hle1 : ⌈t⌉₊ ≤ 1 := Nat.lt_succ_iff.mp h
        have ht1 : t ≤ 1 := (Nat.le_ceil t).trans (by exact_mod_cast hle1)
        linarith
      refine ⟨⌈t⌉₊ - 2, ?_, ?_⟩
      · have hsub : ⌈t⌉₊ - 2 + 1 = ⌈t⌉₊ - 1 := by omega
        rw [hsub]
        have hcast : ((⌈t⌉₊ - 1 : ℕ) : ℝ) = (⌈t⌉₊ : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ ⌈t⌉₊), Nat.cast_one]
        rw [hcast]
        have hlt : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith)
        linarith
      · have hadd : ⌈t⌉₊ - 2 + 2 = ⌈t⌉₊ := by omega
        rw [hadd]
        exact Nat.le_ceil t
  have hmeas : ∀ n : ℕ, MeasurableSet (S n) := fun _ => measurableSet_Ioc
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : ((i + 2 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i + 2 ≤ j + 1)
      linarith [hxi.2, hxj.1]
    · have hle : ((j + 2 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ i + 1)
      linarith [hxj.2, hxi.1]
  have hint_dom : IntegrableOn (fun t : ℝ => t ^ (-(σ + 1))) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hint : IntegrableOn (fun t : ℝ => Int.fract t / t ^ (σ + 1)) (Set.Ioi (1 : ℝ)) := by
    refine hint_dom.mono' ?_ ?_
    · exact (measurable_fract.div (measurable_id.pow_const (σ + 1))).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Int.fract_nonneg t) (by positivity)),
        Real.rpow_neg ht0.le, ← one_div]
      exact div_le_div_of_nonneg_right (Int.fract_lt_one t).le (by positivity)
  rw [← hUnion, MeasureTheory.integral_iUnion hmeas hdisj (hUnion.symm ▸ hint)]
  unfold ZetaAsymptotics.termTSum
  refine tsum_congr fun n => ?_
  rw [ZetaAsymptotics.term,
    intervalIntegral.integral_of_le (by linarith : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1)]
  have hcast2 : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  simp only [S, hcast2]
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hfloor : ⌊t⌋ = ((n + 1 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · exact_mod_cast ht.1.le
    · push_cast at ht ⊢
      exact ht.2
  simp [Int.fract, hfloor]

/-- Elementary 1-step Euler–Maclaurin formula for `riemannZeta₀` on the right half-plane
`Re s > 0`. -/
private theorem riemannZeta₀_eq_one_sub_mul_mellin {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₀ s = 1 - s * mellin fractInd (-s) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let g : ℂ → ℂ := fun z => 1 - z * mellin fractInd (-z)
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
    have hx' : 0 < x.re := hx
    have hy' : 0 < y.re := hy
    change 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp at hab; subst hab; simpa using hy'
    · nlinarith
  have hdiff_an : AnalyticOnNhd ℂ (fun z => riemannZeta₀ z - g z) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU_open
    have h1 : DifferentiableAt ℂ riemannZeta₀ z := differentiable_riemannZeta₀ z
    have h2 : DifferentiableAt ℂ g z :=
      (differentiableAt_const (1 : ℂ)).sub
        (differentiableAt_id.mul (differentiableAt_mellin_fractInd_neg hz))
    exact (h1.sub h2).differentiableWithinAt
  have hreal_eq : ∀ σ : ℝ, 1 < σ → riemannZeta₀ (σ : ℂ) = g (σ : ℂ) := by
    intro σ hσ
    have hσ_ne1 : (σ : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hσ_re : 1 < ((σ : ℂ)).re := by simpa using hσ
    have hLHS : riemannZeta₀ (σ : ℂ) =
        (((∑' n : ℕ, 1 / (n + 1 : ℝ) ^ σ) - 1 / (σ - 1) : ℝ) : ℂ) := by
      have hsub := riemannZeta_eq_inv_sub_add hσ_ne1
      have h0 : riemannZeta₀ (σ : ℂ) = riemannZeta (σ : ℂ) - ((σ : ℂ) - 1)⁻¹ := by
        linear_combination -hsub
      rw [h0, zeta_eq_tsum_one_div_nat_add_one_cpow hσ_re]
      push_cast
      rw [one_div]
      congr 1
      refine tsum_congr fun n => ?_
      rw [Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      push_cast
      rfl
    have hRHS : mellin fractInd (-(σ : ℂ)) =
        ((∫ t in Set.Ioi (1 : ℝ), Int.fract t / t ^ (σ + 1) : ℝ) : ℂ) := by
      rw [mellin_fractInd_eq_setIntegral]
      trans (∫ t in Set.Ioi (1 : ℝ), ((Int.fract t / t ^ (σ + 1) : ℝ) : ℂ))
      · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        have hexp : -(σ : ℂ) - 1 = ((-(σ + 1) : ℝ) : ℂ) := by push_cast; ring
        rw [hexp, ← Complex.ofReal_cpow ht0.le, ← Complex.ofReal_mul]
        congr 1
        rw [Real.rpow_neg ht0.le, div_eq_inv_mul]
      · exact integral_ofReal
    rw [hLHS, ZetaAsymptotics.zeta_limit_aux1 hσ]
    simp only [g, hRHS, setIntegral_fract_div_rpow_eq_termTSum hσ]
    push_cast
    ring
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), riemannZeta₀ z - g z = 0 := by
    let seq : ℕ → ℂ := fun n => (((2 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have htend : Tendsto seq atTop (𝓝[≠] (2 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun n : ℕ => (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 ((2 : ℝ) + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h0
        change Tendsto (Complex.ofReal ∘ fun n : ℕ => (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop
          (𝓝 (((2 : ℝ) : ℂ)))
        exact (Complex.continuous_ofReal.tendsto (2 : ℝ)).comp h0
      · refine Eventually.of_forall fun n => ?_
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, seq]
        intro h
        have hre := congrArg Complex.re h
        simp only [Complex.ofReal_re, Complex.re_ofNat] at hre
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    refine htend.frequently (Frequently.of_forall fun n => ?_)
    have hgt : (1 : ℝ) < 2 + 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    exact sub_eq_zero.mpr (hreal_eq _ hgt)
  have heq0 : Set.EqOn (fun z => riemannZeta₀ z - g z) 0 U :=
    hdiff_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_pre (by simp [U]) hfreq
  exact sub_eq_zero.mp (heq0 hs)

/-! ### Part 2: Half-plane polynomial bound and center lower bound -/

private lemma norm_mellin_fractInd_le_ten {s : ℂ} (hs : (1 / 10 : ℝ) ≤ s.re) :
    ‖mellin fractInd (-s)‖ ≤ 10 := by
  rw [mellin_fractInd_eq_setIntegral]
  have hint_dom : IntegrableOn (fun t : ℝ => t ^ (-(11 / 10 : ℝ))) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hint_norm : IntegrableOn
      (fun t : ℝ => ‖(t : ℂ) ^ (-s - 1) * ((Int.fract t : ℝ) : ℂ)‖) (Set.Ioi (1 : ℝ)) := by
    refine hint_dom.mono' ?_ ?_
    · have hc1 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Set.Ioi (1 : ℝ)) :=
        Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
          Or.inl (by simpa using lt_trans zero_lt_one ht)
      have hm1 : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-s - 1))
          (volume.restrict (Set.Ioi (1 : ℝ))) := hc1.aestronglyMeasurable measurableSet_Ioi
      have hm2 : AEStronglyMeasurable (fun t : ℝ => ((Int.fract t : ℝ) : ℂ))
          (volume.restrict (Set.Ioi (1 : ℝ))) :=
        (Complex.continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable
      exact (hm1.mul hm2).norm
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Int.fract_nonneg t)]
      calc
        t ^ (-s - 1).re * Int.fract t ≤ t ^ (-s - 1).re * 1 :=
          mul_le_mul_of_nonneg_left (Int.fract_lt_one t).le (Real.rpow_nonneg ht0.le _)
        _ = t ^ (-s - 1).re := mul_one _
        _ ≤ t ^ (-(11 / 10 : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le ht.le
          simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
          linarith
  calc
    ‖∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * ((Int.fract t : ℝ) : ℂ)‖
      ≤ ∫ t in Set.Ioi (1 : ℝ), ‖(t : ℂ) ^ (-s - 1) * ((Int.fract t : ℝ) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi (1 : ℝ), t ^ (-(11 / 10 : ℝ)) := by
        refine setIntegral_mono_on hint_norm hint_dom measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Int.fract_nonneg t)]
        calc
          t ^ (-s - 1).re * Int.fract t ≤ t ^ (-s - 1).re * 1 :=
            mul_le_mul_of_nonneg_left (Int.fract_lt_one t).le (Real.rpow_nonneg ht0.le _)
          _ = t ^ (-s - 1).re := mul_one _
          _ ≤ t ^ (-(11 / 10 : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le ht.le
            simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
            linarith
    _ = 10 := by
        rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
        norm_num

/-- Explicit polynomial bound for `riemannZeta₁ s = (s - 1) * ζ(s)` on the half-plane `Re s ≥ 1/10`. -/
theorem norm_riemannZeta₁_le_of_re_ge {s : ℂ} (hs : (1 / 10 : ℝ) ≤ s.re) :
    ‖riemannZeta₁ s‖ ≤ 1 + ‖s - 1‖ * (1 + 10 * ‖s‖) := by
  have hs0 : 0 < s.re := lt_of_lt_of_le (by norm_num) hs
  have hζ0 : ‖riemannZeta₀ s‖ ≤ 1 + 10 * ‖s‖ := by
    rw [riemannZeta₀_eq_one_sub_mul_mellin hs0]
    calc
      ‖1 - s * mellin fractInd (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖s * mellin fractInd (-s)‖ :=
        norm_sub_le _ _
      _ = 1 + ‖s‖ * ‖mellin fractInd (-s)‖ := by rw [norm_one, norm_mul]
      _ ≤ 1 + ‖s‖ * 10 := by
        gcongr
        exact norm_mellin_fractInd_le_ten hs
      _ = 1 + 10 * ‖s‖ := by ring
  rw [riemannZeta₁]
  calc
    ‖1 + (s - 1) * riemannZeta₀ s‖ ≤ ‖(1 : ℂ)‖ + ‖(s - 1) * riemannZeta₀ s‖ :=
      norm_add_le _ _
    _ = 1 + ‖s - 1‖ * ‖riemannZeta₀ s‖ := by rw [norm_one, norm_mul]
    _ ≤ 1 + ‖s - 1‖ * (1 + 10 * ‖s‖) := by gcongr

private lemma norm_riemannZeta₁_le_on_sphere (k : ℤ) {z : ℂ}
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
      _ = 2 + |(k : ℝ)| := by
        simp [Complex.norm_I, Complex.norm_intCast]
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
  have hmul : ‖z - 1‖ * (1 + 10 * ‖z‖) ≤ (|(k : ℝ)| + 5) * (1 + 10 * (|(k : ℝ)| + 4)) := by
    refine mul_le_mul hz1_norm (by linarith) (by positivity) (by positivity)
  nlinarith

/-- Uniform lower bound on `‖riemannZeta₁ (2 + k * I)‖` along the vertical line `Re s = 2`. -/
theorem norm_riemannZeta₁_two_add_mul_I_ge (k : ℤ) :
    (1 / 4 : ℝ) ≤ ‖riemannZeta₁ ((2 : ℂ) + (k : ℂ) * Complex.I)‖ := by
  set c : ℂ := (2 : ℂ) + (k : ℂ) * Complex.I
  have hcre : c.re = 2 := by simp [c]
  have hc_gt1 : 1 < c.re := by linarith
  have hc_ne1 : c ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hcre] at this
  have hζ1 : riemannZeta₁ c = (c - 1) * riemannZeta c := by
    have h := riemannZeta_eq_inv_sub_mul hc_ne1
    have hsub : c - 1 ≠ 0 := sub_ne_zero.mpr hc_ne1
    rw [h, ← mul_assoc, mul_inv_cancel₀ hsub, one_mul]
  have hc1_ge : (1 : ℝ) ≤ ‖c - 1‖ := by
    calc
      (1 : ℝ) = |(c - 1).re| := by simp [c]; norm_num
      _ ≤ ‖c - 1‖ := Complex.abs_re_le_norm _
  -- Lower bound `‖riemannZeta c‖ ≥ 1 / 4` via `hasSum_zeta_two`.
  have hsum_c : Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ c) := by
    have h0 : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ c) :=
      Complex.summable_one_div_nat_cpow.mpr hc_gt1
    exact (h0.comp_injective fun _ _ h => Nat.succ.inj h).congr fun n => by simp
  have hsplit : riemannZeta c = 1 + ∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) + 1 : ℂ) ^ c := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hc_gt1, hsum_c.tsum_eq_zero_add]
    simp
  have htail_norm :
      ‖∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) + 1 : ℂ) ^ c‖ ≤
        ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
    have hsum_real : Summable (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) := by
      have h0 := hasSum_zeta_two.summable
      exact h0.comp_injective fun _ _ h => by omega
    have hnorm_eq : ∀ n : ℕ,
        ‖(1 : ℂ) / ((n + 1 : ℕ) + 1 : ℂ) ^ c‖ = (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
      intro n
      have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hcast : (((n + 1 : ℕ) + 1 : ℂ)) = (((n + 2 : ℕ) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos, hcre]
      norm_cast
    calc
      ‖∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) + 1 : ℂ) ^ c‖
        ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n + 1 : ℕ) + 1 : ℂ) ^ c‖ :=
          norm_tsum_le_tsum_norm (hsum_real.congr fun n => (hnorm_eq n).symm)
      _ = ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 := tsum_congr hnorm_eq
  have htail_val : (∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) = Real.pi ^ 2 / 6 - 1 := by
    have h0 := hasSum_zeta_two.summable
    have h1 := h0.tsum_eq_zero_add
    have hsum1 : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      h0.comp_injective fun _ _ h => Nat.succ.inj h
    have h2 := hsum1.tsum_eq_zero_add
    rw [hasSum_zeta_two.tsum_eq] at h1
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
      zero_add] at h1
    simp only [Nat.cast_add, Nat.cast_one, zero_add, one_pow, div_one] at h2
    have hshift : (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1 + 1) ^ 2) =
        ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
      refine tsum_congr fun n => ?_
      push_cast
      ring_nf
    push_cast at h1
    linarith
  have hpi_le : Real.pi ^ 2 / 6 - 1 ≤ 3 / 4 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi0 : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hζ_ge : (1 / 4 : ℝ) ≤ ‖riemannZeta c‖ := by
    have htri : ‖(1 : ℂ)‖ ≤
        ‖1 + ∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) + 1 : ℂ) ^ c‖ +
          ‖∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) + 1 : ℂ) ^ c‖ := by
      simpa [add_sub_cancel_right] using
        norm_sub_le (1 + ∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) + 1 : ℂ) ^ c)
          (∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) + 1 : ℂ) ^ c)
    rw [norm_one] at htri
    rw [hsplit]
    linarith
  rw [hζ1, norm_mul]
  calc
    (1 / 4 : ℝ) = 1 * (1 / 4) := by ring
    _ ≤ ‖c - 1‖ * ‖riemannZeta c‖ :=
      mul_le_mul hc1_ge hζ_ge (by positivity) (norm_nonneg _)

/-! ### Part 3: Unit-interval zero multiplicity bound via Jensen's inequality -/

private lemma analyticOrderAt_riemannZeta₁_eq {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt riemannZeta₁ s = analyticOrderAt riemannZeta s := by
  have hev : riemannZeta₁ =ᶠ[𝓝 s] fun z : ℂ => (z - 1) * riemannZeta z := by
    have hmem : ({1}ᶜ : Set ℂ) ∈ 𝓝 s := isOpen_compl_singleton.mem_nhds hs
    refine Filter.eventually_of_mem hmem fun z hz => ?_
    have hz1 : z ≠ 1 := hz
    dsimp only
    rw [riemannZeta_eq_inv_sub_mul hz1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz1), one_mul]
  rw [analyticOrderAt_congr hev]
  have hA1 : AnalyticAt ℂ (fun z : ℂ => z - 1) s :=
    analyticAt_id.sub analyticAt_const
  have hA2 : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs
  have hmul : (fun z : ℂ => (z - 1) * riemannZeta z) = (fun z : ℂ => z - 1) * riemannZeta := rfl
  rw [hmul, analyticOrderAt_mul hA1 hA2, hA1.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hs),
    zero_add]

private lemma divisor_riemannZeta₁_eq_zeroOrder {U : Set ℂ} {s : ℂ} (hsU : s ∈ U) (hs1 : s ≠ 1) :
    MeromorphicOn.divisor riemannZeta₁ U s = (zeroOrder s : ℤ) := by
  have hAn : AnalyticOnNhd ℂ riemannZeta₁ U :=
    (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ U)
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hAn hsU, analyticOrderAt_riemannZeta₁_eq hs1]
  unfold zeroOrder analyticOrderNatAt
  cases h : analyticOrderAt riemannZeta s with
  | top => simp
  | coe n => simp

/-- Unit-interval zero multiplicity bound on `[k - 1/2, k + 1/2)` for every integer `k : ℤ`,
obtained directly from Mathlib's `AnalyticOnNhd.sum_divisor_le` at `c_k = 2 + k * I`,
`r = 8 / 5`, `R = 19 / 10`. -/
theorem sum_zeroOrder_unit_interval_le (k : ℤ) (S : Finset ℝ)
    (hS : ∀ r ∈ S, (k : ℝ) - 1 / 2 ≤ r ∧ r < (k : ℝ) + 1 / 2) :
    ∑ r ∈ S, (zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) ≤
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
    exact norm_riemannZeta₁_le_on_sphere k hz
  have hjensen := hAnR.sum_divisor_le hr₀_pos hr₀_lt_R₀ hM hc_ne hf_bound
  -- Map `S` injectively into `closedBall c |r₀|` via `φ(r) = 1/2 + r * I`.
  let φ : ℝ → ℂ := fun t => (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have him := congrArg Complex.im hxy
    simpa [φ] using him
  have hφ_mem : ∀ r ∈ S, φ r ∈ Metric.closedBall c |r₀| := by
    intro r hr
    have hI := hS r hr
    rw [Metric.mem_closedBall, dist_eq_norm, show |r₀| = 8 / 5 by norm_num [r₀]]
    have hsq : ‖φ r - c‖ ^ 2 ≤ (8 / 5 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (φ r - c).re = -3 / 2 := by simp [φ, c]; norm_num
      have him : (φ r - c).im = r - (k : ℝ) := by simp [φ, c]
      rw [hre, him]
      have hdiff : -1 / 2 ≤ r - (k : ℝ) ∧ r - (k : ℝ) ≤ 1 / 2 := by
        constructor <;> linarith [hI.1, hI.2]
      nlinarith
    exact le_of_sq_le_sq hsq (by norm_num)
  have hφ_ne1 : ∀ r : ℝ, φ r ≠ 1 := by
    intro r h
    have hre := congrArg Complex.re h
    simp [φ] at hre
  -- Compare finite sum over `S` with the `finsum` of the nonnegative divisor on `closedBall c |r₀|`.
  have hsupp_fin : (MeromorphicOn.divisor riemannZeta₁ (Metric.closedBall c |r₀|)).support.Finite :=
    (MeromorphicOn.divisor riemannZeta₁ (Metric.closedBall c |r₀|)).finiteSupport
      (isCompact_closedBall c |r₀|)
  have hdiv_nonneg : ∀ u : ℂ, 0 ≤ MeromorphicOn.divisor riemannZeta₁ (Metric.closedBall c |r₀|) u :=
    fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hAnr u
  have hsum_int :
      ∑ r ∈ S, (zeroOrder (φ r) : ℤ) ≤
        ∑ᶠ u, MeromorphicOn.divisor riemannZeta₁ (Metric.closedBall c |r₀|) u := by
    have hEq : ∑ r ∈ S, (zeroOrder (φ r) : ℤ) =
        ∑ u ∈ S.image φ, MeromorphicOn.divisor riemannZeta₁ (Metric.closedBall c |r₀|) u := by
      rw [Finset.sum_image (fun x _ y _ h => hφ_inj h)]
      refine Finset.sum_congr rfl fun r hr => ?_
      exact (divisor_riemannZeta₁_eq_zeroOrder (hφ_mem r hr) (hφ_ne1 r)).symm
    rw [hEq, finsum_eq_sum _ hsupp_fin]
    let T : Finset ℂ := S.image φ ∪ hsupp_fin.toFinset
    calc
      ∑ u ∈ S.image φ, MeromorphicOn.divisor riemannZeta₁ (Metric.closedBall c |r₀|) u
        ≤ ∑ u ∈ T, MeromorphicOn.divisor riemannZeta₁ (Metric.closedBall c |r₀|) u :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun u _ _ => hdiv_nonneg u)
      _ = ∑ u ∈ hsupp_fin.toFinset,
            MeromorphicOn.divisor riemannZeta₁ (Metric.closedBall c |r₀|) u := by
          refine (Finset.sum_subset Finset.subset_union_right fun u _ hu => ?_).symm
          rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hu
          exact hu
  have hsum_real :
      ∑ r ∈ S, (zeroOrder (φ r) : ℝ) ≤
        ((∑ᶠ u, MeromorphicOn.divisor riemannZeta₁ (Metric.closedBall c |r₀|) u : ℤ) : ℝ) := by
    have hcast : (∑ r ∈ S, (zeroOrder (φ r) : ℝ)) = ((∑ r ∈ S, (zeroOrder (φ r) : ℤ) : ℤ) : ℝ) := by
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

/-! ### Part 4: Unconditional Hadamard zero-summability on the critical line -/

/-- Elementary comparison bound `log (48 * (x + 5)^2) ≤ (48 + 2 / ε) * (x + 5)^ε` for `x ≥ 0`, `ε > 0`. -/
private lemma log_48_mul_sq_le_rpow {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) :
    Real.log (48 * (x + 5) ^ 2) ≤ (48 + 2 / ε) * (x + 5) ^ ε := by
  have hxp : 0 < x + 5 := by linarith
  have h1le : (1 : ℝ) ≤ (x + 5) ^ ε := Real.one_le_rpow (by linarith) hε.le
  have hlog48 : Real.log 48 ≤ 48 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 48)
    linarith
  have hlogx : Real.log (x + 5) ≤ (1 / ε) * (x + 5) ^ ε := by
    have hrpow_pos : 0 < (x + 5) ^ ε := Real.rpow_pos_of_pos hxp ε
    have h1 : Real.log ((x + 5) ^ ε) ≤ (x + 5) ^ ε - 1 := Real.log_le_sub_one_of_pos hrpow_pos
    rw [Real.log_rpow hxp] at h1
    have h2 : ε * Real.log (x + 5) ≤ (x + 5) ^ ε := by linarith
    have := (le_div_iff₀' hε).mpr h2
    simpa [div_eq_mul_inv, mul_comm] using this
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast
  have h48 : 48 ≤ 48 * (x + 5) ^ ε := by linarith
  have h2 : 2 * Real.log (x + 5) ≤ (2 / ε) * (x + 5) ^ ε := by
    calc
      2 * Real.log (x + 5) ≤ 2 * ((1 / ε) * (x + 5) ^ ε) := by linarith
      _ = (2 / ε) * (x + 5) ^ ε := by ring
  linarith

/-- General exponent Hadamard zero-summability: for every real `p > 1`, the critical-line zero
multiplicities of `riemannZeta` are unconditionally summable against `1 / (1 + |r| ^ p)`. -/
theorem summable_zeroOrder_div_one_add_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun r : ℝ =>
      (zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) / (1 + |r| ^ p)) := by
  let ε : ℝ := (p - 1) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  let C : ℝ := (48 + 2 / ε) / Real.log (19 / 16)
  have hlog_pos : 0 < Real.log (19 / 16 : ℝ) := Real.log_pos (by norm_num)
  have hC_nonneg : 0 ≤ C := div_nonneg (by positivity) hlog_pos.le
  let W : ℝ := (2 : ℝ) ^ p
  have hW_pos : 0 < W := by positivity
  let W₂ : ℝ := 2 * W
  have hwt_ineq₂ : ∀ (k : ℤ) (r : ℝ), (k : ℝ) - 1 / 2 ≤ r → r < (k : ℝ) + 1 / 2 →
      1 + |(k : ℝ)| ^ p ≤ W₂ * (1 + |r| ^ p) := by
    intro k r h1 h2
    have habs : |(k : ℝ)| ≤ |r| + 1 := by
      have : |(k : ℝ) - r| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc
        |(k : ℝ)| = |((k : ℝ) - r) + r| := by ring_nf
        _ ≤ |(k : ℝ) - r| + |r| := abs_add_le _ _
        _ ≤ |r| + 1 := by linarith
    have hmax : |(k : ℝ)| ≤ 2 * max (1 : ℝ) |r| := by
      have hle1 : (1 : ℝ) ≤ max (1 : ℝ) |r| := le_max_left _ _
      have hle2 : |r| ≤ max (1 : ℝ) |r| := le_max_right _ _
      linarith
    have hpow : |(k : ℝ)| ^ p ≤ W * (max (1 : ℝ) |r|) ^ p := by
      calc
        |(k : ℝ)| ^ p ≤ (2 * max (1 : ℝ) |r|) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) hmax hp0.le
        _ = W * (max (1 : ℝ) |r|) ^ p := Real.mul_rpow (by norm_num) (by positivity)
    have hmax_pow : (max (1 : ℝ) |r|) ^ p ≤ 1 + |r| ^ p := by
      rcases le_total (1 : ℝ) |r| with hle | hle
      · rw [max_eq_right hle]; linarith
      · rw [max_eq_left hle, Real.one_rpow]; linarith [Real.rpow_nonneg (abs_nonneg r) p]
    have h1W : (1 : ℝ) ≤ W := Real.one_le_rpow (by norm_num) hp0.le
    have h1le : (1 : ℝ) ≤ W * (1 + |r| ^ p) := by
      have : (1 : ℝ) ≤ 1 + |r| ^ p := by linarith [Real.rpow_nonneg (abs_nonneg r) p]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hmax_pow hW_pos.le
    dsimp only [W₂]
    linarith
  have hmaj_nat : Summable (fun n : ℕ => W₂ * C * ((n : ℝ) + 5) ^ ε / (1 + (n : ℝ) ^ p)) := by
    have hq_gt1 : (1 : ℝ) < p - ε := by dsimp only [ε]; linarith
    have hp_sum : Summable (fun n : ℕ => (W₂ * C * (6 : ℝ) ^ ε) * ((n : ℝ) ^ (p - ε))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr hq_gt1).mul_left _
    have hshift : Summable (fun n : ℕ =>
        W₂ * C * (((n + 1 : ℕ) : ℝ) + 5) ^ ε / (1 + ((n + 1 : ℕ) : ℝ) ^ p)) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
        (hp_sum.comp_injective fun _ _ h => Nat.succ.inj h)
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hnp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
      have hnum : (((n + 1 : ℕ) : ℝ) + 5) ^ ε ≤ (6 : ℝ) ^ ε * ((n + 1 : ℕ) : ℝ) ^ ε := by
        rw [← Real.mul_rpow (by norm_num) hnp.le]
        exact Real.rpow_le_rpow (by positivity) (by linarith) hε.le
      have hden : ((n + 1 : ℕ) : ℝ) ^ p ≤ 1 + ((n + 1 : ℕ) : ℝ) ^ p := by linarith
      calc
        W₂ * C * (((n + 1 : ℕ) : ℝ) + 5) ^ ε / (1 + ((n + 1 : ℕ) : ℝ) ^ p)
          ≤ W₂ * C * ((6 : ℝ) ^ ε * ((n + 1 : ℕ) : ℝ) ^ ε) / ((n + 1 : ℕ) : ℝ) ^ p :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hnum (by positivity)) (by positivity) hden
        _ = (W₂ * C * (6 : ℝ) ^ ε) * (((n + 1 : ℕ) : ℝ) ^ (p - ε))⁻¹ := by
            have hpow : ((n + 1 : ℕ) : ℝ) ^ ε / ((n + 1 : ℕ) : ℝ) ^ p =
                (((n + 1 : ℕ) : ℝ) ^ (p - ε))⁻¹ := by
              rw [← Real.rpow_sub hnp, ← Real.rpow_neg hnp.le]
              congr 1
              ring
            calc
              W₂ * C * ((6 : ℝ) ^ ε * ((n + 1 : ℕ) : ℝ) ^ ε) / ((n + 1 : ℕ) : ℝ) ^ p
                = (W₂ * C * (6 : ℝ) ^ ε) * (((n + 1 : ℕ) : ℝ) ^ ε / ((n + 1 : ℕ) : ℝ) ^ p) := by
                  ring
              _ = (W₂ * C * (6 : ℝ) ^ ε) * (((n + 1 : ℕ) : ℝ) ^ (p - ε))⁻¹ := by rw [hpow]
    exact (summable_nat_add_iff 1).mp hshift
  have hmaj_int :
      Summable (fun k : ℤ => W₂ * C * (|(k : ℝ)| + 5) ^ ε / (1 + |(k : ℝ)| ^ p)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · exact hmaj_nat.congr fun n => by simp
    · exact hmaj_nat.congr fun n => by simp
  refine summable_of_sum_le
    (c := ∑' k : ℤ, W₂ * C * (|(k : ℝ)| + 5) ^ ε / (1 + |(k : ℝ)| ^ p))
    (fun r => by positivity) (fun S => ?_)
  let bucket : ℝ → ℤ := fun r => ⌊r + 1 / 2⌋
  let K : Finset ℤ := S.image bucket
  have hgroup :
      ∑ r ∈ S, (zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) / (1 + |r| ^ p) =
        ∑ k ∈ K, ∑ r ∈ S with bucket r = k,
          (zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) / (1 + |r| ^ p) :=
    (Finset.sum_fiberwise_of_maps_to (fun r hr => Finset.mem_image_of_mem bucket hr) _).symm
  rw [hgroup]
  have hfiber : ∀ k ∈ K,
      (∑ r ∈ S with bucket r = k,
        (zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) / (1 + |r| ^ p)) ≤
        W₂ * C * (|(k : ℝ)| + 5) ^ ε / (1 + |(k : ℝ)| ^ p) := by
    intro k _
    let Sk : Finset ℝ := S.filter (fun r => bucket r = k)
    have hSk : ∀ r ∈ Sk, (k : ℝ) - 1 / 2 ≤ r ∧ r < (k : ℝ) + 1 / 2 := by
      intro r hr
      have hb : ⌊r + 1 / 2⌋ = k := (Finset.mem_filter.mp hr).2
      have h1 : (k : ℝ) ≤ r + 1 / 2 := hb ▸ Int.floor_le (r + 1 / 2)
      have h2 : r + 1 / 2 < (k : ℝ) + 1 := hb ▸ Int.lt_floor_add_one (r + 1 / 2)
      constructor <;> linarith
    have hwt : ∀ r ∈ Sk,
        (zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) / (1 + |r| ^ p) ≤
          (W₂ / (1 + |(k : ℝ)| ^ p)) * (zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) := by
      intro r hr
      have hI := hSk r hr
      have hden := hwt_ineq₂ k r hI.1 hI.2
      have hinv : (1 + |r| ^ p)⁻¹ ≤ W₂ / (1 + |(k : ℝ)| ^ p) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + |(k : ℝ)| ^ p),
          inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 1 + |r| ^ p)]
        linarith
      rw [div_eq_mul_inv, mul_comm (W₂ / _)]
      exact mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
    calc
      ∑ r ∈ Sk, (zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) / (1 + |r| ^ p)
        ≤ ∑ r ∈ Sk, (W₂ / (1 + |(k : ℝ)| ^ p)) *
            (zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) :=
          Finset.sum_le_sum hwt
      _ = (W₂ / (1 + |(k : ℝ)| ^ p)) *
            ∑ r ∈ Sk, (zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (W₂ / (1 + |(k : ℝ)| ^ p)) *
            (Real.log (48 * (|(k : ℝ)| + 5) ^ 2) / Real.log (19 / 16)) := by
          gcongr
          exact sum_zeroOrder_unit_interval_le k Sk hSk
      _ ≤ (W₂ / (1 + |(k : ℝ)| ^ p)) * (C * (|(k : ℝ)| + 5) ^ ε) := by
          gcongr
          dsimp only [C]
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (log_48_mul_sq_le_rpow (abs_nonneg _) hε) hlog_pos.le
      _ = W₂ * C * (|(k : ℝ)| + 5) ^ ε / (1 + |(k : ℝ)| ^ p) := by ring
  calc
    ∑ k ∈ K, ∑ r ∈ S with bucket r = k,
        (zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) / (1 + |r| ^ p)
      ≤ ∑ k ∈ K, W₂ * C * (|(k : ℝ)| + 5) ^ ε / (1 + |(k : ℝ)| ^ p) :=
        Finset.sum_le_sum hfiber
    _ ≤ ∑' k : ℤ, W₂ * C * (|(k : ℝ)| + 5) ^ ε / (1 + |(k : ℝ)| ^ p) :=
        hmaj_int.sum_le_tsum K (fun _ _ => by positivity)

/-- **Main Theorem (Hypothesis 2a, Unconditional):**
The critical-line zero multiplicities of `riemannZeta` are unconditionally summable against
`1 / (1 + r ^ 2)`. -/
theorem summable_zeroOrder_div_one_add_sq :
    Summable (fun r : ℝ => (zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) / (1 + r ^ 2)) := by
  refine (summable_zeroOrder_div_one_add_rpow (p := 2) (by norm_num)).congr fun r => ?_
  have hsq : |r| ^ (2 : ℝ) = r ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [hsq]

end HilbertPolya
