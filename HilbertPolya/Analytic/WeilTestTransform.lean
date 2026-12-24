import Challenge
import HilbertPolya.Analytic.WeilGNSOperator
import HilbertPolya.Analytic.ArchKernZetaBounds

/-!
# `HilbertPolya.Analytic.WeilTestTransform`

Mellin/Fourier transform regularity for compactly supported Weil test functions.
-/

open Complex MeasureTheory Filter Metric
open scoped Topology BigOperators FourierTransform Real

namespace HilbertPolya

/-! ### Section 1: Test-Function Bilateral Mellin Transform `weilPhi` and Basic Identities -/

section BasicIdentities

/-- Bilateral Mellin / Laplace test-function transform associated to `f : ℝ → ℂ`:
`weilPhi f s = poleEval f (1 / 2 - s) * star (poleEval f (star s - 1 / 2))`.
On the critical line `s = 1 / 2 + i r`, this evaluates to `‖fourierEval f r‖ ^ 2` for every
complex-valued `f : ℝ → ℂ`, while `weilPhi f 1 + weilPhi f 0 = zetaPoleTerm f f`. -/
noncomputable def weilPhi (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  poleEval f (1 / 2 - s) * star (poleEval f (star s - 1 / 2))

/-- Conjugating `poleEval f s` conjugates `f` and `s` inside the integral. -/
private theorem star_poleEval (f : ℝ → ℂ) (s : ℂ) :
    star (poleEval f s) = poleEval (fun u : ℝ => star (f u)) (star s) := by
  unfold poleEval
  change (starRingEnd ℂ) (∫ u : ℝ, f u * Complex.exp (s * (u : ℂ))) =
    ∫ u : ℝ, (starRingEnd ℂ) (f u) * Complex.exp ((starRingEnd ℂ) s * (u : ℂ))
  rw [← integral_conj]
  congr 1 with u
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

/-- Explicit entire-factor formula for `weilPhi`:
`weilPhi f s = poleEval f (1 / 2 - s) * poleEval (star ∘ f) (s - 1 / 2)`. -/
private theorem weilPhi_eq_mul_poleEval_star (f : ℝ → ℂ) (s : ℂ) :
    weilPhi f s = poleEval f (1 / 2 - s) * poleEval (fun u : ℝ => star (f u)) (s - 1 / 2) := by
  unfold weilPhi
  rw [star_poleEval]
  have harg : star (star s - (1 / 2 : ℂ)) = s - 1 / 2 := by
    simp [star_sub]
  rw [harg]

/-- Critical-line evaluation: `weilPhi f (1/2 + i r) = ‖fourierEval f r‖ ^ 2` for every `f : ℝ → ℂ`. -/
theorem weilPhi_critLine (f : ℝ → ℂ) (r : ℝ) :
    weilPhi f ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) = ((‖fourierEval f r‖ ^ 2 : ℝ) : ℂ) := by
  unfold weilPhi fourierEval
  have h1 : (1 / 2 : ℂ) - ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) = -(r : ℂ) * Complex.I := by ring
  have h2 : star ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) - (1 / 2 : ℂ) = -(r : ℂ) * Complex.I := by
    simp only [star_add, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
    rw [hhalf]
    ring
  rw [h1, h2, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Pole-term evaluation at `s = 1` and `s = 0`: `weilPhi f 1 + weilPhi f 0 = zetaPoleTerm f f`. -/
theorem weilPhi_one_add_zero (f : ℝ → ℂ) :
    weilPhi f 1 + weilPhi f 0 = zetaPoleTerm f f := by
  unfold weilPhi zetaPoleTerm
  have h1a : (1 / 2 : ℂ) - 1 = -1 / 2 := by ring
  have h1b : star (1 : ℂ) - (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  have h0a : (1 / 2 : ℂ) - 0 = (1 / 2 : ℂ) := by ring
  have h0b : star (0 : ℂ) - (1 / 2 : ℂ) = -1 / 2 := by norm_num
  rw [h1a, h1b, h0a, h0b, add_comm]

/-- Reflection symmetry under `s ↦ 1 - s`: `weilPhi f (1 - s) = star (weilPhi f (star s))`. -/
theorem weilPhi_one_sub (f : ℝ → ℂ) (s : ℂ) :
    weilPhi f (1 - s) = star (weilPhi f (star s)) := by
  unfold weilPhi
  rw [star_mul, star_star]
  have h1 : (1 / 2 : ℂ) - (1 - s) = s - 1 / 2 := by ring
  have h2 : star (1 - s) - (1 / 2 : ℂ) = (1 / 2 : ℂ) - star s := by
    simp only [star_sub, star_one]
    ring
  have h3 : star (star s) - (1 / 2 : ℂ) = s - 1 / 2 := by rw [star_star]
  rw [h1, h2, h3, mul_comm]

/-- Every compactly supported function has `tsupport f ⊆ [-L, L]` for some `L > 0`. -/
private theorem exists_support_Icc {f : ℝ → ℂ} (hsupp : HasCompactSupport f) :
    ∃ L : ℝ, 0 < L ∧ tsupport f ⊆ Set.Icc (-L) L := by
  rcases hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ) with ⟨R, hR⟩
  refine ⟨max R 0 + 1, by positivity, fun x hx => ?_⟩
  have hx' : |x| ≤ R := by
    have := hR hx
    simpa [Metric.mem_closedBall, Real.dist_eq] using this
  exact abs_le.mp (le_trans hx' (by linarith [le_max_left R 0]))

/-- `poleEval f` is entire for every continuous compactly supported function `f : ℝ → ℂ`. -/
private theorem differentiable_poleEval {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) : Differentiable ℂ (poleEval f) := by
  obtain ⟨L, hLpos, hL⟩ := exists_support_Icc hf_supp
  have hf_out : ∀ u : ℝ, u ∉ Set.Icc (-L) L → f u = 0 := fun u hu => by
    by_contra hfu
    exact hu (hL (subset_tsupport f hfu))
  intro s₀
  let F : ℂ → ℝ → ℂ := fun s u => f u * Complex.exp (s * (u : ℂ))
  let F' : ℂ → ℝ → ℂ := fun s u => f u * (u : ℂ) * Complex.exp (s * (u : ℂ))
  let bound : ℝ → ℝ := fun u => ‖f u‖ * |u| * Real.exp ((‖s₀‖ + 1) * L)
  have hF_cont : ∀ s : ℂ, Continuous (F s) := fun s => hf_cont.mul (by fun_prop)
  have hF_supp : ∀ s : ℂ, HasCompactSupport (F s) := fun s => hf_supp.mul_right
  have hF'_cont : Continuous (F' s₀) := (hf_cont.mul Complex.continuous_ofReal).mul (by fun_prop)
  have hbound_cont : Continuous bound :=
    (hf_cont.norm.mul continuous_abs).mul continuous_const
  have hbound_supp : HasCompactSupport bound := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -L) (b := L)) ?_
    intro u hu
    rw [Function.mem_support] at hu
    by_contra hout
    exact hu (by simp [bound, hf_out u hout])
  have hbound_int : Integrable bound := hbound_cont.integrable_of_hasCompactSupport hbound_supp
  have hderiv : ∀ᵐ u ∂volume, ∀ s ∈ ball s₀ 1, HasDerivAt (fun z => F z u) (F' s u) s := by
    refine Eventually.of_forall fun u s _ => ?_
    have hmul : HasDerivAt (fun z : ℂ => z * (u : ℂ)) (u : ℂ) s := by
      simpa using (hasDerivAt_id s).mul_const (u : ℂ)
    have hexp : HasDerivAt (fun z : ℂ => Complex.exp (z * (u : ℂ)))
        (Complex.exp (s * (u : ℂ)) * (u : ℂ)) s := hmul.cexp
    have hfull := hexp.const_mul (f u)
    convert hfull using 1
    dsimp [F']
    ring
  have hle : ∀ᵐ u ∂volume, ∀ s ∈ ball s₀ 1, ‖F' s u‖ ≤ bound u := by
    refine Eventually.of_forall fun u s hs => ?_
    by_cases hu : u ∈ Set.Icc (-L) L
    · have habs_u : |u| ≤ L := abs_le.mpr hu
      have hs_norm : ‖s‖ ≤ ‖s₀‖ + 1 := by
        have hdist : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        have htri : ‖s‖ ≤ ‖s - s₀‖ + ‖s₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (s - s₀) s₀
        linarith
      have hre_le : (s * (u : ℂ)).re ≤ (‖s₀‖ + 1) * L := by
        have h1 : (s * (u : ℂ)).re = s.re * u := by simp
        rw [h1]
        calc
          s.re * u ≤ |s.re * u| := le_abs_self _
          _ = |s.re| * |u| := abs_mul _ _
          _ ≤ ‖s‖ * L := mul_le_mul (Complex.abs_re_le_norm s) habs_u (abs_nonneg _) (norm_nonneg _)
          _ ≤ (‖s₀‖ + 1) * L := mul_le_mul_of_nonneg_right hs_norm hLpos.le
      dsimp [F', bound]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre_le) (by positivity)
    · simp only [F', bound, hf_out u hu, zero_mul, norm_zero, le_refl]
  have hmain :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s₀ zero_lt_one)
      (Eventually.of_forall fun s => (hF_cont s).aestronglyMeasurable)
      ((hF_cont s₀).integrable_of_hasCompactSupport (hF_supp s₀))
      hF'_cont.aestronglyMeasurable hle hbound_int hderiv
  exact hmain.2.differentiableAt

/-- `weilPhi f` is an entire function of `s ∈ ℂ` for every `IsCc2Test f`. -/
theorem weilPhi_entire {f : ℝ → ℂ} (hf : IsCc2Test f) : Differentiable ℂ (weilPhi f) := by
  have hcont : Continuous f := hf.1.continuous
  have hcont_star : Continuous (fun u : ℝ => star (f u)) := continuous_star.comp hcont
  have hsupp_star : HasCompactSupport (fun u : ℝ => star (f u)) :=
    hf.2.comp_left (star_zero ℂ)
  have hd1 : Differentiable ℂ (poleEval f) := differentiable_poleEval hcont hf.2
  have hd2 : Differentiable ℂ (poleEval (fun u : ℝ => star (f u))) :=
    differentiable_poleEval hcont_star hsupp_star
  have heq : weilPhi f = fun s : ℂ =>
      poleEval f (1 / 2 - s) * poleEval (fun u : ℝ => star (f u)) (s - 1 / 2) := by
    ext s
    exact weilPhi_eq_mul_poleEval_star f s
  rw [heq]
  exact (hd1.comp ((differentiable_const (1 / 2 : ℂ)).sub differentiable_id)).mul
    (hd2.comp (differentiable_id.sub (differentiable_const (1 / 2 : ℂ))))

end BasicIdentities

/-! ### Section 2: Two Integrations by Parts and Rapid Vertical-Strip Decay -/

section StripDecay

/-- Single integration by parts for `poleEval f`:
`s * poleEval f s = - poleEval (deriv f) s` for every `C_c^1(ℝ, ℂ)` function `f`. -/
private theorem s_mul_poleEval_eq_neg_poleEval_deriv {f : ℝ → ℂ}
    (hf1 : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) (s : ℂ) :
    s * poleEval f s = -poleEval (deriv f) s := by
  have hdiff : Differentiable ℝ f := hf1.differentiable (by norm_num)
  have hcont_f : Continuous f := hf1.continuous
  have hcont_df : Continuous (deriv f) := (contDiff_one_iff_deriv.mp hf1).2
  obtain ⟨L, hLpos, hL⟩ := exists_support_Icc hsupp
  have hf_out : ∀ x, x ∉ Set.Icc (-L) L → f x = 0 := fun x hx => by
    by_contra hfx
    exact hx (hL (subset_tsupport f hfx))
  have hdf_out : ∀ x, x ∉ Set.Icc (-L) L → deriv f x = 0 := fun x hx => by
    have hnot : x ∉ tsupport (deriv f) := fun hmem => hx (hL (tsupport_deriv_subset hmem))
    exact image_eq_zero_of_notMem_tsupport hnot
  let a : ℝ := -(L + 1)
  let b : ℝ := L + 1
  have hab : a ≤ b := by dsimp [a, b]; linarith
  let e : ℝ → ℂ := fun x => Complex.exp (s * (x : ℂ))
  have he_deriv : ∀ x : ℝ, HasDerivAt e (s * e x) x := by
    intro x
    have hlin : HasDerivAt (fun y : ℝ => s * (y : ℂ)) s x := by
      have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      simpa using h1.const_mul s
    simpa [e, mul_comm] using hlin.cexp
  have hprod_deriv : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => f y * e y) (deriv f x * e x + f x * (s * e x)) x :=
    fun x => (hdiff x).hasDerivAt.mul (he_deriv x)
  have hcont_e : Continuous e := by fun_prop
  have hcont_g1 : Continuous (fun x : ℝ => deriv f x * e x) := hcont_df.mul hcont_e
  have hcont_g2 : Continuous (fun x : ℝ => f x * (s * e x)) :=
    hcont_f.mul (continuous_const.mul hcont_e)
  have hFTC :
      (∫ x in a..b, (deriv f x * e x + f x * (s * e x))) = f b * e b - f a * e a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hprod_deriv x) ((hcont_g1.add hcont_g2).intervalIntegrable a b)
  have hfb : f b = 0 := hf_out b (by intro h; dsimp [b] at h; linarith [h.2])
  have hfa : f a = 0 := hf_out a (by intro h; dsimp [a] at h; linarith [h.1])
  have hint_zero : (∫ x in a..b, (deriv f x * e x + f x * (s * e x))) = 0 := by
    rw [hFTC, hfb, hfa]
    simp
  have hsplit :
      (∫ x in a..b, deriv f x * e x) + (∫ x in a..b, f x * (s * e x)) = 0 := by
    rw [← intervalIntegral.integral_add (hcont_g1.intervalIntegrable a b)
      (hcont_g2.intervalIntegrable a b)]
    exact hint_zero
  have hint_eq_whole : ∀ g : ℝ → ℂ, (∀ x, x ∉ Set.Icc (-L) L → g x = 0) →
      (∫ x in a..b, g x) = ∫ x : ℝ, g x := by
    intro g hg
    rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
    congr 1 with x
    by_cases hmem : x ∈ Set.Ioc a b
    · simp [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      have hout : x ∉ Set.Icc (-L) L := fun hx =>
        hmem ⟨by dsimp [a]; linarith [hx.1], by dsimp [b]; linarith [hx.2]⟩
      exact (hg x hout).symm
  have h1_whole : (∫ x in a..b, deriv f x * e x) = poleEval (deriv f) s :=
    hint_eq_whole _ fun x hx => by rw [hdf_out x hx, zero_mul]
  have h2_whole : (∫ x in a..b, f x * (s * e x)) = s * poleEval f s := by
    rw [hint_eq_whole _ fun x hx => by rw [hf_out x hx, zero_mul]]
    unfold poleEval
    rw [← integral_const_mul]
    congr 1 with x
    dsimp [e]
    ring
  rw [h1_whole, h2_whole] at hsplit
  linear_combination hsplit

/-- Two integrations by parts for `poleEval f` when `f ∈ C_c^2(ℝ, ℂ)`:
`s ^ 2 * poleEval f s = poleEval (deriv (deriv f)) s`. -/
private theorem sq_mul_poleEval_eq_poleEval_deriv2 {f : ℝ → ℂ} (hf : IsCc2Test f) (s : ℂ) :
    s ^ 2 * poleEval f s = poleEval (deriv (deriv f)) s := by
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by norm_num)
  have hdf1 : ContDiff ℝ 1 (deriv f) := by
    have h2 : ContDiff ℝ (1 + 1) f := hf.1
    exact (contDiff_succ_iff_deriv.mp h2).2.2
  have h1 := s_mul_poleEval_eq_neg_poleEval_deriv hf1 hf.2 s
  have h2 := s_mul_poleEval_eq_neg_poleEval_deriv hdf1 hf.2.deriv s
  calc
    s ^ 2 * poleEval f s = s * (s * poleEval f s) := by ring
    _ = s * (-poleEval (deriv f) s) := by rw [h1]
    _ = -(s * poleEval (deriv f) s) := by ring
    _ = poleEval (deriv (deriv f)) s := by rw [h2, neg_neg]

/-- Uniform vertical-strip bound for `poleEval g` when `g` is continuous and compactly supported. -/
private theorem norm_poleEval_le_strip {g : ℝ → ℂ} (hg_cont : Continuous g)
    {L A : ℝ} (hsupp : tsupport g ⊆ Set.Icc (-L) L) {s : ℂ} (hs : |s.re| ≤ A) :
    ‖poleEval g s‖ ≤ Real.exp (|A| * L) * ∫ u : ℝ, ‖g u‖ := by
  unfold poleEval
  have hg_supp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (subset_trans (subset_tsupport g) hsupp)
  have hint : Integrable (fun u : ℝ => ‖g u‖) :=
    hg_cont.norm.integrable_of_hasCompactSupport hg_supp.norm
  have hg_out : ∀ u : ℝ, u ∉ Set.Icc (-L) L → g u = 0 := fun u hu => by
    by_contra hgu
    exact hu (hsupp (subset_tsupport g hgu))
  calc
    ‖∫ u : ℝ, g u * Complex.exp (s * (u : ℂ))‖ ≤
        ∫ u : ℝ, ‖g u * Complex.exp (s * (u : ℂ))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, Real.exp (|A| * L) * ‖g u‖ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hint.const_mul _) (Eventually.of_forall fun u => ?_)
        dsimp only
        by_cases hu : u ∈ Set.Icc (-L) L
        · have habs_u : |u| ≤ L := abs_le.mpr hu
          have hre_le : (s * (u : ℂ)).re ≤ |A| * L := by
            have h1 : (s * (u : ℂ)).re = s.re * u := by simp
            rw [h1]
            calc
              s.re * u ≤ |s.re * u| := le_abs_self _
              _ = |s.re| * |u| := abs_mul _ _
              _ ≤ |A| * L := mul_le_mul (le_trans hs (le_abs_self A)) habs_u
                  (abs_nonneg _) (abs_nonneg _)
          rw [norm_mul, Complex.norm_exp, mul_comm]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre_le) (norm_nonneg _)
        · simp [hg_out u hu]
    _ = Real.exp (|A| * L) * ∫ u : ℝ, ‖g u‖ := integral_const_mul _ _

/-- Uniform `O(1 / (1 + s.im ^ 2))` strip bound on `poleEval f` for `IsCc2Test f`. -/
private theorem exists_poleEval_strip_bound {f : ℝ → ℂ} (hf : IsCc2Test f) (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, |s.re| ≤ A → ‖poleEval f s‖ ≤ C / (1 + s.im ^ 2) := by
  obtain ⟨L, hLpos, hL⟩ := exists_support_Icc hf.2
  have hcont_f : Continuous f := hf.1.continuous
  have hdf1 : ContDiff ℝ 1 (deriv f) := by
    have h2 : ContDiff ℝ (1 + 1) f := hf.1
    exact (contDiff_succ_iff_deriv.mp h2).2.2
  have hcont_d2f : Continuous (deriv (deriv f)) := (contDiff_one_iff_deriv.mp hdf1).2
  have hsupp_d2f : tsupport (deriv (deriv f)) ⊆ Set.Icc (-L) L :=
    subset_trans tsupport_deriv_subset (subset_trans tsupport_deriv_subset hL)
  let C₀ : ℝ := Real.exp (|A| * L) * ∫ u : ℝ, ‖f u‖
  let C₂ : ℝ := Real.exp (|A| * L) * ∫ u : ℝ, ‖deriv (deriv f) u‖
  have hC₀ : 0 ≤ C₀ := mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => norm_nonneg _)
  have hC₂ : 0 ≤ C₂ := mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => norm_nonneg _)
  refine ⟨C₀ + C₂, add_nonneg hC₀ hC₂, fun s hs => ?_⟩
  have h0 : ‖poleEval f s‖ ≤ C₀ := norm_poleEval_le_strip hcont_f hL hs
  have h2 : s.im ^ 2 * ‖poleEval f s‖ ≤ C₂ := by
    have him_le : s.im ^ 2 ≤ ‖s‖ ^ 2 := by
      rw [← sq_abs s.im]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm s) 2
    calc
      s.im ^ 2 * ‖poleEval f s‖ ≤ ‖s‖ ^ 2 * ‖poleEval f s‖ :=
        mul_le_mul_of_nonneg_right him_le (norm_nonneg _)
      _ = ‖s ^ 2 * poleEval f s‖ := by rw [norm_mul, norm_pow]
      _ = ‖poleEval (deriv (deriv f)) s‖ := by rw [sq_mul_poleEval_eq_poleEval_deriv2 hf s]
      _ ≤ C₂ := norm_poleEval_le_strip hcont_d2f hsupp_d2f hs
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + s.im ^ 2)]
  nlinarith

/-- Rapid `O(1 / (1 + s.im ^ 2) ^ 2)` decay of `weilPhi f` on every vertical strip `|s.re| ≤ A`. -/
theorem exists_weilPhi_strip_bound {f : ℝ → ℂ} (hf : IsCc2Test f) (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, |s.re| ≤ A →
      ‖weilPhi f s‖ ≤ C / (1 + s.im ^ 2) ^ 2 := by
  obtain ⟨C₁, hC₁, hbound⟩ := exists_poleEval_strip_bound hf (|A| + 1 / 2)
  refine ⟨C₁ ^ 2, sq_nonneg C₁, fun s hs => ?_⟩
  have hre1 : |(1 / 2 - s).re| ≤ |A| + 1 / 2 := by
    have h : (1 / 2 - s).re = 1 / 2 - s.re := by simp
    rw [h]
    calc
      |1 / 2 - s.re| ≤ |1 / 2| + |s.re| := abs_sub _ _
      _ ≤ 1 / 2 + A := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
      _ ≤ |A| + 1 / 2 := by linarith [le_abs_self A]
  have hre2 : |(star s - 1 / 2).re| ≤ |A| + 1 / 2 := by
    have h : (star s - 1 / 2).re = s.re - 1 / 2 := by simp
    rw [h]
    calc
      |s.re - 1 / 2| ≤ |s.re| + |1 / 2| := abs_sub _ _
      _ ≤ A + 1 / 2 := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
      _ ≤ |A| + 1 / 2 := by linarith [le_abs_self A]
  have him1 : (1 / 2 - s).im ^ 2 = s.im ^ 2 := by
    have h : (1 / 2 - s).im = -s.im := by simp
    rw [h, neg_sq]
  have him2 : (star s - 1 / 2).im ^ 2 = s.im ^ 2 := by
    have h : (star s - 1 / 2).im = -s.im := by simp
    rw [h, neg_sq]
  have hb1 : ‖poleEval f (1 / 2 - s)‖ ≤ C₁ / (1 + s.im ^ 2) := by
    simpa [him1] using hbound (1 / 2 - s) hre1
  have hb2 : ‖poleEval f (star s - 1 / 2)‖ ≤ C₁ / (1 + s.im ^ 2) := by
    simpa [him2] using hbound (star s - 1 / 2) hre2
  unfold weilPhi
  rw [norm_mul, norm_star]
  calc
    ‖poleEval f (1 / 2 - s)‖ * ‖poleEval f (star s - 1 / 2)‖ ≤
        (C₁ / (1 + s.im ^ 2)) * (C₁ / (1 + s.im ^ 2)) :=
      mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
    _ = C₁ ^ 2 / (1 + s.im ^ 2) ^ 2 := by rw [div_mul_div_comm, ← sq, ← sq]

end StripDecay

/-! ### Section 3: Laplace Identity and Fourier Inversion for `weilPhi` -/

section LaplaceAndFourierInversion

/-- Exact bilateral Laplace representation of `weilPhi f` in terms of `shiftCorr f f`:
`weilPhi f s = ∫ t, shiftCorr f f t * exp ((1 / 2 - s) * t)`. -/
theorem weilPhi_eq_laplace_shiftCorr {f : ℝ → ℂ} (hf : IsCc2Test f) (s : ℂ) :
    weilPhi f s = ∫ t : ℝ, shiftCorr f f t * Complex.exp ((1 / 2 - s) * (t : ℂ)) := by
  obtain ⟨L, hLpos, hL⟩ := exists_support_Icc hf.2
  have hf_out : ∀ x, x ∉ Set.Icc (-L) L → f x = 0 := fun x hx => by
    by_contra hfx
    exact hx (hL (subset_tsupport f hfx))
  set w : ℂ := 1 / 2 - s
  have hprod :
      weilPhi f s =
        ∫ u : ℝ, ∫ v : ℝ, f v * star (f u) * Complex.exp (w * ((v : ℂ) - (u : ℂ))) := by
    rw [weilPhi_eq_mul_poleEval_star]
    unfold poleEval
    have hw : s - 1 / 2 = -w := by dsimp [w]; ring
    rw [hw, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    have hexp : Complex.exp (w * (v : ℂ)) * Complex.exp (-w * (u : ℂ)) =
        Complex.exp (w * ((v : ℂ) - (u : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc
      f v * Complex.exp (w * (v : ℂ)) * (star (f u) * Complex.exp (-w * (u : ℂ))) =
          f v * star (f u) * (Complex.exp (w * (v : ℂ)) * Complex.exp (-w * (u : ℂ))) := by ring
      _ = f v * star (f u) * Complex.exp (w * ((v : ℂ) - (u : ℂ))) := by rw [hexp]
  rw [hprod]
  have hshift :
      (∫ u : ℝ, ∫ v : ℝ, f v * star (f u) * Complex.exp (w * ((v : ℂ) - (u : ℂ)))) =
        ∫ u : ℝ, ∫ t : ℝ, f (u + t) * star (f u) * Complex.exp (w * (t : ℂ)) := by
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [← integral_add_right_eq_self
      (fun v : ℝ => f v * star (f u) * Complex.exp (w * ((v : ℂ) - (u : ℂ)))) u]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    have harg : (((t + u : ℝ) : ℂ) - (u : ℂ)) = (t : ℂ) := by push_cast; ring
    rw [harg, add_comm t u]
  rw [hshift]
  let K : ℝ → ℝ → ℂ := fun u t => f (u + t) * star (f u) * Complex.exp (w * (t : ℂ))
  have hK_cont : Continuous (Function.uncurry K) := by
    have hf_cont : Continuous f := hf.1.continuous
    change Continuous (fun p : ℝ × ℝ => f (p.1 + p.2) * star (f p.1) * Complex.exp (w * (p.2 : ℂ)))
    exact ((hf_cont.comp (continuous_fst.add continuous_snd)).mul
      (continuous_star.comp (hf_cont.comp continuous_fst))).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
  have hK_supp : HasCompactSupport (Function.uncurry K) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -L) (b := L)).prod (isCompact_Icc (a := -(2 * L)) (b := 2 * L))) ?_
    rintro ⟨u, t⟩ hne
    rw [Function.mem_support] at hne
    have hu : u ∈ Set.Icc (-L) L := by
      by_contra hout
      exact hne (by simp [K, hf_out u hout])
    have hut : u + t ∈ Set.Icc (-L) L := by
      by_contra hout
      exact hne (by simp [K, hf_out (u + t) hout])
    refine ⟨hu, ?_, ?_⟩ <;> linarith [hu.1, hu.2, hut.1, hut.2]
  have hK_int : Integrable (Function.uncurry K) (volume.prod volume) :=
    hK_cont.integrable_of_hasCompactSupport hK_supp
  change (∫ u : ℝ, ∫ t : ℝ, K u t) = ∫ t : ℝ, shiftCorr f f t * Complex.exp (w * (t : ℂ))
  rw [integral_integral_swap hK_int]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp [K, shiftCorr]
  exact integral_mul_const _ _

/-- `shiftCorr f f` vanishes outside `[-2 L, 2 L]` whenever `tsupport f ⊆ [-L, L]`. -/
private theorem shiftCorr_eq_zero_of_gt_two_mul {f : ℝ → ℂ} {L t : ℝ}
    (hsupp : tsupport f ⊆ Set.Icc (-L) L) (ht : 2 * L < |t|) :
    shiftCorr f f t = 0 := by
  unfold shiftCorr
  have hf_out : ∀ x, x ∉ Set.Icc (-L) L → f x = 0 := fun x hx => by
    by_contra hfx
    exact hx (hsupp (subset_tsupport f hfx))
  have hzero : ∀ u : ℝ, f (u + t) * star (f u) = 0 := fun u => by
    by_cases hu : u ∈ Set.Icc (-L) L
    · have hut : u + t ∉ Set.Icc (-L) L := fun hmem => by
        have h1 : t ≤ 2 * L := by linarith [hu.1, hmem.2]
        have h2 : -t ≤ 2 * L := by linarith [hu.2, hmem.1]
        have habs : |t| ≤ 2 * L := abs_le.mpr ⟨by linarith, h1⟩
        linarith
      rw [hf_out (u + t) hut, zero_mul]
    · rw [hf_out u hu, star_zero, mul_zero]
  simp_rw [hzero]
  simp

/-- `shiftCorr f f` has compact support for every `IsCc2Test f`. -/
private theorem hasCompactSupport_shiftCorr {f : ℝ → ℂ} (hf : IsCc2Test f) :
    HasCompactSupport (shiftCorr f f) := by
  obtain ⟨L, _, hL⟩ := exists_support_Icc hf.2
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(2 * L)) (b := 2 * L)) ?_
  intro t ht
  rw [Function.mem_support] at ht
  by_contra hout
  have hgt : 2 * L < |t| := by
    by_contra hle
    exact hout (abs_le.mp (not_lt.mp hle))
  exact ht (shiftCorr_eq_zero_of_gt_two_mul hL hgt)

/-- `shiftCorr f f` is continuous on `ℝ` for every `IsCc2Test f`. -/
private theorem continuous_shiftCorr {f : ℝ → ℂ} (hf : IsCc2Test f) :
    Continuous (shiftCorr f f) := by
  have hf_cont : Continuous f := hf.1.continuous
  obtain ⟨M, hM⟩ := hf_cont.bounded_above_of_compact_support hf.2
  refine continuous_of_dominated (bound := fun u : ℝ => M * ‖f u‖)
    (fun t => ((hf_cont.comp (continuous_id.add continuous_const)).mul
      (continuous_star.comp hf_cont)).aestronglyMeasurable)
    (fun t => Eventually.of_forall fun u => ?_)
    ((hf_cont.norm.integrable_of_hasCompactSupport hf.2.norm).const_mul M)
    (Eventually.of_forall fun u =>
      (hf_cont.comp (continuous_const.add continuous_id)).mul continuous_const)
  rw [norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_right (hM (u + t)) (norm_nonneg _)

/-- Helper: `t ↦ C / (1 + t ^ 2) ^ 2` is integrable on `ℝ`. -/
private theorem integrable_const_div_one_add_sq_sq (C : ℝ) :
    Integrable (fun t : ℝ => C / (1 + t ^ 2) ^ 2) := by
  have hbase : Integrable (fun t : ℝ => |C| * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul |C|
  have hcont : Continuous (fun t : ℝ => C / (1 + t ^ 2) ^ 2) :=
    continuous_const.div ((continuous_const.add (continuous_pow 2)).pow 2)
      (fun t => ne_of_gt (by positivity : (0 : ℝ) < (1 + t ^ 2) ^ 2))
  refine hbase.mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  have h1 : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hpos), div_eq_mul_inv]
  have hle : ((1 + t ^ 2) ^ 2)⁻¹ ≤ (1 + t ^ 2)⁻¹ :=
    inv_anti₀ hpos (by nlinarith)
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg C)

/-- Helper: `t ↦ C * (1 + |t|) / (1 + t ^ 2) ^ 2` is integrable on `ℝ`. -/
private theorem integrable_linear_div_one_add_sq_sq (C : ℝ) :
    Integrable (fun t : ℝ => C * (1 + |t|) / (1 + t ^ 2) ^ 2) := by
  have hbase : Integrable (fun t : ℝ => (2 * |C|) * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul (2 * |C|)
  have hcont : Continuous (fun t : ℝ => C * (1 + |t|) / (1 + t ^ 2) ^ 2) :=
    (continuous_const.mul (continuous_const.add continuous_abs)).div
      ((continuous_const.add (continuous_pow 2)).pow 2)
      (fun t => ne_of_gt (by positivity : (0 : ℝ) < (1 + t ^ 2) ^ 2))
  refine hbase.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + |t|),
    abs_of_pos (sq_pos_of_pos hpos)]
  have hlin : 1 + |t| ≤ 2 * (1 + t ^ 2) := by
    have hsq : |t| ≤ 1 + t ^ 2 := by
      have := sq_nonneg (|t| - 1)
      have habs : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith
    linarith [sq_nonneg t]
  have hmul : |C| * (1 + |t|) ≤ (2 * |C|) * (1 + t ^ 2) := by
    have := mul_le_mul_of_nonneg_left hlin (abs_nonneg C)
    linarith
  rw [div_le_iff₀ (sq_pos_of_pos hpos)]
  have hrew : (2 * |C|) * (1 + t ^ 2)⁻¹ * (1 + t ^ 2) ^ 2 = (2 * |C|) * (1 + t ^ 2) := by
    field_simp [hpos.ne']
  linarith

/-- Fourier–Laplace inversion for `weilPhi f` on every vertical line `Re s = σ`:
`(1 / (2π)) * ∫ t, weilPhi f (σ + it) * exp ((σ + it - 1/2) * x) = shiftCorr f f x`. -/
theorem fourier_inversion_weilPhi {f : ℝ → ℂ} (hf : IsCc2Test f) (σ x : ℝ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, weilPhi f ((σ : ℂ) + (t : ℂ) * Complex.I) *
        Complex.exp ((((σ : ℂ) + (t : ℂ) * Complex.I) - 1 / 2) * (x : ℂ)) =
      shiftCorr f f x := by
  let g : ℝ → ℂ := fun u => shiftCorr f f u * Complex.exp (((1 / 2 - σ : ℝ) : ℂ) * (u : ℂ))
  have hg_cont : Continuous g :=
    (continuous_shiftCorr hf).mul (by fun_prop)
  have hg_supp : HasCompactSupport g := (hasCompactSupport_shiftCorr hf).mul_right
  have hg_int : Integrable g := hg_cont.integrable_of_hasCompactSupport hg_supp
  have hFg_eq : ∀ w : ℝ, 𝓕 g w = weilPhi f ((σ : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I) := by
    intro w
    rw [Real.fourier_real_eq_integral_exp_smul, weilPhi_eq_laplace_shiftCorr hf]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    change Complex.exp (((-2 * Real.pi * u * w : ℝ) : ℂ) * Complex.I) *
        (shiftCorr f f u * Complex.exp (((1 / 2 - σ : ℝ) : ℂ) * (u : ℂ))) =
      shiftCorr f f u * Complex.exp ((1 / 2 - ((σ : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I)) * (u : ℂ))
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hFg_cont : Continuous (𝓕 g) := by
    have h : 𝓕 g = fun w : ℝ => weilPhi f ((σ : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I) :=
      funext hFg_eq
    rw [h]
    exact (weilPhi_entire hf).continuous.comp (by fun_prop)
  obtain ⟨C, hC, hstrip⟩ := exists_weilPhi_strip_bound hf |σ|
  have hFg_int : Integrable (𝓕 g) := by
    have hdom : Integrable (fun w : ℝ => C / (1 + (2 * Real.pi * w) ^ 2) ^ 2) :=
      (integrable_const_div_one_add_sq_sq C).comp_mul_left' (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    refine hdom.mono' hFg_cont.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [hFg_eq w]
    have hre : |((σ : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I).re| ≤ |σ| := by simp
    have him : ((σ : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I).im = 2 * Real.pi * w := by simp
    simpa [him] using hstrip _ hre
  have hinv := congrFun (hg_cont.fourierInv_fourier_eq hg_int hFg_int) x
  rw [Real.fourierInv_eq'] at hinv
  simp_rw [hFg_eq] at hinv
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hchange :
      (∫ w : ℝ, Complex.exp (((2 * Real.pi * inner ℝ w x : ℝ) : ℂ) * Complex.I) •
          weilPhi f ((σ : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I)) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t : ℝ, weilPhi f ((σ : ℂ) + (t : ℂ) * Complex.I) *
            Complex.exp ((t : ℂ) * Complex.I * (x : ℂ)) := by
    let H : ℝ → ℂ := fun t =>
      weilPhi f ((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I * (x : ℂ))
    have h1 :
        (∫ w : ℝ, Complex.exp (((2 * Real.pi * inner ℝ w x : ℝ) : ℂ) * Complex.I) •
            weilPhi f ((σ : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I)) =
          ∫ w : ℝ, H (2 * Real.pi * w) := by
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only [H]
      have hinner : inner ℝ w x = w * x := by
        change x * (starRingEnd ℝ) w = w * x
        simp [mul_comm]
      rw [hinner, smul_eq_mul, mul_comm]
      congr 2
      push_cast
      ring
    rw [h1, MeasureTheory.Measure.integral_comp_mul_left H (2 * Real.pi),
      abs_of_pos (inv_pos.mpr h2pi_pos), Complex.real_smul, one_div]
  rw [hchange] at hinv
  have hmul_exp :
      Complex.exp (((σ : ℂ) - 1 / 2) * (x : ℂ)) * g x = shiftCorr f f x := by
    dsimp [g]
    rw [mul_left_comm, ← Complex.exp_add]
    have hzero : ((σ : ℂ) - 1 / 2) * (x : ℂ) + ((1 / 2 - σ : ℝ) : ℂ) * (x : ℂ) = 0 := by
      push_cast; ring
    rw [hzero, Complex.exp_zero, mul_one]
  rw [← hmul_exp, ← hinv]
  conv_rhs =>
    rw [← mul_assoc,
      mul_comm (Complex.exp (((σ : ℂ) - 1 / 2) * (x : ℂ))) (((1 / (2 * Real.pi) : ℝ) : ℂ)),
      mul_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

end LaplaceAndFourierInversion

/-! ### Section 4: Prime-Side Vertical Integral = Exact Finite von Mangoldt Sum -/

section PrimeSideIntegral

/-- Norm invariance of von Mangoldt `LSeries.term` along the vertical line `Re s = 2`. -/
private theorem norm_LSeries_term_vonMangoldt_two_add (n : ℕ) (t : ℝ) :
    ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))
      (2 + (t : ℂ) * Complex.I) n‖ =
    ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ := by
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  · simp only [LSeries.term, hn, ↓reduceIte, norm_div]
    rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    have hre : (2 + (t : ℂ) * Complex.I).re = (2 : ℂ).re := by simp
    rw [hre]

/-- Exact prime-side vertical integral at `Re s = 2`:
`(1 / (2π)) * ∫ t, (weilPhi f (2 + it) + weilPhi f (-1 - it)) * logDeriv riemannZeta (2 + it)`
equals `- ∑ n ∈ Icc 2 ⌈exp (2 * supportRadius f)⌉₊, (Λ(n) / √n) * (shiftCorr f f (log n) + shiftCorr f f (-log n))`. -/
theorem prime_vertical_integral_eq_sum {f : ℝ → ℂ} (hf : IsCc2Test f) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, (weilPhi f (2 + (t : ℂ) * Complex.I) + weilPhi f (-1 - (t : ℂ) * Complex.I)) *
        logDeriv riemannZeta (2 + (t : ℂ) * Complex.I) =
      - ∑ n ∈ Finset.Icc 2 (Nat.ceil (Real.exp (2 * supportRadius f))),
          ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
            (shiftCorr f f (Real.log (n : ℝ)) + shiftCorr f f (-Real.log (n : ℝ))) := by
  let W : ℝ → ℂ := fun t =>
    weilPhi f (2 + (t : ℂ) * Complex.I) + weilPhi f (-1 - (t : ℂ) * Complex.I)
  obtain ⟨C, hC, hstrip⟩ := exists_weilPhi_strip_bound hf 2
  have hW_bound : ∀ t : ℝ, ‖W t‖ ≤ (2 * C) / (1 + t ^ 2) ^ 2 := by
    intro t
    have h1 : ‖weilPhi f (2 + (t : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) ^ 2 := by
      have hre : |(2 + (t : ℂ) * Complex.I).re| ≤ (2 : ℝ) := by simp
      have him : (2 + (t : ℂ) * Complex.I).im = t := by simp
      simpa [him] using hstrip _ hre
    have h2 : ‖weilPhi f (-1 - (t : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) ^ 2 := by
      have hre : |(-1 - (t : ℂ) * Complex.I).re| ≤ (2 : ℝ) := by norm_num
      have him : (-1 - (t : ℂ) * Complex.I).im ^ 2 = t ^ 2 := by
        have : (-1 - (t : ℂ) * Complex.I).im = -t := by simp
        rw [this, neg_sq]
      simpa [him] using hstrip _ hre
    calc
      ‖W t‖ ≤ ‖weilPhi f (2 + (t : ℂ) * Complex.I)‖ + ‖weilPhi f (-1 - (t : ℂ) * Complex.I)‖ :=
        norm_add_le _ _
      _ ≤ C / (1 + t ^ 2) ^ 2 + C / (1 + t ^ 2) ^ 2 := add_le_add h1 h2
      _ = (2 * C) / (1 + t ^ 2) ^ 2 := by ring
  have hW_cont : Continuous W :=
    ((weilPhi_entire hf).continuous.comp (by fun_prop)).add
      ((weilPhi_entire hf).continuous.comp (by fun_prop))
  have hW_int : Integrable W :=
    (integrable_const_div_one_add_sq_sq (2 * C)).mono' hW_cont.aestronglyMeasurable
      (Eventually.of_forall hW_bound)
  -- Express `logDeriv riemannZeta (2 + it) = - ∑' n, LSeries.term ↗Λ (2 + it) n`
  have hlogDeriv : ∀ t : ℝ,
      logDeriv riemannZeta (2 + (t : ℂ) * Complex.I) =
        - ∑' n : ℕ, LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))
          (2 + (t : ℂ) * Complex.I) n := by
    intro t
    have hs : 1 < (2 + (t : ℂ) * Complex.I).re := by simp
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
    rw [logDeriv_apply]
    have hneg : -LSeries (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))
        (2 + (t : ℂ) * Complex.I) =
        deriv riemannZeta (2 + (t : ℂ) * Complex.I) / riemannZeta (2 + (t : ℂ) * Complex.I) := by
      have hL' : LSeries (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))
          (2 + (t : ℂ) * Complex.I) =
          -deriv riemannZeta (2 + (t : ℂ) * Complex.I) / riemannZeta (2 + (t : ℂ) * Complex.I) := hL
      rw [hL', neg_div, neg_neg]
    rw [← hneg]
    rfl
  let F : ℕ → ℝ → ℂ := fun n t =>
    W t * LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))
      (2 + (t : ℂ) * Complex.I) n
  have hterm_norm : ∀ n : ℕ, ∀ t : ℝ,
      ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))
        (2 + (t : ℂ) * Complex.I) n‖ =
      ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ :=
    norm_LSeries_term_vonMangoldt_two_add
  have hF_int : ∀ n : ℕ, Integrable (F n) := by
    intro n
    have hcont_term : Continuous (fun t : ℝ =>
        LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))
          (2 + (t : ℂ) * Complex.I) n) := by
      by_cases hn : n = 0
      · simp [LSeries.term, hn]; exact continuous_const
      · simp only [LSeries.term, hn, ↓reduceIte]
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        have hnRe : 0 < (n : ℂ).re := by
          simpa using Nat.cast_pos (α := ℝ).mpr (Nat.pos_of_ne_zero hn)
        have hpow_cont : Continuous (fun t : ℝ => (n : ℂ) ^ (2 + (t : ℂ) * Complex.I)) :=
          continuous_const.cpow (by fun_prop) (fun _ => Or.inl hnRe)
        have hpow_ne : ∀ t : ℝ, (n : ℂ) ^ (2 + (t : ℂ) * Complex.I) ≠ 0 := fun t => by
          simp [Complex.cpow_eq_zero_iff, hnC]
        exact continuous_const.div hpow_cont hpow_ne
    refine (hW_int.norm.const_mul
      ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖).mono'
      (hW_cont.mul hcont_term).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    dsimp [F]
    rw [norm_mul, hterm_norm n t, mul_comm]
  have hsumm_Λ : Summable (fun n : ℕ =>
      ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖) := by
    have hL2 : LSeriesSummable (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp)
    exact summable_norm_iff.mpr hL2
  have hF_sum : Summable (fun n : ℕ => ∫ t : ℝ, ‖F n t‖) := by
    have heq : (fun n : ℕ => ∫ t : ℝ, ‖F n t‖) = fun n : ℕ =>
        ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ *
          ∫ t : ℝ, ‖W t‖ := by
      ext n
      dsimp [F]
      simp_rw [norm_mul, hterm_norm n, mul_comm (‖W _‖)]
      exact integral_const_mul _ _
    rw [heq]
    exact hsumm_Λ.mul_right _
  have hswap :
      (∫ t : ℝ, W t * logDeriv riemannZeta (2 + (t : ℂ) * Complex.I)) =
        - ∑' n : ℕ, ∫ t : ℝ, F n t := by
    have hpt : (fun t : ℝ => W t * logDeriv riemannZeta (2 + (t : ℂ) * Complex.I)) =
        fun t : ℝ => -(∑' n : ℕ, F n t) := by
      ext t
      rw [hlogDeriv t, mul_neg, ← tsum_mul_left]
    rw [hpt, integral_neg, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  change ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ, W t * logDeriv riemannZeta (2 + (t : ℂ) * Complex.I)) = _
  rw [hswap, mul_neg, ← tsum_mul_left]
  congr 1
  -- Evaluate each `n`-th term via `fourier_inversion_weilPhi`
  have hterm_eval : ∀ n : ℕ,
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, F n t) =
        if 2 ≤ n then
          ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
            (shiftCorr f f (Real.log (n : ℝ)) + shiftCorr f f (-Real.log (n : ℝ)))
        else 0 := by
    intro n
    by_cases hn2 : 2 ≤ n
    · simp only [hn2, ↓reduceIte]
      have hn0 : n ≠ 0 := by omega
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      have hcpow_exp : ∀ z : ℂ, ((n : ℂ) ^ z)⁻¹ = Complex.exp (-z * (Real.log (n : ℝ) : ℂ)) := by
        intro z
        rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hnC, Complex.natCast_log]
        congr 1
        ring
      have hinv_sqrt : Complex.exp (-((1 / 2 : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ)) =
          ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
        congr 1
        rw [one_div (Real.sqrt (n : ℝ)), Real.sqrt_eq_rpow, ← Real.rpow_neg hnpos.le,
          Real.rpow_def_of_pos hnpos]
        congr 1
        ring
      have h1_int : Integrable (fun t : ℝ =>
          weilPhi f (2 + (t : ℂ) * Complex.I) *
            Complex.exp (-(2 + (t : ℂ) * Complex.I) * (Real.log (n : ℝ) : ℂ))) := by
        refine (integrable_const_div_one_add_sq_sq (C * Real.exp (-2 * Real.log (n : ℝ)))).mono'
          (((weilPhi_entire hf).continuous.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
          (Eventually.of_forall fun t => ?_)
        have hre : |(2 + (t : ℂ) * Complex.I).re| ≤ (2 : ℝ) := by simp
        have him : (2 + (t : ℂ) * Complex.I).im = t := by simp
        have hphi : ‖weilPhi f (2 + (t : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) ^ 2 := by
          simpa [him] using hstrip _ hre
        have hexp_n : ‖Complex.exp (-(2 + (t : ℂ) * Complex.I) * (Real.log (n : ℝ) : ℂ))‖ =
            Real.exp (-2 * Real.log (n : ℝ)) := by
          rw [Complex.norm_exp]
          congr 1
          simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.re_ofNat,
            Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
            sub_zero, add_zero, Complex.neg_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im,
            zero_add]
        rw [norm_mul, hexp_n, mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right hphi (Real.exp_pos _).le
      have h2_int : Integrable (fun t : ℝ =>
          weilPhi f (-1 - (t : ℂ) * Complex.I) *
            Complex.exp (-(2 + (t : ℂ) * Complex.I) * (Real.log (n : ℝ) : ℂ))) := by
        refine (integrable_const_div_one_add_sq_sq (C * Real.exp (-2 * Real.log (n : ℝ)))).mono'
          (((weilPhi_entire hf).continuous.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
          (Eventually.of_forall fun t => ?_)
        have hre : |(-1 - (t : ℂ) * Complex.I).re| ≤ (2 : ℝ) := by norm_num
        have him : (-1 - (t : ℂ) * Complex.I).im ^ 2 = t ^ 2 := by
          have : (-1 - (t : ℂ) * Complex.I).im = -t := by simp
          rw [this, neg_sq]
        have hphi : ‖weilPhi f (-1 - (t : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) ^ 2 := by
          simpa [him] using hstrip _ hre
        have hexp_n : ‖Complex.exp (-(2 + (t : ℂ) * Complex.I) * (Real.log (n : ℝ) : ℂ))‖ =
            Real.exp (-2 * Real.log (n : ℝ)) := by
          rw [Complex.norm_exp]
          congr 1
          simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.re_ofNat,
            Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
            sub_zero, add_zero, Complex.neg_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im,
            zero_add]
        rw [norm_mul, hexp_n, mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right hphi (Real.exp_pos _).le
      have hF_rew : ∀ t : ℝ, F n t = (ArithmeticFunction.vonMangoldt n : ℂ) *
          (weilPhi f (2 + (t : ℂ) * Complex.I) *
              Complex.exp (-(2 + (t : ℂ) * Complex.I) * (Real.log (n : ℝ) : ℂ)) +
            weilPhi f (-1 - (t : ℂ) * Complex.I) *
              Complex.exp (-(2 + (t : ℂ) * Complex.I) * (Real.log (n : ℝ) : ℂ))) := by
        intro t
        dsimp [F, W]
        simp only [LSeries.term, hn0, ↓reduceIte, div_eq_mul_inv, hcpow_exp]
        ring
      simp_rw [hF_rew]
      rw [integral_const_mul, integral_add h1_int h2_int]
      have hpart1 :
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (∫ t : ℝ, weilPhi f (2 + (t : ℂ) * Complex.I) *
              Complex.exp (-(2 + (t : ℂ) * Complex.I) * (Real.log (n : ℝ) : ℂ))) =
            ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * shiftCorr f f (-Real.log (n : ℝ)) := by
        have hrew : (fun t : ℝ => weilPhi f (2 + (t : ℂ) * Complex.I) *
            Complex.exp (-(2 + (t : ℂ) * Complex.I) * (Real.log (n : ℝ) : ℂ))) =
          fun t : ℝ => ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
            (weilPhi f (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              Complex.exp (((((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1 / 2) *
                ((-Real.log (n : ℝ) : ℝ) : ℂ))) := by
          ext t
          rw [← hinv_sqrt]
          rw [mul_left_comm, ← Complex.exp_add]
          congr 2
          push_cast
          ring
        rw [hrew, integral_const_mul, ← mul_assoc, mul_comm ((1 / (2 * Real.pi) : ℝ) : ℂ),
          mul_assoc, fourier_inversion_weilPhi hf 2 (-Real.log (n : ℝ))]
      have hpart2 :
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (∫ t : ℝ, weilPhi f (-1 - (t : ℂ) * Complex.I) *
              Complex.exp (-(2 + (t : ℂ) * Complex.I) * (Real.log (n : ℝ) : ℂ))) =
            ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * shiftCorr f f (Real.log (n : ℝ)) := by
        rw [← integral_neg_eq_self (μ := volume) (fun t : ℝ =>
          weilPhi f (-1 - (t : ℂ) * Complex.I) *
            Complex.exp (-(2 + (t : ℂ) * Complex.I) * (Real.log (n : ℝ) : ℂ)))]
        have hrew : (fun t : ℝ => weilPhi f (-1 - ((-t : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(2 + ((-t : ℝ) : ℂ) * Complex.I) * (Real.log (n : ℝ) : ℂ))) =
          fun t : ℝ => ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
            (weilPhi f (((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              Complex.exp (((((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1 / 2) *
                (Real.log (n : ℝ) : ℂ))) := by
          ext t
          have ha : (-1 : ℂ) - ((-t : ℝ) : ℂ) * Complex.I = (((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
            push_cast; ring
          rw [ha, ← hinv_sqrt, mul_left_comm, ← Complex.exp_add]
          congr 2
          push_cast
          ring
        rw [hrew, integral_const_mul, ← mul_assoc, mul_comm ((1 / (2 * Real.pi) : ℝ) : ℂ),
          mul_assoc, fourier_inversion_weilPhi hf (-1) (Real.log (n : ℝ))]
      calc
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ((ArithmeticFunction.vonMangoldt n : ℂ) *
              ((∫ t : ℝ, weilPhi f (2 + (t : ℂ) * Complex.I) *
                  Complex.exp (-(2 + (t : ℂ) * Complex.I) * (Real.log (n : ℝ) : ℂ))) +
                (∫ t : ℝ, weilPhi f (-1 - (t : ℂ) * Complex.I) *
                  Complex.exp (-(2 + (t : ℂ) * Complex.I) * (Real.log (n : ℝ) : ℂ)))))
          = (ArithmeticFunction.vonMangoldt n : ℂ) *
              ((((1 / (2 * Real.pi) : ℝ) : ℂ) *
                  ∫ t : ℝ, weilPhi f (2 + (t : ℂ) * Complex.I) *
                    Complex.exp (-(2 + (t : ℂ) * Complex.I) * (Real.log (n : ℝ) : ℂ))) +
                (((1 / (2 * Real.pi) : ℝ) : ℂ) *
                  ∫ t : ℝ, weilPhi f (-1 - (t : ℂ) * Complex.I) *
                    Complex.exp (-(2 + (t : ℂ) * Complex.I) * (Real.log (n : ℝ) : ℂ)))) := by ring
        _ = (ArithmeticFunction.vonMangoldt n : ℂ) *
              (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * shiftCorr f f (-Real.log (n : ℝ)) +
                ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * shiftCorr f f (Real.log (n : ℝ))) := by
            rw [hpart1, hpart2]
        _ = ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
              (shiftCorr f f (Real.log (n : ℝ)) + shiftCorr f f (-Real.log (n : ℝ))) := by
            push_cast
            ring
    · simp only [hn2, ↓reduceIte]
      have hn01 : n = 0 ∨ n = 1 := by omega
      rcases hn01 with rfl | rfl
      · simp [F, LSeries.term]
      · simp [F, LSeries.term, ArithmeticFunction.vonMangoldt_apply_one]
  simp_rw [hterm_eval]
  -- Collapse the `tsum` to the finite range `Finset.Icc 2 ⌈exp (2 * supportRadius f)⌉₊`
  let M₀ : ℕ := Nat.ceil (Real.exp (2 * supportRadius f))
  have hrad_supp : tsupport f ⊆ Set.Icc (-supportRadius f) (supportRadius f) := by
    obtain ⟨L, hLpos, hL⟩ := exists_support_Icc hf.2
    have hbdd : BddAbove (insert (0 : ℝ) (abs '' tsupport f)) := by
      refine ⟨L, ?_⟩
      rintro y (rfl | ⟨x, hx, rfl⟩)
      · exact hLpos.le
      · exact abs_le.mpr (hL hx)
    intro x hx
    exact abs_le.mp (le_csSup hbdd (Set.mem_insert_of_mem 0 ⟨x, hx, rfl⟩))
  rw [tsum_eq_sum (s := Finset.Icc 2 M₀)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    simp only [hn2, ↓reduceIte]
  · intro n hn
    by_cases hn2 : 2 ≤ n
    · simp only [hn2, ↓reduceIte]
      have hn_gt : M₀ < n := by
        by_contra hle
        exact hn (Finset.mem_Icc.mpr ⟨hn2, not_lt.mp hle⟩)
      have hexp_lt : Real.exp (2 * supportRadius f) < (n : ℝ) := by
        have h1 : Real.exp (2 * supportRadius f) ≤ (M₀ : ℝ) := Nat.le_ceil _
        have h2 : (M₀ : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn_gt
        linarith
      have hlog_gt : 2 * supportRadius f < Real.log (n : ℝ) := by
        rw [← Real.log_exp (2 * supportRadius f)]
        exact Real.log_lt_log (Real.exp_pos _) hexp_lt
      have hlog_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hgt_pos : 2 * supportRadius f < |Real.log (n : ℝ)| := by rwa [abs_of_pos hlog_pos]
      have hgt_neg : 2 * supportRadius f < |-Real.log (n : ℝ)| := by rwa [abs_neg]
      rw [shiftCorr_eq_zero_of_gt_two_mul hrad_supp hgt_pos,
        shiftCorr_eq_zero_of_gt_two_mul hrad_supp hgt_neg, add_zero, mul_zero]
    · simp only [hn2, ↓reduceIte]

end PrimeSideIntegral

/-! ### Section 5: Archimedean Vertical Contour Shift (`Re w = 2` → `Re w = 1/2`) -/

section ArchimedeanContourShift

/-- Conjugation symmetry of `Complex.digamma` on the open right half-plane `0 < s.re`:
`Complex.digamma (star s) = star (Complex.digamma s)`. -/
private theorem digamma_conj {s : ℂ} (hs : 0 < s.re) :
    Complex.digamma (star s) = star (Complex.digamma s) := by
  have hs' : 0 < (star s).re := by simpa using hs
  have ht1 := tendsto_log_sub_sum_digamma hs'
  have ht2 : Tendsto
      (fun n : ℕ => star (Complex.log (n : ℂ) - ∑ k ∈ Finset.range (n + 1), (s + (k : ℂ))⁻¹))
      atTop (𝓝 (star (Complex.digamma s))) :=
    (Complex.conjCLE.continuous.tendsto _).comp (tendsto_log_sub_sum_digamma hs)
  have hcongr : ∀ᶠ n : ℕ in atTop,
      star (Complex.log (n : ℂ) - ∑ k ∈ Finset.range (n + 1), (s + (k : ℂ))⁻¹) =
        Complex.log (n : ℂ) - ∑ k ∈ Finset.range (n + 1), (star s + (k : ℂ))⁻¹ := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hlog : star (Complex.log (n : ℂ)) = Complex.log (n : ℂ) := by
      rw [← Complex.natCast_log, Complex.star_def, Complex.conj_ofReal]
    rw [star_sub, hlog, star_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  exact tendsto_nhds_unique ht1 (ht2.congr' hcongr)

/-- Holomorphicity of `Complex.digamma` on the open right half-plane `{s : ℂ | 0 < s.re}`. -/
private theorem differentiableOn_digamma_posRe :
    DifferentiableOn ℂ Complex.digamma {s : ℂ | 0 < s.re} := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hGamma_diff : DifferentiableOn ℂ Complex.Gamma {s : ℂ | 0 < s.re} := fun s hs =>
    (Complex.differentiableAt_Gamma s fun m hm => by
      have hs' : 0 < s.re := hs
      have hre := congrArg Complex.re hm
      simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
  have hderiv_diff : DifferentiableOn ℂ (deriv Complex.Gamma) {s : ℂ | 0 < s.re} :=
    hGamma_diff.deriv hU
  have hEq : Complex.digamma = fun s => deriv Complex.Gamma s / Complex.Gamma s := rfl
  rw [hEq]
  refine hderiv_diff.div hGamma_diff fun s hs => ?_
  exact Complex.Gamma_ne_zero fun m hm => by
    have hs' : 0 < s.re := hs
    have hre := congrArg Complex.re hm
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Explicit linear upper bound on `‖Complex.digamma z‖` on the half-plane `1 / 4 ≤ z.re`:
`‖Complex.digamma z‖ ≤ C * (1 + ‖z‖)`. -/
private theorem exists_norm_digamma_le_linear :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, (1 / 4 : ℝ) ≤ z.re → ‖Complex.digamma z‖ ≤ C * (1 + ‖z‖) := by
  have hsumm_inv : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1 / 4) ^ 2) := by
    have hbase : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have hfin : Summable (fun k : ℕ => if k = 0 then (16 : ℝ) else (0 : ℝ)) :=
      summable_of_ne_finset_zero (s := {0}) fun k hk => by simp at hk; simp [hk]
    have hdom_sum : Summable (fun k : ℕ => if k = 0 then (16 : ℝ) else (1 : ℝ) / (k : ℝ) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_)
        (hfin.add hbase)
      by_cases hk : k = 0
      · subst hk; simp
      · simp [hk]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hdom_sum
    by_cases hk : k = 0
    · subst hk; norm_num
    · simp only [hk, ↓reduceIte]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ hk_pos.le (by linarith) 2)
  set S : ℝ := ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1 / 4) ^ 2
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ => by positivity
  let C : ℝ := ‖Complex.digamma (1 / 4 : ℂ)‖ + S + 1
  refine ⟨C, by positivity, fun z hz => ?_⟩
  have hz_pos : 0 < z.re := by linarith
  have hs₀_pos : 0 < ((1 / 4 : ℂ)).re := by norm_num
  have hsum := digamma_sub_digamma_hasSum hz_pos hs₀_pos
  have hterm_le : ∀ k : ℕ,
      ‖((1 / 4 : ℂ) + (k : ℂ))⁻¹ - (z + (k : ℂ))⁻¹‖ ≤
        ‖z - (1 / 4 : ℂ)‖ * ((1 : ℝ) / ((k : ℝ) + 1 / 4) ^ 2) := by
    intro k
    have ha_pos : (0 : ℝ) < (k : ℝ) + 1 / 4 := by positivity
    have hne0 : (1 / 4 : ℂ) + (k : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hne : z + (k : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hident : ((1 / 4 : ℂ) + (k : ℂ))⁻¹ - (z + (k : ℂ))⁻¹ =
        (z - (1 / 4 : ℂ)) / (((1 / 4 : ℂ) + (k : ℂ)) * (z + (k : ℂ))) := by
      rw [inv_sub_inv hne0 hne]
      congr 1
      ring
    rw [hident, norm_div, norm_mul]
    have h1 : (k : ℝ) + 1 / 4 ≤ ‖(1 / 4 : ℂ) + (k : ℂ)‖ := by
      calc
        (k : ℝ) + 1 / 4 = ((1 / 4 : ℂ) + (k : ℂ)).re := by simp; ring
        _ ≤ ‖(1 / 4 : ℂ) + (k : ℂ)‖ := Complex.re_le_norm _
    have h2 : (k : ℝ) + 1 / 4 ≤ ‖z + (k : ℂ)‖ := by
      calc
        (k : ℝ) + 1 / 4 ≤ z.re + (k : ℝ) := by linarith
        _ = (z + (k : ℂ)).re := by simp
        _ ≤ ‖z + (k : ℂ)‖ := Complex.re_le_norm _
    have hprod : ((k : ℝ) + 1 / 4) ^ 2 ≤ ‖(1 / 4 : ℂ) + (k : ℂ)‖ * ‖z + (k : ℂ)‖ := by
      rw [sq]
      exact mul_le_mul h1 h2 ha_pos.le (le_trans ha_pos.le h1)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hprod
  have hdiff_le : ‖Complex.digamma z - Complex.digamma (1 / 4 : ℂ)‖ ≤ ‖z - (1 / 4 : ℂ)‖ * S := by
    rw [← hsum.tsum_eq]
    have hdom_sum : Summable (fun k : ℕ => ‖z - (1 / 4 : ℂ)‖ * ((1 : ℝ) / ((k : ℝ) + 1 / 4) ^ 2)) :=
      hsumm_inv.mul_left _
    calc
      ‖∑' k : ℕ, (((1 / 4 : ℂ) + (k : ℂ))⁻¹ - (z + (k : ℂ))⁻¹)‖ ≤
          ∑' k : ℕ, ‖((1 / 4 : ℂ) + (k : ℂ))⁻¹ - (z + (k : ℂ))⁻¹‖ :=
        norm_tsum_le_tsum_norm (hdom_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le)
      _ ≤ ∑' k : ℕ, ‖z - (1 / 4 : ℂ)‖ * ((1 : ℝ) / ((k : ℝ) + 1 / 4) ^ 2) :=
        Summable.tsum_le_tsum hterm_le
          (hdom_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le) hdom_sum
      _ = ‖z - (1 / 4 : ℂ)‖ * S := tsum_mul_left
  have htri : ‖Complex.digamma z‖ ≤ ‖Complex.digamma (1 / 4 : ℂ)‖ +
      ‖Complex.digamma z - Complex.digamma (1 / 4 : ℂ)‖ := by
    simpa [add_sub_cancel] using norm_add_le (Complex.digamma (1 / 4 : ℂ))
      (Complex.digamma z - Complex.digamma (1 / 4 : ℂ))
  have hz_sub : ‖z - (1 / 4 : ℂ)‖ ≤ ‖z‖ + 1 := by
    have hnorm_quarter : ‖(1 / 4 : ℂ)‖ ≤ 1 := by norm_num
    calc
      ‖z - (1 / 4 : ℂ)‖ ≤ ‖z‖ + ‖(1 / 4 : ℂ)‖ := norm_sub_le _ _
      _ ≤ ‖z‖ + 1 := by linarith
  have h1 : ‖z - (1 / 4 : ℂ)‖ * S ≤ (‖z‖ + 1) * S :=
    mul_le_mul_of_nonneg_right hz_sub hS_nn
  dsimp [C]
  nlinarith [norm_nonneg z, norm_nonneg (Complex.digamma (1 / 4 : ℂ))]

/-- Contour shift from `Re w = 2` to `Re w = 1 / 2` for holomorphic functions on `{0 < Re w}`
with `O((1 + |Im w|) / (1 + (Im w)^2)^2)` decay on the closed strip `1/2 ≤ Re w ≤ 2`. -/
private theorem contour_shift_half_to_two {G : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ G {w : ℂ | 0 < w.re})
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ w : ℂ, (1 / 2 : ℝ) ≤ w.re → w.re ≤ 2 →
      ‖G w‖ ≤ C * (1 + |w.im|) / (1 + w.im ^ 2) ^ 2) :
    (∫ t : ℝ, G (2 + (t : ℂ) * Complex.I)) = ∫ t : ℝ, G ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
  have hG2_cont : Continuous (fun t : ℝ => G (2 + (t : ℂ) * Complex.I)) :=
    hdiff.continuousOn.comp_continuous (by fun_prop) (fun t => by simp)
  have hGhalf_cont : Continuous (fun t : ℝ => G ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) :=
    hdiff.continuousOn.comp_continuous (by fun_prop) (fun t => by simp)
  have hG2_int : Integrable (fun t : ℝ => G (2 + (t : ℂ) * Complex.I)) := by
    refine (integrable_linear_div_one_add_sq_sq C).mono' hG2_cont.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    have h := hbound (2 + (t : ℂ) * Complex.I) (by simp; norm_num) (by simp)
    simpa using h
  have hGhalf_int : Integrable (fun t : ℝ => G ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
    refine (integrable_linear_div_one_add_sq_sq C).mono' hGhalf_cont.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    have h := hbound ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) (by simp) (by simp; norm_num)
    simpa using h
  have hrect : ∀ T : ℝ, 0 < T →
      (∫ t in (-T)..T, G (2 + (t : ℂ) * Complex.I)) -
        (∫ t in (-T)..T, G ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
      Complex.I * ((∫ x in (1 / 2 : ℝ)..2, G ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ x in (1 / 2 : ℝ)..2, G ((x : ℂ) + (T : ℂ) * Complex.I))) := by
    intro T _
    let z : ℂ := (1 / 2 : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
    let w : ℂ := (2 : ℂ) + (T : ℂ) * Complex.I
    have hz_re : z.re = 1 / 2 := by simp [z]
    have hw_re : w.re = 2 := by simp [w]
    have hz_im : z.im = -T := by simp [z]
    have hw_im : w.im = T := by simp [w]
    have hsub : (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) ⊆ {u : ℂ | 0 < u.re} := by
      intro u hu
      have hre : u.re ∈ Set.uIcc (1 / 2 : ℝ) 2 := by
        simpa [hz_re, hw_re] using hu.1
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hre
      change 0 < u.re
      linarith [hre.1]
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G z w (hdiff.mono hsub)
    simp only [hz_re, hw_re, hz_im, hw_im, smul_eq_mul] at hcauchy
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hstep := congrArg (fun a : ℂ => (-Complex.I) * a) hcauchy
    simp only [mul_zero] at hstep
    have hrew1 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
    have hrew2 : ((2 : ℝ) : ℂ) = (2 : ℂ) := by push_cast; rfl
    rw [hrew1, hrew2] at hstep
    linear_combination hstep +
      ((∫ t in (-T)..T, G (2 + (t : ℂ) * Complex.I)) -
        (∫ t in (-T)..T, G ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) * hI2
  -- Show horizontal edges vanish as `T → ∞`
  have hhoriz_tendsto : Tendsto (fun T : ℝ =>
      Complex.I * ((∫ x in (1 / 2 : ℝ)..2, G ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ x in (1 / 2 : ℝ)..2, G ((x : ℂ) + (T : ℂ) * Complex.I)))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun T : ℝ => 3 * C * (1 + T) / (1 + T ^ 2) ^ 2) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hle_top : ‖∫ x in (1 / 2 : ℝ)..2, G ((x : ℂ) + (T : ℂ) * Complex.I)‖ ≤
          (3 / 2 : ℝ) * (C * (1 + T) / (1 + T ^ 2) ^ 2) := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (1 / 2 : ℝ)) (b := 2)
          (C := C * (1 + T) / (1 + T ^ 2) ^ 2)
          (f := fun x : ℝ => G ((x : ℂ) + (T : ℂ) * Complex.I)) fun x hx => by
            rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hx
            have hb := hbound ((x : ℂ) + (T : ℂ) * Complex.I)
              (by simpa using hx.1.le) (by simpa using hx.2)
            simpa [abs_of_pos hT] using hb
        have habs : |(2 : ℝ) - 1 / 2| = 3 / 2 := by norm_num
        rw [habs] at h
        linarith
      have hle_bot : ‖∫ x in (1 / 2 : ℝ)..2, G ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤
          (3 / 2 : ℝ) * (C * (1 + T) / (1 + T ^ 2) ^ 2) := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (1 / 2 : ℝ)) (b := 2)
          (C := C * (1 + T) / (1 + T ^ 2) ^ 2)
          (f := fun x : ℝ => G ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) fun x hx => by
            rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hx
            have hb := hbound ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
              (by simpa using hx.1.le) (by simpa using hx.2)
            simpa [abs_neg, abs_of_pos hT, neg_sq] using hb
        have habs : |(2 : ℝ) - 1 / 2| = 3 / 2 := by norm_num
        rw [habs] at h
        linarith
      rw [norm_mul, Complex.norm_I, one_mul]
      calc
        ‖(∫ x in (1 / 2 : ℝ)..2, G ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
            (∫ x in (1 / 2 : ℝ)..2, G ((x : ℂ) + (T : ℂ) * Complex.I))‖
          ≤ ‖∫ x in (1 / 2 : ℝ)..2, G ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ +
              ‖∫ x in (1 / 2 : ℝ)..2, G ((x : ℂ) + (T : ℂ) * Complex.I)‖ := norm_sub_le _ _
        _ ≤ (3 / 2 : ℝ) * (C * (1 + T) / (1 + T ^ 2) ^ 2) +
              (3 / 2 : ℝ) * (C * (1 + T) / (1 + T ^ 2) ^ 2) := add_le_add hle_bot hle_top
        _ = 3 * C * (1 + T) / (1 + T ^ 2) ^ 2 := by ring
    · refine squeeze_zero' ?_
        (by
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
          have hpos : (0 : ℝ) < 1 + T ^ 2 := by positivity
          have h1 : 1 + T ≤ 2 * T := by linarith
          have h2 : T ^ 2 ≤ 1 + T ^ 2 := by linarith
          have h3 : T ^ 4 ≤ (1 + T ^ 2) ^ 2 := by
            have : T ^ 4 = (T ^ 2) ^ 2 := by ring
            rw [this]
            exact pow_le_pow_left₀ (sq_nonneg T) h2 2
          calc
            3 * C * (1 + T) / (1 + T ^ 2) ^ 2 ≤ 3 * C * (2 * T) / T ^ 4 := by
              refine div_le_div₀ (by positivity) (by nlinarith) (by positivity) h3
            _ = (6 * C) / T ^ 3 := by
              have hT0 : T ≠ 0 := by linarith
              field_simp [hT0]
              ring) ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) (by linarith)) (sq_nonneg _)
      · have hinv : Tendsto (fun T : ℝ => (1 : ℝ) / T) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have h3 : Tendsto (fun T : ℝ => (6 * C) * ((1 : ℝ) / T) ^ 3) atTop (𝓝 0) := by
          simpa using (hinv.pow 3).const_mul (6 * C)
        refine h3.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        field_simp [hT.ne']
  -- Combine with `intervalIntegral_tendsto_integral`
  have hT2 : Tendsto (fun T : ℝ => ∫ t in (-T)..T, G (2 + (t : ℂ) * Complex.I)) atTop
      (𝓝 (∫ t : ℝ, G (2 + (t : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hG2_int tendsto_neg_atTop_atBot tendsto_id
  have hThalf : Tendsto (fun T : ℝ => ∫ t in (-T)..T, G ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) atTop
      (𝓝 (∫ t : ℝ, G ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hGhalf_int tendsto_neg_atTop_atBot tendsto_id
  have hsub_tendsto : Tendsto (fun T : ℝ =>
      (∫ t in (-T)..T, G (2 + (t : ℂ) * Complex.I)) -
        (∫ t in (-T)..T, G ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) atTop (𝓝 0) := by
    refine hhoriz_tendsto.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact (hrect T hT).symm
  have huniq := tendsto_nhds_unique (hT2.sub hThalf) hsub_tendsto
  exact sub_eq_zero.mp huniq

/-- Exact archimedean vertical-edge integral identity for every complex-valued `IsCc2Test f`:
`(1 / (2π)) * ∫ t, (weilPhi f (2 + it) + weilPhi f (-1 - it)) * ((1/2) ψ((2+it)/2) - (1/2) log π)`
equals `archIntegral archKernZeta f f`. -/
theorem arch_vertical_integral_eq_archIntegral {f : ℝ → ℂ} (hf : IsCc2Test f) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, (weilPhi f (2 + (t : ℂ) * Complex.I) + weilPhi f (-1 - (t : ℂ) * Complex.I)) *
        ((1 / 2 : ℂ) * Complex.digamma ((2 + (t : ℂ) * Complex.I) / 2) -
          (1 / 2 : ℂ) * Complex.log Real.pi) =
      archIntegral archKernZeta f f := by
  let ψ : ℂ → ℂ := fun w =>
    (1 / 2 : ℂ) * Complex.digamma (w / 2) - (1 / 2 : ℂ) * Complex.log Real.pi
  let G₁ : ℂ → ℂ := fun w => weilPhi f w * ψ w
  let G₂ : ℂ → ℂ := fun w => weilPhi f (1 - w) * ψ w
  have hψ_diff : DifferentiableOn ℂ ψ {w : ℂ | 0 < w.re} := by
    have hdiv : DifferentiableOn ℂ (fun w : ℂ => w / 2) {w : ℂ | 0 < w.re} :=
      (differentiable_id.div_const 2).differentiableOn
    have hmaps : Set.MapsTo (fun w : ℂ => w / 2) {w : ℂ | 0 < w.re} {s : ℂ | 0 < s.re} := by
      intro w hw
      change 0 < (w / 2).re
      have : (w / 2).re = w.re / 2 := by simp
      rw [this]
      exact half_pos hw
    exact ((differentiableOn_const (1 / 2 : ℂ)).mul
      (differentiableOn_digamma_posRe.comp hdiv hmaps)).sub (differentiableOn_const _)
  have hG₁_diff : DifferentiableOn ℂ G₁ {w : ℂ | 0 < w.re} :=
    (weilPhi_entire hf).differentiableOn.mul hψ_diff
  have hG₂_diff : DifferentiableOn ℂ G₂ {w : ℂ | 0 < w.re} :=
    ((weilPhi_entire hf).comp ((differentiable_const 1).sub differentiable_id)).differentiableOn.mul
      hψ_diff
  -- Linear bound on `ψ` on `1/2 ≤ w.re ≤ 2`
  obtain ⟨Cd, hCd, hdig⟩ := exists_norm_digamma_le_linear
  let Cψ : ℝ := Cd * 3 + ‖(1 / 2 : ℂ) * Complex.log Real.pi‖ + 1
  have hψ_bound : ∀ w : ℂ, (1 / 2 : ℝ) ≤ w.re → w.re ≤ 2 → ‖ψ w‖ ≤ Cψ * (1 + |w.im|) := by
    intro w hw1 hw2
    have hre_div : (1 / 4 : ℝ) ≤ (w / 2).re := by
      have : (w / 2).re = w.re / 2 := by simp
      linarith
    have hnorm_div : ‖w / 2‖ ≤ 1 + |w.im| := by
      have hw_norm : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      have hre_abs : |w.re| ≤ 2 := abs_le.mpr ⟨by linarith, hw2⟩
      rw [norm_div, Complex.norm_ofNat]
      linarith [abs_nonneg w.im]
    have hd := hdig (w / 2) hre_div
    have hd' : ‖(1 / 2 : ℂ) * Complex.digamma (w / 2)‖ ≤ Cd * (2 + |w.im|) := by
      rw [norm_mul]
      have hhalf : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
      calc
        ‖(1 / 2 : ℂ)‖ * ‖Complex.digamma (w / 2)‖ ≤ 1 * (Cd * (1 + ‖w / 2‖)) :=
          mul_le_mul hhalf hd (norm_nonneg _) zero_le_one
        _ ≤ Cd * (2 + |w.im|) := by nlinarith
    dsimp [ψ, Cψ]
    calc
      ‖(1 / 2 : ℂ) * Complex.digamma (w / 2) - (1 / 2 : ℂ) * Complex.log Real.pi‖
        ≤ ‖(1 / 2 : ℂ) * Complex.digamma (w / 2)‖ + ‖(1 / 2 : ℂ) * Complex.log Real.pi‖ :=
          norm_sub_le _ _
      _ ≤ Cd * (2 + |w.im|) + ‖(1 / 2 : ℂ) * Complex.log Real.pi‖ := by linarith
      _ ≤ (Cd * 3 + ‖(1 / 2 : ℂ) * Complex.log Real.pi‖ + 1) * (1 + |w.im|) := by
          nlinarith [abs_nonneg w.im, norm_nonneg ((1 / 2 : ℂ) * Complex.log Real.pi)]
  obtain ⟨Cφ, hCφ, hφ_strip⟩ := exists_weilPhi_strip_bound hf 2
  have hG₁_bound : ∀ w : ℂ, (1 / 2 : ℝ) ≤ w.re → w.re ≤ 2 →
      ‖G₁ w‖ ≤ (Cφ * Cψ) * (1 + |w.im|) / (1 + w.im ^ 2) ^ 2 := by
    intro w hw1 hw2
    have hre : |w.re| ≤ 2 := abs_le.mpr ⟨by linarith, hw2⟩
    dsimp [G₁]
    rw [norm_mul]
    calc
      ‖weilPhi f w‖ * ‖ψ w‖ ≤ (Cφ / (1 + w.im ^ 2) ^ 2) * (Cψ * (1 + |w.im|)) :=
        mul_le_mul (hφ_strip w hre) (hψ_bound w hw1 hw2) (norm_nonneg _) (by positivity)
      _ = (Cφ * Cψ) * (1 + |w.im|) / (1 + w.im ^ 2) ^ 2 := by ring
  have hG₂_bound : ∀ w : ℂ, (1 / 2 : ℝ) ≤ w.re → w.re ≤ 2 →
      ‖G₂ w‖ ≤ (Cφ * Cψ) * (1 + |w.im|) / (1 + w.im ^ 2) ^ 2 := by
    intro w hw1 hw2
    have hre : |(1 - w).re| ≤ 2 := by
      have : (1 - w).re = 1 - w.re := by simp
      rw [this]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have him : (1 - w).im ^ 2 = w.im ^ 2 := by
      have : (1 - w).im = -w.im := by simp
      rw [this, neg_sq]
    dsimp [G₂]
    rw [norm_mul]
    calc
      ‖weilPhi f (1 - w)‖ * ‖ψ w‖ ≤ (Cφ / (1 + w.im ^ 2) ^ 2) * (Cψ * (1 + |w.im|)) :=
        mul_le_mul (by simpa [him] using hφ_strip (1 - w) hre) (hψ_bound w hw1 hw2)
          (norm_nonneg _) (by positivity)
      _ = (Cφ * Cψ) * (1 + |w.im|) / (1 + w.im ^ 2) ^ 2 := by ring
  have hCφψ : 0 ≤ Cφ * Cψ := mul_nonneg hCφ (by dsimp [Cψ]; positivity)
  have hshift₁ := contour_shift_half_to_two hG₁_diff hCφψ hG₁_bound
  have hshift₂ := contour_shift_half_to_two hG₂_diff hCφψ hG₂_bound
  have hG₁_2_int : Integrable (fun t : ℝ => G₁ (2 + (t : ℂ) * Complex.I)) :=
    (integrable_linear_div_one_add_sq_sq (Cφ * Cψ)).mono'
      (hG₁_diff.continuousOn.comp_continuous (by fun_prop) (fun _ => by simp)).aestronglyMeasurable
      (Eventually.of_forall fun t => by simpa using hG₁_bound (2 + (t : ℂ) * Complex.I) (by simp; norm_num) (by simp))
  have hG₂_2_int : Integrable (fun t : ℝ => G₂ (2 + (t : ℂ) * Complex.I)) :=
    (integrable_linear_div_one_add_sq_sq (Cφ * Cψ)).mono'
      (hG₂_diff.continuousOn.comp_continuous (by fun_prop) (fun _ => by simp)).aestronglyMeasurable
      (Eventually.of_forall fun t => by simpa using hG₂_bound (2 + (t : ℂ) * Complex.I) (by simp; norm_num) (by simp))
  have hG₁_half_int : Integrable (fun r : ℝ => G₁ ((1 / 2 : ℂ) + (r : ℂ) * Complex.I)) :=
    (integrable_linear_div_one_add_sq_sq (Cφ * Cψ)).mono'
      (hG₁_diff.continuousOn.comp_continuous (by fun_prop) (fun _ => by simp)).aestronglyMeasurable
      (Eventually.of_forall fun r => by simpa using hG₁_bound ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) (by simp) (by simp; norm_num))
  have hG₂_half_int : Integrable (fun r : ℝ => G₂ ((1 / 2 : ℂ) + (r : ℂ) * Complex.I)) :=
    (integrable_linear_div_one_add_sq_sq (Cφ * Cψ)).mono'
      (hG₂_diff.continuousOn.comp_continuous (by fun_prop) (fun _ => by simp)).aestronglyMeasurable
      (Eventually.of_forall fun r => by simpa using hG₂_bound ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) (by simp) (by simp; norm_num))
  -- Split the `Re w = 2` integral into `G₁ + G₂` and shift both to `Re w = 1/2`
  have hsum2 :
      (∫ t : ℝ, (weilPhi f (2 + (t : ℂ) * Complex.I) + weilPhi f (-1 - (t : ℂ) * Complex.I)) *
          ψ (2 + (t : ℂ) * Complex.I)) =
        (∫ r : ℝ, G₁ ((1 / 2 : ℂ) + (r : ℂ) * Complex.I)) +
          (∫ r : ℝ, G₂ ((1 / 2 : ℂ) + (r : ℂ) * Complex.I)) := by
    have hpt : (fun t : ℝ =>
        (weilPhi f (2 + (t : ℂ) * Complex.I) + weilPhi f (-1 - (t : ℂ) * Complex.I)) *
          ψ (2 + (t : ℂ) * Complex.I)) =
        fun t : ℝ => G₁ (2 + (t : ℂ) * Complex.I) + G₂ (2 + (t : ℂ) * Complex.I) := by
      ext t
      have hsub : (1 : ℂ) - (2 + (t : ℂ) * Complex.I) = -1 - (t : ℂ) * Complex.I := by ring
      dsimp [G₁, G₂]
      rw [hsub]
      ring
    rw [hpt, integral_add hG₁_2_int hG₂_2_int, hshift₁, hshift₂]
  -- Change variable `r ↦ -r` in the `G₂` integral on `Re w = 1/2`
  have hG₂_neg :
      (∫ r : ℝ, G₂ ((1 / 2 : ℂ) + (r : ℂ) * Complex.I)) =
        ∫ r : ℝ, G₂ ((1 / 2 : ℂ) + ((-r : ℝ) : ℂ) * Complex.I) :=
    (integral_neg_eq_self (μ := volume) (fun r : ℝ => G₂ ((1 / 2 : ℂ) + (r : ℂ) * Complex.I))).symm
  have hG₂_neg_int : Integrable (fun r : ℝ => G₂ ((1 / 2 : ℂ) + ((-r : ℝ) : ℂ) * Complex.I)) :=
    hG₂_half_int.comp_neg
  change ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ, (weilPhi f (2 + (t : ℂ) * Complex.I) + weilPhi f (-1 - (t : ℂ) * Complex.I)) *
        ψ (2 + (t : ℂ) * Complex.I)) = archIntegral archKernZeta f f
  rw [hsum2, hG₂_neg, ← integral_add hG₁_half_int hG₂_neg_int]
  unfold archIntegral
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  dsimp [G₁, G₂, ψ]
  have h1sub : (1 : ℂ) - ((1 / 2 : ℂ) + ((-r : ℝ) : ℂ) * Complex.I) =
      (1 / 2 : ℂ) + (r : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1sub, weilPhi_critLine f r]
  have harg_pos : ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) / 2 =
      (1 / 4 : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have harg_neg : ((1 / 2 : ℂ) + ((-r : ℝ) : ℂ) * Complex.I) / 2 =
      star ((1 / 4 : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I) := by
    simp only [star_add, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    have hq : (starRingEnd ℂ) (1 / 4 : ℂ) = 1 / 4 := by rw [map_div₀, map_one, map_ofNat]
    rw [hq]
    push_cast
    ring
  rw [harg_pos, harg_neg, digamma_conj (by simp : 0 < ((1 / 4 : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I).re)]
  have hre_add :
      (1 / 2 : ℂ) * Complex.digamma ((1 / 4 : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I) +
        (1 / 2 : ℂ) * star (Complex.digamma ((1 / 4 : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I)) =
      ((Complex.digamma ((1 / 4 : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I)).re : ℂ) := by
    rw [← mul_add, Complex.star_def, Complex.add_conj]
    push_cast
    ring
  have hlogpi : Complex.log (Real.pi : ℂ) = ((Real.log Real.pi : ℝ) : ℂ) :=
    (Complex.ofReal_log Real.pi_pos.le).symm
  have hnorm_eq : ((‖fourierEval f r‖ ^ 2 : ℝ) : ℂ) =
      poleEval f (-(r : ℂ) * Complex.I) * star (poleEval f (-(r : ℂ) * Complex.I)) := by
    unfold fourierEval
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← mul_add, hnorm_eq]
  have hkern :
      ((1 / 2 : ℂ) * Complex.digamma ((1 / 4 : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I) -
          (1 / 2 : ℂ) * Complex.log Real.pi) +
        ((1 / 2 : ℂ) * star (Complex.digamma ((1 / 4 : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I)) -
          (1 / 2 : ℂ) * Complex.log Real.pi) =
        (archKernZeta r : ℂ) := by
    unfold archKernZeta
    rw [Complex.ofReal_sub, ← hlogpi, ← hre_add]
    ring
  rw [hkern, mul_comm]
  rfl

end ArchimedeanContourShift

/-! ### Section 6: Combined Vertical-Edge Identity and Truncated Limit -/

section CombinedVerticalEdges

/-- Exact logarithmic-derivative decomposition of `completedRiemannZeta` for `1 < s.re`:
`logDeriv completedRiemannZeta s = (1 / 2) * digamma (s / 2) - (1 / 2) * log π + logDeriv riemannZeta s`. -/
theorem logDeriv_completedRiemannZeta_eq_arch_add_zeta {s : ℂ} (hs : 1 < s.re) :
    logDeriv completedRiemannZeta s =
      (1 / 2 : ℂ) * Complex.digamma (s / 2) - (1 / 2 : ℂ) * Complex.log Real.pi +
        logDeriv riemannZeta s := by
  have hU : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have hEq : completedRiemannZeta =ᶠ[𝓝 s]
      fun z : ℂ => ((Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2)) * riemannZeta z := by
    filter_upwards [hU] with z hz
    have hz0 : z ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    have hΓℝ_ne : z.Gammaℝ ≠ 0 := by
      rw [Complex.Gammaℝ_def]
      refine mul_ne_zero ?_ ?_
      · rw [Ne, Complex.cpow_eq_zero_iff]
        intro h
        exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp h.1)
      · exact Complex.Gamma_ne_zero fun m hm => by
          have hre := congrArg Complex.re hm
          simp at hre
          linarith [Nat.cast_nonneg (α := ℝ) m]
    have hdef := riemannZeta_def_of_ne_zero hz0
    rw [hdef, ← Complex.Gammaℝ_def, mul_div_cancel₀ _ hΓℝ_ne]
  have hlogEq : logDeriv completedRiemannZeta s =
      logDeriv (fun z : ℂ => ((Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2)) * riemannZeta z) s := by
    rw [logDeriv_apply, logDeriv_apply, hEq.deriv_eq, hEq.eq_of_nhds]
  rw [hlogEq]
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpow_ne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    simp [Complex.cpow_eq_zero_iff, hpiC]
  have hGamma_ne : Complex.Gamma (s / 2) ≠ 0 :=
    Complex.Gamma_ne_zero fun m hm => by
      have hre := congrArg Complex.re hm
      simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have hzeta_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hpow_deriv : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      ((Real.pi : ℂ) ^ (-s / 2) * Complex.log (Real.pi : ℂ) * (-1 / 2 : ℂ)) s := by
    have hlin : HasDerivAt (fun z : ℂ => -z / 2) (-1 / 2 : ℂ) s :=
      (hasDerivAt_id s).neg.div_const (2 : ℂ)
    exact hlin.const_cpow (Or.inl hpiC)
  have hGamma_deriv : HasDerivAt (fun z : ℂ => Complex.Gamma (z / 2))
      (deriv Complex.Gamma (s / 2) * (1 / 2 : ℂ)) s := by
    have hG : DifferentiableAt ℂ Complex.Gamma (s / 2) :=
      Complex.differentiableAt_Gamma (s / 2) fun m hm => by
        have hre := congrArg Complex.re hm
        simp at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]
    have hlin : HasDerivAt (fun z : ℂ => z / 2) (1 / 2 : ℂ) s := by
      simpa using (hasDerivAt_id s).div_const (2 : ℂ)
    exact hG.hasDerivAt.comp s hlin
  have hzeta_diff : DifferentiableAt ℂ riemannZeta s :=
    differentiableAt_riemannZeta fun h => by
      have := congrArg Complex.re h
      simp at this
      linarith
  have hmul1 :
      logDeriv (fun z : ℂ => ((Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2)) * riemannZeta z) s =
        logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2)) s +
          logDeriv riemannZeta s :=
    logDeriv_mul s (mul_ne_zero hpow_ne hGamma_ne) hzeta_ne
      (hpow_deriv.differentiableAt.mul hGamma_deriv.differentiableAt) hzeta_diff
  have hmul2 :
      logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2)) s =
        logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s +
          logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) s :=
    logDeriv_mul s hpow_ne hGamma_ne hpow_deriv.differentiableAt hGamma_deriv.differentiableAt
  have hld_pow : logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s =
      -(1 / 2 : ℂ) * Complex.log (Real.pi : ℂ) := by
    rw [logDeriv_apply, hpow_deriv.deriv]
    field_simp [hpow_ne]
  have hld_Gamma : logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) s =
      (1 / 2 : ℂ) * Complex.digamma (s / 2) := by
    rw [logDeriv_apply, hGamma_deriv.deriv, Complex.digamma_def, logDeriv_apply]
    ring
  rw [hmul1, hmul2, hld_pow, hld_Gamma]
  ring

/-- Helper: integrability of the combined vertical-edge integrand on `Re s = 2`. -/
private theorem integrable_vertical_edge_integrand {f : ℝ → ℂ} (hf : IsCc2Test f) :
    Integrable (fun t : ℝ =>
      (weilPhi f (2 + (t : ℂ) * Complex.I) + weilPhi f (-1 - (t : ℂ) * Complex.I)) *
        logDeriv completedRiemannZeta (2 + (t : ℂ) * Complex.I)) := by
  obtain ⟨Cφ, hCφ, hφ_strip⟩ := exists_weilPhi_strip_bound hf 2
  obtain ⟨Cd, hCd, hdig⟩ := exists_norm_digamma_le_linear
  have hW_bound : ∀ t : ℝ,
      ‖weilPhi f (2 + (t : ℂ) * Complex.I) + weilPhi f (-1 - (t : ℂ) * Complex.I)‖ ≤
        (2 * Cφ) / (1 + t ^ 2) ^ 2 := by
    intro t
    have h1 : ‖weilPhi f (2 + (t : ℂ) * Complex.I)‖ ≤ Cφ / (1 + t ^ 2) ^ 2 := by
      simpa using hφ_strip (2 + (t : ℂ) * Complex.I) (by simp)
    have h2 : ‖weilPhi f (-1 - (t : ℂ) * Complex.I)‖ ≤ Cφ / (1 + t ^ 2) ^ 2 := by
      have him : (-1 - (t : ℂ) * Complex.I).im ^ 2 = t ^ 2 := by
        have : (-1 - (t : ℂ) * Complex.I).im = -t := by simp
        rw [this, neg_sq]
      simpa [him] using hφ_strip (-1 - (t : ℂ) * Complex.I) (by norm_num)
    calc
      ‖weilPhi f (2 + (t : ℂ) * Complex.I) + weilPhi f (-1 - (t : ℂ) * Complex.I)‖
        ≤ ‖weilPhi f (2 + (t : ℂ) * Complex.I)‖ + ‖weilPhi f (-1 - (t : ℂ) * Complex.I)‖ :=
          norm_add_le _ _
      _ ≤ Cφ / (1 + t ^ 2) ^ 2 + Cφ / (1 + t ^ 2) ^ 2 := add_le_add h1 h2
      _ = (2 * Cφ) / (1 + t ^ 2) ^ 2 := by ring
  -- Bound `‖logDeriv riemannZeta (2 + it)‖` uniformly by `∑' n, ‖LSeries.term ↗Λ 2 n‖`
  have hL2 : LSeriesSummable (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp)
  have hsumm_Λ : Summable (fun n : ℕ =>
      ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖) :=
    summable_norm_iff.mpr hL2
  set Bζ : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖
  have hBζ_nn : 0 ≤ Bζ := tsum_nonneg fun _ => norm_nonneg _
  have hzeta_bound : ∀ t : ℝ, ‖logDeriv riemannZeta (2 + (t : ℂ) * Complex.I)‖ ≤ Bζ := by
    intro t
    have hs : 1 < (2 + (t : ℂ) * Complex.I).re := by simp
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
    have heq : logDeriv riemannZeta (2 + (t : ℂ) * Complex.I) =
        -LSeries (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 + (t : ℂ) * Complex.I) := by
      rw [logDeriv_apply, hL, neg_div, neg_neg]
    rw [heq, norm_neg]
    have hterm_norm : ∀ n : ℕ,
        ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))
          (2 + (t : ℂ) * Complex.I) n‖ =
        ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ :=
      fun n => norm_LSeries_term_vonMangoldt_two_add n t
    calc
      ‖LSeries (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 + (t : ℂ) * Complex.I)‖
        ≤ ∑' n : ℕ, ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))
            (2 + (t : ℂ) * Complex.I) n‖ :=
          norm_tsum_le_tsum_norm (by simpa only [hterm_norm] using hsumm_Λ)
      _ = Bζ := by simp_rw [hterm_norm]; rfl
  -- Continuity of the integrand on `Re s = 2`
  have hlogDeriv_cont : Continuous (fun t : ℝ =>
      logDeriv completedRiemannZeta (2 + (t : ℂ) * Complex.I)) := by
    have hU : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hzeta_diffOn : DifferentiableOn ℂ riemannZeta {z : ℂ | 1 < z.re} := fun z hz =>
      (differentiableAt_riemannZeta fun h => by
        have := congrArg Complex.re h; simp at this; linarith [show 1 < z.re from hz]).differentiableWithinAt
    have hld_zeta_cont : ContinuousOn (logDeriv riemannZeta) {z : ℂ | 1 < z.re} := by
      have hEq : logDeriv riemannZeta = fun z => deriv riemannZeta z / riemannZeta z := by
        ext z; exact logDeriv_apply riemannZeta z
      rw [hEq]
      exact (hzeta_diffOn.deriv hU).continuousOn.div hzeta_diffOn.continuousOn
        (fun z hz => riemannZeta_ne_zero_of_one_lt_re hz)
    have hdig_cont : Continuous (fun t : ℝ =>
        (1 / 2 : ℂ) * Complex.digamma ((2 + (t : ℂ) * Complex.I) / 2) -
          (1 / 2 : ℂ) * Complex.log Real.pi) := by
      have hcomp := differentiableOn_digamma_posRe.continuousOn.comp_continuous
        (by fun_prop : Continuous fun t : ℝ => (2 + (t : ℂ) * Complex.I) / 2)
        (fun t => by
          change 0 < ((2 + (t : ℂ) * Complex.I) / 2).re
          have : ((2 + (t : ℂ) * Complex.I) / 2).re = 1 := by simp
          linarith)
      exact (continuous_const.mul hcomp).sub continuous_const
    have hsum_cont : Continuous (fun t : ℝ =>
        (1 / 2 : ℂ) * Complex.digamma ((2 + (t : ℂ) * Complex.I) / 2) -
          (1 / 2 : ℂ) * Complex.log Real.pi +
          logDeriv riemannZeta (2 + (t : ℂ) * Complex.I)) :=
      hdig_cont.add (hld_zeta_cont.comp_continuous (by fun_prop) (fun _ => by simp))
    refine hsum_cont.congr fun t => ?_
    exact (logDeriv_completedRiemannZeta_eq_arch_add_zeta (by simp)).symm
  have hW_cont : Continuous (fun t : ℝ =>
      weilPhi f (2 + (t : ℂ) * Complex.I) + weilPhi f (-1 - (t : ℂ) * Complex.I)) :=
    ((weilPhi_entire hf).continuous.comp (by fun_prop)).add
      ((weilPhi_entire hf).continuous.comp (by fun_prop))
  let M : ℝ := 2 * Cφ * (Cd * 3 + ‖(1 / 2 : ℂ) * Complex.log Real.pi‖ + Bζ + 1)
  refine (integrable_linear_div_one_add_sq_sq M).mono'
    (hW_cont.mul hlogDeriv_cont).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_mul, logDeriv_completedRiemannZeta_eq_arch_add_zeta (by simp)]
  have hdig_bound : ‖(1 / 2 : ℂ) * Complex.digamma ((2 + (t : ℂ) * Complex.I) / 2) -
      (1 / 2 : ℂ) * Complex.log Real.pi‖ ≤
      (Cd * 3 + ‖(1 / 2 : ℂ) * Complex.log Real.pi‖) * (1 + |t|) := by
    have hre : (1 / 4 : ℝ) ≤ ((2 + (t : ℂ) * Complex.I) / 2).re := by
      have : ((2 + (t : ℂ) * Complex.I) / 2).re = 1 := by simp
      linarith
    have hnorm_arg : ‖(2 + (t : ℂ) * Complex.I) / 2‖ ≤ 1 + |t| := by
      have h1 : ‖2 + (t : ℂ) * Complex.I‖ ≤ |(2 + (t : ℂ) * Complex.I).re| + |(2 + (t : ℂ) * Complex.I).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      have hre2 : |(2 + (t : ℂ) * Complex.I).re| = 2 := by simp
      have him2 : |(2 + (t : ℂ) * Complex.I).im| = |t| := by simp
      rw [norm_div, Complex.norm_ofNat]
      linarith [abs_nonneg t]
    have hd := hdig _ hre
    have hhalf : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
    have hd1 : ‖(1 / 2 : ℂ) * Complex.digamma ((2 + (t : ℂ) * Complex.I) / 2)‖ ≤
        Cd * (2 + |t|) := by
      rw [norm_mul]
      calc
        ‖(1 / 2 : ℂ)‖ * ‖Complex.digamma ((2 + (t : ℂ) * Complex.I) / 2)‖
          ≤ 1 * (Cd * (1 + ‖(2 + (t : ℂ) * Complex.I) / 2‖)) :=
            mul_le_mul hhalf hd (norm_nonneg _) zero_le_one
        _ ≤ Cd * (2 + |t|) := by nlinarith
    calc
      ‖(1 / 2 : ℂ) * Complex.digamma ((2 + (t : ℂ) * Complex.I) / 2) -
          (1 / 2 : ℂ) * Complex.log Real.pi‖
        ≤ ‖(1 / 2 : ℂ) * Complex.digamma ((2 + (t : ℂ) * Complex.I) / 2)‖ +
            ‖(1 / 2 : ℂ) * Complex.log Real.pi‖ := norm_sub_le _ _
      _ ≤ Cd * (2 + |t|) + ‖(1 / 2 : ℂ) * Complex.log Real.pi‖ := by linarith
      _ ≤ (Cd * 3 + ‖(1 / 2 : ℂ) * Complex.log Real.pi‖) * (1 + |t|) := by
          nlinarith [abs_nonneg t, norm_nonneg ((1 / 2 : ℂ) * Complex.log Real.pi)]
  have hld_bound :
      ‖(1 / 2 : ℂ) * Complex.digamma ((2 + (t : ℂ) * Complex.I) / 2) -
          (1 / 2 : ℂ) * Complex.log Real.pi + logDeriv riemannZeta (2 + (t : ℂ) * Complex.I)‖ ≤
        (Cd * 3 + ‖(1 / 2 : ℂ) * Complex.log Real.pi‖ + Bζ + 1) * (1 + |t|) := by
    calc
      ‖(1 / 2 : ℂ) * Complex.digamma ((2 + (t : ℂ) * Complex.I) / 2) -
          (1 / 2 : ℂ) * Complex.log Real.pi + logDeriv riemannZeta (2 + (t : ℂ) * Complex.I)‖
        ≤ ‖(1 / 2 : ℂ) * Complex.digamma ((2 + (t : ℂ) * Complex.I) / 2) -
              (1 / 2 : ℂ) * Complex.log Real.pi‖ +
            ‖logDeriv riemannZeta (2 + (t : ℂ) * Complex.I)‖ := norm_add_le _ _
      _ ≤ (Cd * 3 + ‖(1 / 2 : ℂ) * Complex.log Real.pi‖) * (1 + |t|) + Bζ :=
          add_le_add hdig_bound (hzeta_bound t)
      _ ≤ (Cd * 3 + ‖(1 / 2 : ℂ) * Complex.log Real.pi‖ + Bζ + 1) * (1 + |t|) := by
          nlinarith [abs_nonneg t]
  calc
    ‖weilPhi f (2 + (t : ℂ) * Complex.I) + weilPhi f (-1 - (t : ℂ) * Complex.I)‖ *
        ‖(1 / 2 : ℂ) * Complex.digamma ((2 + (t : ℂ) * Complex.I) / 2) -
          (1 / 2 : ℂ) * Complex.log Real.pi + logDeriv riemannZeta (2 + (t : ℂ) * Complex.I)‖
      ≤ ((2 * Cφ) / (1 + t ^ 2) ^ 2) *
          ((Cd * 3 + ‖(1 / 2 : ℂ) * Complex.log Real.pi‖ + Bζ + 1) * (1 + |t|)) :=
        mul_le_mul (hW_bound t) hld_bound (norm_nonneg _) (by positivity)
    _ = M * (1 + |t|) / (1 + t ^ 2) ^ 2 := by dsimp [M]; ring

/-- Combined vertical-edge theorem on `Re s = 2`:
`(1 / (2π)) * ∫ t, (weilPhi f (2 + it) + weilPhi f (-1 - it)) * logDeriv completedRiemannZeta (2 + it)`
equals `weilFormZetaFull f - zetaPoleTerm f f`. -/
theorem vertical_edges_eq_weilFormZetaFull_sub_pole {f : ℝ → ℂ} (hf : IsCc2Test f) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, (weilPhi f (2 + (t : ℂ) * Complex.I) + weilPhi f (-1 - (t : ℂ) * Complex.I)) *
        logDeriv completedRiemannZeta (2 + (t : ℂ) * Complex.I) =
      weilFormZetaFull f - zetaPoleTerm f f := by
  obtain ⟨Cφ, hCφ, hφ_strip⟩ := exists_weilPhi_strip_bound hf 2
  obtain ⟨Cd, hCd, hdig⟩ := exists_norm_digamma_le_linear
  have hW_bound : ∀ t : ℝ,
      ‖weilPhi f (2 + (t : ℂ) * Complex.I) + weilPhi f (-1 - (t : ℂ) * Complex.I)‖ ≤
        (2 * Cφ) / (1 + t ^ 2) ^ 2 := by
    intro t
    have h1 : ‖weilPhi f (2 + (t : ℂ) * Complex.I)‖ ≤ Cφ / (1 + t ^ 2) ^ 2 := by
      simpa using hφ_strip (2 + (t : ℂ) * Complex.I) (by simp)
    have h2 : ‖weilPhi f (-1 - (t : ℂ) * Complex.I)‖ ≤ Cφ / (1 + t ^ 2) ^ 2 := by
      have him : (-1 - (t : ℂ) * Complex.I).im ^ 2 = t ^ 2 := by
        have : (-1 - (t : ℂ) * Complex.I).im = -t := by simp
        rw [this, neg_sq]
      simpa [him] using hφ_strip (-1 - (t : ℂ) * Complex.I) (by norm_num)
    calc
      ‖weilPhi f (2 + (t : ℂ) * Complex.I) + weilPhi f (-1 - (t : ℂ) * Complex.I)‖
        ≤ ‖weilPhi f (2 + (t : ℂ) * Complex.I)‖ + ‖weilPhi f (-1 - (t : ℂ) * Complex.I)‖ :=
          norm_add_le _ _
      _ ≤ Cφ / (1 + t ^ 2) ^ 2 + Cφ / (1 + t ^ 2) ^ 2 := add_le_add h1 h2
      _ = (2 * Cφ) / (1 + t ^ 2) ^ 2 := by ring
  have hW_cont : Continuous (fun t : ℝ =>
      weilPhi f (2 + (t : ℂ) * Complex.I) + weilPhi f (-1 - (t : ℂ) * Complex.I)) :=
    ((weilPhi_entire hf).continuous.comp (by fun_prop)).add
      ((weilPhi_entire hf).continuous.comp (by fun_prop))
  have harch_int : Integrable (fun t : ℝ =>
      (weilPhi f (2 + (t : ℂ) * Complex.I) + weilPhi f (-1 - (t : ℂ) * Complex.I)) *
        ((1 / 2 : ℂ) * Complex.digamma ((2 + (t : ℂ) * Complex.I) / 2) -
          (1 / 2 : ℂ) * Complex.log Real.pi)) := by
    have hdig_cont : Continuous (fun t : ℝ =>
        (1 / 2 : ℂ) * Complex.digamma ((2 + (t : ℂ) * Complex.I) / 2) -
          (1 / 2 : ℂ) * Complex.log Real.pi) := by
      have hcomp := differentiableOn_digamma_posRe.continuousOn.comp_continuous
        (by fun_prop : Continuous fun t : ℝ => (2 + (t : ℂ) * Complex.I) / 2)
        (fun t => by
          change 0 < ((2 + (t : ℂ) * Complex.I) / 2).re
          have : ((2 + (t : ℂ) * Complex.I) / 2).re = 1 := by simp
          linarith)
      exact (continuous_const.mul hcomp).sub continuous_const
    let M : ℝ := 2 * Cφ * (Cd * 3 + ‖(1 / 2 : ℂ) * Complex.log Real.pi‖ + 1)
    refine (integrable_linear_div_one_add_sq_sq M).mono'
      (hW_cont.mul hdig_cont).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [norm_mul]
    have hre : (1 / 4 : ℝ) ≤ ((2 + (t : ℂ) * Complex.I) / 2).re := by
      have : ((2 + (t : ℂ) * Complex.I) / 2).re = 1 := by simp
      linarith
    have hnorm_arg : ‖(2 + (t : ℂ) * Complex.I) / 2‖ ≤ 1 + |t| := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (2 + (t : ℂ) * Complex.I)
      have hre2 : |(2 + (t : ℂ) * Complex.I).re| = 2 := by simp
      have him2 : |(2 + (t : ℂ) * Complex.I).im| = |t| := by simp
      rw [norm_div, Complex.norm_ofNat]
      linarith [abs_nonneg t]
    have hd := hdig _ hre
    have hhalf : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
    have hd1 : ‖(1 / 2 : ℂ) * Complex.digamma ((2 + (t : ℂ) * Complex.I) / 2)‖ ≤
        Cd * (2 + |t|) := by
      rw [norm_mul]
      calc
        ‖(1 / 2 : ℂ)‖ * ‖Complex.digamma ((2 + (t : ℂ) * Complex.I) / 2)‖
          ≤ 1 * (Cd * (1 + ‖(2 + (t : ℂ) * Complex.I) / 2‖)) :=
            mul_le_mul hhalf hd (norm_nonneg _) zero_le_one
        _ ≤ Cd * (2 + |t|) := by nlinarith
    have hdig_bound : ‖(1 / 2 : ℂ) * Complex.digamma ((2 + (t : ℂ) * Complex.I) / 2) -
        (1 / 2 : ℂ) * Complex.log Real.pi‖ ≤
        (Cd * 3 + ‖(1 / 2 : ℂ) * Complex.log Real.pi‖ + 1) * (1 + |t|) := by
      calc
        ‖(1 / 2 : ℂ) * Complex.digamma ((2 + (t : ℂ) * Complex.I) / 2) -
            (1 / 2 : ℂ) * Complex.log Real.pi‖
          ≤ ‖(1 / 2 : ℂ) * Complex.digamma ((2 + (t : ℂ) * Complex.I) / 2)‖ +
              ‖(1 / 2 : ℂ) * Complex.log Real.pi‖ := norm_sub_le _ _
        _ ≤ Cd * (2 + |t|) + ‖(1 / 2 : ℂ) * Complex.log Real.pi‖ := by linarith
        _ ≤ (Cd * 3 + ‖(1 / 2 : ℂ) * Complex.log Real.pi‖ + 1) * (1 + |t|) := by
            nlinarith [abs_nonneg t, norm_nonneg ((1 / 2 : ℂ) * Complex.log Real.pi)]
    calc
      ‖weilPhi f (2 + (t : ℂ) * Complex.I) + weilPhi f (-1 - (t : ℂ) * Complex.I)‖ *
          ‖(1 / 2 : ℂ) * Complex.digamma ((2 + (t : ℂ) * Complex.I) / 2) -
            (1 / 2 : ℂ) * Complex.log Real.pi‖
        ≤ ((2 * Cφ) / (1 + t ^ 2) ^ 2) *
            ((Cd * 3 + ‖(1 / 2 : ℂ) * Complex.log Real.pi‖ + 1) * (1 + |t|)) :=
          mul_le_mul (hW_bound t) hdig_bound (norm_nonneg _) (by positivity)
      _ = M * (1 + |t|) / (1 + t ^ 2) ^ 2 := by dsimp [M]; ring
  have hprime_int : Integrable (fun t : ℝ =>
      (weilPhi f (2 + (t : ℂ) * Complex.I) + weilPhi f (-1 - (t : ℂ) * Complex.I)) *
        logDeriv riemannZeta (2 + (t : ℂ) * Complex.I)) := by
    have hdiff := (integrable_vertical_edge_integrand hf).sub harch_int
    refine hdiff.congr (Eventually.of_forall fun t => ?_)
    dsimp only [Pi.sub_apply]
    rw [logDeriv_completedRiemannZeta_eq_arch_add_zeta (by simp)]
    ring
  have hsplit :
      (fun t : ℝ =>
        (weilPhi f (2 + (t : ℂ) * Complex.I) + weilPhi f (-1 - (t : ℂ) * Complex.I)) *
          logDeriv completedRiemannZeta (2 + (t : ℂ) * Complex.I)) =
      fun t : ℝ =>
        (weilPhi f (2 + (t : ℂ) * Complex.I) + weilPhi f (-1 - (t : ℂ) * Complex.I)) *
          ((1 / 2 : ℂ) * Complex.digamma ((2 + (t : ℂ) * Complex.I) / 2) -
            (1 / 2 : ℂ) * Complex.log Real.pi) +
        (weilPhi f (2 + (t : ℂ) * Complex.I) + weilPhi f (-1 - (t : ℂ) * Complex.I)) *
          logDeriv riemannZeta (2 + (t : ℂ) * Complex.I) := by
    ext t
    rw [logDeriv_completedRiemannZeta_eq_arch_add_zeta (by simp), mul_add]
  rw [hsplit, integral_add harch_int hprime_int, mul_add,
    arch_vertical_integral_eq_archIntegral hf, prime_vertical_integral_eq_sum hf]
  unfold weilFormZetaFull weilFormZeta weilForm archZeta
  ring

/-- Convergence of the truncated `-T..T` vertical-edge integral as `T → ∞` to
`weilFormZetaFull f - zetaPoleTerm f f`. -/
theorem tendsto_vertical_edges_weilFormZetaFull_sub_pole {f : ℝ → ℂ} (hf : IsCc2Test f) :
    Tendsto (fun T : ℝ =>
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t in (-T)..T,
            (weilPhi f (2 + (t : ℂ) * Complex.I) + weilPhi f (-1 - (t : ℂ) * Complex.I)) *
              logDeriv completedRiemannZeta (2 + (t : ℂ) * Complex.I))
      atTop (𝓝 (weilFormZetaFull f - zetaPoleTerm f f)) := by
  have hint := integrable_vertical_edge_integrand hf
  have ht := (intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id).const_mul
    ((1 / (2 * Real.pi) : ℝ) : ℂ)
  rwa [vertical_edges_eq_weilFormZetaFull_sub_pole hf] at ht

end CombinedVerticalEdges

end HilbertPolya
