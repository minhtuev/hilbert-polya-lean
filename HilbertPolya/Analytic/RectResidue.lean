import Challenge

/-!
# `HilbertPolya.Analytic.RectResidue`

Rectangular contour residue calculus for meromorphic functions on vertical strips.
-/

open Complex MeasureTheory
open scoped Topology

namespace HilbertPolya

/-! ### Part 1: The Entire Completed Xi Function `xiEntire` -/

/-- The entire completed Riemann xi function `ξ(s) = s(s - 1)Λ₀(s) + 1 = s(s - 1)Λ(s)`. -/
noncomputable def xiEntire (s : ℂ) : ℂ :=
  s * (s - 1) * completedRiemannZeta₀ s + 1

theorem differentiable_xiEntire : Differentiable ℂ xiEntire := by
  unfold xiEntire
  exact ((differentiable_id.mul (differentiable_id.sub (differentiable_const 1))).mul
    differentiable_completedZeta₀).add (differentiable_const 1)

theorem xiEntire_eq_mul_completedRiemannZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xiEntire s = s * (s - 1) * completedRiemannZeta s := by
  rw [xiEntire, completedRiemannZeta_eq]
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp [hs0, h1s]
  ring

@[simp]
theorem xiEntire_zero : xiEntire 0 = 1 := by
  simp [xiEntire]

@[simp]
theorem xiEntire_one : xiEntire 1 = 1 := by
  simp [xiEntire]

theorem xiEntire_one_sub (s : ℂ) : xiEntire (1 - s) = xiEntire s := by
  simp only [xiEntire, completedRiemannZeta₀_one_sub]
  ring

theorem logDeriv_xiEntire_one_sub {s : ℂ} :
    logDeriv xiEntire (1 - s) = -logDeriv xiEntire s := by
  have hcomp : xiEntire ∘ (fun z : ℂ => 1 - z) = xiEntire := by
    ext z
    exact xiEntire_one_sub z
  have h1 : logDeriv (xiEntire ∘ (fun z : ℂ => 1 - z)) s =
      logDeriv xiEntire (1 - s) * deriv (fun z : ℂ => 1 - z) s :=
    logDeriv_comp (differentiable_xiEntire (1 - s))
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
  have hderiv : deriv (fun z : ℂ => 1 - z) s = -1 := by simp
  rw [hcomp, hderiv, mul_neg_one] at h1
  exact (neg_eq_iff_eq_neg.mpr h1).symm

private lemma differentiableAt_completedRiemannZeta_of_ne {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ completedRiemannZeta s := by
  have heq : completedRiemannZeta = fun z => completedRiemannZeta₀ z - 1 / z - 1 / (1 - z) := by
    ext z
    exact completedRiemannZeta_eq z
  rw [heq]
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  exact ((differentiable_completedZeta₀ s).sub
    ((differentiableAt_const (1 : ℂ)).div differentiableAt_id hs0)).sub
    ((differentiableAt_const (1 : ℂ)).div
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id) h1s)

theorem logDeriv_completedRiemannZeta_one_sub {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    logDeriv completedRiemannZeta (1 - s) = -logDeriv completedRiemannZeta s := by
  have hcomp : completedRiemannZeta ∘ (fun z : ℂ => 1 - z) = completedRiemannZeta := by
    ext z
    exact completedRiemannZeta_one_sub z
  have h1s0 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have h1s1 : (1 : ℂ) - s ≠ 1 := by
    intro h
    exact hs0 (by linear_combination -h)
  have h1 : logDeriv (completedRiemannZeta ∘ (fun z : ℂ => 1 - z)) s =
      logDeriv completedRiemannZeta (1 - s) * deriv (fun z : ℂ => 1 - z) s :=
    logDeriv_comp (differentiableAt_completedRiemannZeta_of_ne h1s0 h1s1)
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
  have hderiv : deriv (fun z : ℂ => 1 - z) s = -1 := by simp
  rw [hcomp, hderiv, mul_neg_one] at h1
  exact (neg_eq_iff_eq_neg.mpr h1).symm

theorem logDeriv_completedRiemannZeta_eq_xiEntire {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hξ : xiEntire s ≠ 0) :
    logDeriv completedRiemannZeta s = logDeriv xiEntire s - 1 / s - 1 / (s - 1) := by
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hΛ : completedRiemannZeta s ≠ 0 := by
    intro h0
    apply hξ
    rw [xiEntire_eq_mul_completedRiemannZeta hs0 hs1, h0, mul_zero]
  have hU : {z : ℂ | z ≠ 0 ∧ z ≠ 1} ∈ 𝓝 s :=
    (isOpen_ne.inter isOpen_ne).mem_nhds ⟨hs0, hs1⟩
  have hev : xiEntire =ᶠ[𝓝 s] fun z => z * (z - 1) * completedRiemannZeta z :=
    Filter.eventually_of_mem hU fun z hz => xiEntire_eq_mul_completedRiemannZeta hz.1 hz.2
  have hlog_eq : logDeriv xiEntire s =
      logDeriv (fun z => z * (z - 1) * completedRiemannZeta z) s := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hd_id : DifferentiableAt ℂ (fun z : ℂ => z) s := differentiableAt_id
  have hd_sub : DifferentiableAt ℂ (fun z : ℂ => z - 1) s :=
    differentiableAt_id.sub (differentiableAt_const 1)
  have hd_Λ : DifferentiableAt ℂ completedRiemannZeta s :=
    differentiableAt_completedRiemannZeta_of_ne hs0 hs1
  have hmul1 : logDeriv (fun z => (z * (z - 1)) * completedRiemannZeta z) s =
      logDeriv (fun z => z * (z - 1)) s + logDeriv completedRiemannZeta s :=
    logDeriv_mul s (mul_ne_zero hs0 hsub) hΛ (hd_id.mul hd_sub) hd_Λ
  have hmul2 : logDeriv (fun z => z * (z - 1)) s =
      logDeriv (fun z : ℂ => z) s + logDeriv (fun z : ℂ => z - 1) s :=
    logDeriv_mul s hs0 hsub hd_id hd_sub
  have hlog_id : logDeriv (fun z : ℂ => z) s = 1 / s := logDeriv_id s
  have hlog_sub : logDeriv (fun z : ℂ => z - 1) s = 1 / (s - 1) := by
    simp only [logDeriv_apply]
    have hd : deriv (fun z : ℂ => z - 1) s = 1 := by simp
    rw [hd]
  rw [hlog_eq, hmul1, hmul2, hlog_id, hlog_sub]
  ring

theorem xiEntire_eq_zero_iff {s : ℂ} : xiEntire s = 0 ↔ IsNontrivialZero s := by
  constructor
  · intro hξ
    have hs0 : s ≠ 0 := by
      intro h; rw [h, xiEntire_zero] at hξ; exact one_ne_zero hξ
    have hs1 : s ≠ 1 := by
      intro h; rw [h, xiEntire_one] at hξ; exact one_ne_zero hξ
    have hΛ : completedRiemannZeta s = 0 := by
      rw [xiEntire_eq_mul_completedRiemannZeta hs0 hs1] at hξ
      exact (mul_eq_zero.mp hξ).resolve_left (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
    have hre_lt_one : s.re < 1 := by
      by_contra hge
      push Not at hge
      have hζ0 : riemannZeta s = 0 := by
        rw [riemannZeta_def_of_ne_zero hs0, hΛ, zero_div]
      exact riemannZeta_ne_zero_of_one_le_re hge hζ0
    have hre_pos : 0 < s.re := by
      by_contra hle
      push Not at hle
      have h1s_ge : 1 ≤ (1 - s).re := by simp; linarith
      have h1s0 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
      have hΛ1s : completedRiemannZeta (1 - s) = 0 := by
        rw [completedRiemannZeta_one_sub, hΛ]
      have hζ0 : riemannZeta (1 - s) = 0 := by
        rw [riemannZeta_def_of_ne_zero h1s0, hΛ1s, zero_div]
      exact riemannZeta_ne_zero_of_one_le_re h1s_ge hζ0
    have hζ : riemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero hs0, hΛ, zero_div]
    exact ⟨hζ, hre_pos, hre_lt_one⟩
  · rintro ⟨hζ, hpos, hlt⟩
    have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hpos; exact lt_irrefl 0 hpos
    have hs1 : s ≠ 1 := fun h => by rw [h, one_re] at hlt; exact lt_irrefl 1 hlt
    have hΓ : s.Gammaℝ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hpos
    have hΛ : completedRiemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero hs0] at hζ
      exact (div_eq_zero_iff.mp hζ).resolve_right hΓ
    rw [xiEntire_eq_mul_completedRiemannZeta hs0 hs1, hΛ, mul_zero]

theorem analyticOrderNatAt_xiEntire_eq_zeroOrder {s : ℂ} (hs : IsNontrivialZero s) :
    analyticOrderNatAt xiEntire s = zeroOrder s := by
  have hs0 : s ≠ 0 := fun h => by
    have hpos := hs.2.1; rw [h, zero_re] at hpos; exact lt_irrefl 0 hpos
  have hs1 : s ≠ 1 := fun h => by
    have hlt := hs.2.2; rw [h, one_re] at hlt; exact lt_irrefl 1 hlt
  have hΓ : s.Gammaℝ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs.2.1
  have hU : {z : ℂ | z ≠ 0 ∧ z ≠ 1} ∈ 𝓝 s :=
    (isOpen_ne.inter isOpen_ne).mem_nhds ⟨hs0, hs1⟩
  have hev : (fun z => xiEntire z * z.Gammaℝ⁻¹) =ᶠ[𝓝 s]
      fun z => z * (z - 1) * riemannZeta z := by
    refine Filter.eventually_of_mem hU fun z hz => ?_
    dsimp only
    rw [xiEntire_eq_mul_completedRiemannZeta hz.1 hz.2, riemannZeta_def_of_ne_zero hz.1,
      div_eq_mul_inv, mul_assoc]
  have ha_xi : AnalyticAt ℂ xiEntire s := differentiable_xiEntire.analyticAt s
  have ha_Γ : AnalyticAt ℂ (fun z : ℂ => z.Gammaℝ⁻¹) s :=
    Complex.differentiable_Gammaℝ_inv.analyticAt s
  have ha_poly : AnalyticAt ℂ (fun z : ℂ => z * (z - 1)) s := by fun_prop
  have ha_ζ : AnalyticAt ℂ riemannZeta s := by
    have hopen : IsOpen {z : ℂ | z ≠ 1} := isOpen_ne
    have hdiff : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} :=
      fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
    exact (hdiff.analyticOnNhd hopen) s hs1
  have hord_eq : analyticOrderAt (fun z => xiEntire z * z.Gammaℝ⁻¹) s =
      analyticOrderAt (fun z => z * (z - 1) * riemannZeta z) s :=
    analyticOrderAt_congr hev
  have hord_Γ : analyticOrderAt (fun z : ℂ => z.Gammaℝ⁻¹) s = 0 :=
    ha_Γ.analyticOrderAt_eq_zero.mpr (inv_ne_zero hΓ)
  have hord_poly : analyticOrderAt (fun z : ℂ => z * (z - 1)) s = 0 :=
    ha_poly.analyticOrderAt_eq_zero.mpr (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
  have hLHS : analyticOrderAt (fun z => xiEntire z * z.Gammaℝ⁻¹) s =
      analyticOrderAt xiEntire s := by
    change analyticOrderAt (xiEntire * fun z : ℂ => z.Gammaℝ⁻¹) s = _
    rw [analyticOrderAt_mul ha_xi ha_Γ, hord_Γ, add_zero]
  have hRHS : analyticOrderAt (fun z => z * (z - 1) * riemannZeta z) s =
      analyticOrderAt riemannZeta s := by
    change analyticOrderAt ((fun z : ℂ => z * (z - 1)) * riemannZeta) s = _
    rw [analyticOrderAt_mul ha_poly ha_ζ, hord_poly, zero_add]
  have hord : analyticOrderAt xiEntire s = analyticOrderAt riemannZeta s := by
    rw [← hLHS, hord_eq, hRHS]
  simp only [zeroOrder, analyticOrderNatAt, hord]

/-! ### Part 2: General Cauchy Integral Formula on a Rectangle -/

/-- Counterclockwise boundary integral of `F : ℂ → ℂ` around the rectangle `[a, b] × [c, d]`,
matching Mathlib's `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`. -/
noncomputable def rectBoundaryIntegral (F : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x in a..b, F ((x : ℂ) + (c : ℂ) * Complex.I)) -
  (∫ x in a..b, F ((x : ℂ) + (d : ℂ) * Complex.I)) +
  Complex.I * (∫ y in c..d, F ((b : ℂ) + (y : ℂ) * Complex.I)) -
  Complex.I * (∫ y in c..d, F ((a : ℂ) + (y : ℂ) * Complex.I))

theorem rectBoundaryIntegral_eq_zero_of_differentiableOn {F : ℂ → ℂ} {a b c d : ℝ}
    (hF : DifferentiableOn ℂ F (Set.uIcc a b ×ℂ Set.uIcc c d)) :
    rectBoundaryIntegral F a b c d = 0 := by
  let z : ℂ := (a : ℂ) + (c : ℂ) * Complex.I
  let w : ℂ := (b : ℂ) + (d : ℂ) * Complex.I
  have hz_re : z.re = a := by simp [z]
  have hz_im : z.im = c := by simp [z]
  have hw_re : w.re = b := by simp [w]
  have hw_im : w.im = d := by simp [w]
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w
    (by simpa [hz_re, hz_im, hw_re, hw_im] using hF)
  simpa [rectBoundaryIntegral, hz_re, hz_im, hw_re, hw_im, smul_eq_mul] using h

private lemma intervalIntegrable_comp_of_differentiableAt (F : ℂ → ℂ) (γ : ℝ → ℂ) {a b : ℝ}
    (hγ : Continuous γ) (hF : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℂ F (γ t)) :
    IntervalIntegrable (fun t => F (γ t)) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  intro t ht
  exact (ContinuousAt.comp (g := F) (f := γ) (hF t ht).continuousAt hγ.continuousAt).continuousWithinAt

private lemma rect_edges_integrable_of_differentiableAt (F : ℂ → ℂ) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ∀ s : ℂ,
      ((s.re ∈ Set.Icc a b ∧ (s.im = c ∨ s.im = d)) ∨
       (s.im ∈ Set.Icc c d ∧ (s.re = a ∨ s.re = b))) → DifferentiableAt ℂ F s) :
    IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (c : ℂ) * Complex.I)) volume a b ∧
    IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (d : ℂ) * Complex.I)) volume a b ∧
    IntervalIntegrable (fun y : ℝ => F ((b : ℂ) + (y : ℂ) * Complex.I)) volume c d ∧
    IntervalIntegrable (fun y : ℝ => F ((a : ℂ) + (y : ℂ) * Complex.I)) volume c d := by
  have hlin_h : ∀ (y₀ : ℝ), Continuous (fun x : ℝ => (x : ℂ) + (y₀ : ℂ) * Complex.I) := fun y₀ =>
    Continuous.add Complex.continuous_ofReal continuous_const
  have hlin_v : ∀ (x₀ : ℝ), Continuous (fun y : ℝ => (x₀ : ℂ) + (y : ℂ) * Complex.I) := fun x₀ =>
    Continuous.add continuous_const (Continuous.mul Complex.continuous_ofReal continuous_const)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact intervalIntegrable_comp_of_differentiableAt F _ (hlin_h c) fun x hx =>
      hF _ (Or.inl ⟨by simpa [Set.uIcc_of_le hab] using hx, Or.inl (by simp)⟩)
  · exact intervalIntegrable_comp_of_differentiableAt F _ (hlin_h d) fun x hx =>
      hF _ (Or.inl ⟨by simpa [Set.uIcc_of_le hab] using hx, Or.inr (by simp)⟩)
  · exact intervalIntegrable_comp_of_differentiableAt F _ (hlin_v b) fun y hy =>
      hF _ (Or.inr ⟨by simpa [Set.uIcc_of_le hcd] using hy, Or.inr (by simp)⟩)
  · exact intervalIntegrable_comp_of_differentiableAt F _ (hlin_v a) fun y hy =>
      hF _ (Or.inr ⟨by simpa [Set.uIcc_of_le hcd] using hy, Or.inl (by simp)⟩)

private lemma intervalIntegrable_finset_sum_fun {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ S, f i x) volume a b := by
  have h := IntervalIntegrable.sum S hf
  have heq : (∑ i ∈ S, f i) = fun x => ∑ i ∈ S, f i x := by
    ext x; simp [Finset.sum_apply]
  rwa [heq] at h

private lemma rectBoundaryIntegral_zero (a b c d : ℝ) :
    rectBoundaryIntegral (fun _ => 0) a b c d = 0 := by
  simp [rectBoundaryIntegral]

private lemma rectBoundaryIntegral_congr_bdy {F G : ℂ → ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hFG : ∀ s : ℂ,
      ((s.re ∈ Set.Icc a b ∧ (s.im = c ∨ s.im = d)) ∨
       (s.im ∈ Set.Icc c d ∧ (s.re = a ∨ s.re = b))) → F s = G s) :
    rectBoundaryIntegral F a b c d = rectBoundaryIntegral G a b c d := by
  have hbot : ∫ x in a..b, F ((x : ℂ) + (c : ℂ) * Complex.I) =
      ∫ x in a..b, G ((x : ℂ) + (c : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [Set.uIcc_of_le hab] at hx
      exact hFG _ (Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩)
  have htop : ∫ x in a..b, F ((x : ℂ) + (d : ℂ) * Complex.I) =
      ∫ x in a..b, G ((x : ℂ) + (d : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [Set.uIcc_of_le hab] at hx
      exact hFG _ (Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)
  have hright : ∫ y in c..d, F ((b : ℂ) + (y : ℂ) * Complex.I) =
      ∫ y in c..d, G ((b : ℂ) + (y : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr fun y hy => by
      rw [Set.uIcc_of_le hcd] at hy
      exact hFG _ (Or.inr ⟨by simpa using hy, Or.inr (by simp)⟩)
  have hleft : ∫ y in c..d, F ((a : ℂ) + (y : ℂ) * Complex.I) =
      ∫ y in c..d, G ((a : ℂ) + (y : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr fun y hy => by
      rw [Set.uIcc_of_le hcd] at hy
      exact hFG _ (Or.inr ⟨by simpa using hy, Or.inl (by simp)⟩)
  simp only [rectBoundaryIntegral, hbot, htop, hright, hleft]

private lemma rectBoundaryIntegral_add {F G : ℂ → ℂ} {a b c d : ℝ}
    (hFbot : IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (c : ℂ) * Complex.I)) volume a b)
    (hFtop : IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (d : ℂ) * Complex.I)) volume a b)
    (hFright : IntervalIntegrable (fun y : ℝ => F ((b : ℂ) + (y : ℂ) * Complex.I)) volume c d)
    (hFleft : IntervalIntegrable (fun y : ℝ => F ((a : ℂ) + (y : ℂ) * Complex.I)) volume c d)
    (hGbot : IntervalIntegrable (fun x : ℝ => G ((x : ℂ) + (c : ℂ) * Complex.I)) volume a b)
    (hGtop : IntervalIntegrable (fun x : ℝ => G ((x : ℂ) + (d : ℂ) * Complex.I)) volume a b)
    (hGright : IntervalIntegrable (fun y : ℝ => G ((b : ℂ) + (y : ℂ) * Complex.I)) volume c d)
    (hGleft : IntervalIntegrable (fun y : ℝ => G ((a : ℂ) + (y : ℂ) * Complex.I)) volume c d) :
    rectBoundaryIntegral (fun s => F s + G s) a b c d =
      rectBoundaryIntegral F a b c d + rectBoundaryIntegral G a b c d := by
  simp only [rectBoundaryIntegral]
  rw [intervalIntegral.integral_add hFbot hGbot,
      intervalIntegral.integral_add hFtop hGtop,
      intervalIntegral.integral_add hFright hGright,
      intervalIntegral.integral_add hFleft hGleft]
  ring

private lemma rectBoundaryIntegral_sub {F G : ℂ → ℂ} {a b c d : ℝ}
    (hFbot : IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (c : ℂ) * Complex.I)) volume a b)
    (hFtop : IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (d : ℂ) * Complex.I)) volume a b)
    (hFright : IntervalIntegrable (fun y : ℝ => F ((b : ℂ) + (y : ℂ) * Complex.I)) volume c d)
    (hFleft : IntervalIntegrable (fun y : ℝ => F ((a : ℂ) + (y : ℂ) * Complex.I)) volume c d)
    (hGbot : IntervalIntegrable (fun x : ℝ => G ((x : ℂ) + (c : ℂ) * Complex.I)) volume a b)
    (hGtop : IntervalIntegrable (fun x : ℝ => G ((x : ℂ) + (d : ℂ) * Complex.I)) volume a b)
    (hGright : IntervalIntegrable (fun y : ℝ => G ((b : ℂ) + (y : ℂ) * Complex.I)) volume c d)
    (hGleft : IntervalIntegrable (fun y : ℝ => G ((a : ℂ) + (y : ℂ) * Complex.I)) volume c d) :
    rectBoundaryIntegral (fun s => F s - G s) a b c d =
      rectBoundaryIntegral F a b c d - rectBoundaryIntegral G a b c d := by
  simp only [rectBoundaryIntegral]
  rw [intervalIntegral.integral_sub hFbot hGbot,
      intervalIntegral.integral_sub hFtop hGtop,
      intervalIntegral.integral_sub hFright hGright,
      intervalIntegral.integral_sub hFleft hGleft]
  ring

private lemma rectBoundaryIntegral_const_mul (k : ℂ) (F : ℂ → ℂ) (a b c d : ℝ) :
    rectBoundaryIntegral (fun s => k * F s) a b c d = k * rectBoundaryIntegral F a b c d := by
  simp only [rectBoundaryIntegral, intervalIntegral.integral_const_mul]
  ring

private lemma rectBoundaryIntegral_finset_sum {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ)
    {a b c d : ℝ}
    (hbot : ∀ i ∈ S, IntervalIntegrable (fun x : ℝ => F i ((x : ℂ) + (c : ℂ) * Complex.I)) volume a b)
    (htop : ∀ i ∈ S, IntervalIntegrable (fun x : ℝ => F i ((x : ℂ) + (d : ℂ) * Complex.I)) volume a b)
    (hright : ∀ i ∈ S, IntervalIntegrable (fun y : ℝ => F i ((b : ℂ) + (y : ℂ) * Complex.I)) volume c d)
    (hleft : ∀ i ∈ S, IntervalIntegrable (fun y : ℝ => F i ((a : ℂ) + (y : ℂ) * Complex.I)) volume c d) :
    rectBoundaryIntegral (fun s => ∑ i ∈ S, F i s) a b c d =
      ∑ i ∈ S, rectBoundaryIntegral (F i) a b c d := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using rectBoundaryIntegral_zero a b c d
  | @insert j S' hj ih =>
    have hbot' : ∀ i ∈ S', IntervalIntegrable (fun x : ℝ => F i ((x : ℂ) + (c : ℂ) * Complex.I)) volume a b :=
      fun i hi => hbot i (Finset.mem_insert_of_mem hi)
    have htop' : ∀ i ∈ S', IntervalIntegrable (fun x : ℝ => F i ((x : ℂ) + (d : ℂ) * Complex.I)) volume a b :=
      fun i hi => htop i (Finset.mem_insert_of_mem hi)
    have hright' : ∀ i ∈ S', IntervalIntegrable (fun y : ℝ => F i ((b : ℂ) + (y : ℂ) * Complex.I)) volume c d :=
      fun i hi => hright i (Finset.mem_insert_of_mem hi)
    have hleft' : ∀ i ∈ S', IntervalIntegrable (fun y : ℝ => F i ((a : ℂ) + (y : ℂ) * Complex.I)) volume c d :=
      fun i hi => hleft i (Finset.mem_insert_of_mem hi)
    have hsum_eq : (fun s => ∑ i ∈ insert j S', F i s) =
        fun s => F j s + ∑ i ∈ S', F i s := by
      ext s; exact Finset.sum_insert hj
    rw [hsum_eq,
      rectBoundaryIntegral_add
        (hbot j (Finset.mem_insert_self j S'))
        (htop j (Finset.mem_insert_self j S'))
        (hright j (Finset.mem_insert_self j S'))
        (hleft j (Finset.mem_insert_self j S'))
        (intervalIntegrable_finset_sum_fun S' _ hbot')
        (intervalIntegrable_finset_sum_fun S' _ htop')
        (intervalIntegrable_finset_sum_fun S' _ hright')
        (intervalIntegrable_finset_sum_fun S' _ hleft'),
      ih hbot' htop' hright' hleft', Finset.sum_insert hj]

private lemma intervalIntegral_inv_sub_add_mul_I (α β x₀ Δ : ℝ) (hΔ : Δ ≠ 0) :
    ∫ x in α..β, (1 : ℂ) / (((x - x₀ : ℝ) : ℂ) + (Δ : ℂ) * Complex.I) =
      (((Real.log ((β - x₀) ^ 2 + Δ ^ 2) - Real.log ((α - x₀) ^ 2 + Δ ^ 2)) / 2 : ℝ) : ℂ) -
      (((Real.arctan ((β - x₀) / Δ) - Real.arctan ((α - x₀) / Δ) : ℝ) : ℂ) * Complex.I) := by
  have hpos : ∀ x : ℝ, 0 < (x - x₀) ^ 2 + Δ ^ 2 := fun x =>
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hΔ)
  have hsplit : ∀ x : ℝ,
      (1 : ℂ) / (((x - x₀ : ℝ) : ℂ) + (Δ : ℂ) * Complex.I) =
        (((x - x₀) / ((x - x₀) ^ 2 + Δ ^ 2) : ℝ) : ℂ) -
        (((Δ / ((x - x₀) ^ 2 + Δ ^ 2) : ℝ) : ℂ) * Complex.I) := by
    intro x
    have hden_r : (x - x₀) ^ 2 + Δ ^ 2 ≠ 0 := (hpos x).ne'
    have hden_c : (((x - x₀ : ℝ) : ℂ) + (Δ : ℂ) * Complex.I) ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      exact hΔ this
    have hden_c2 : (((x - x₀) ^ 2 + Δ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_r
    rw [div_eq_iff hden_c]
    have hmul : ((((x - x₀ : ℝ) : ℂ) - (Δ : ℂ) * Complex.I)) *
        (((x - x₀ : ℝ) : ℂ) + (Δ : ℂ) * Complex.I) =
        (((x - x₀) ^ 2 + Δ ^ 2 : ℝ) : ℂ) := by
      push_cast
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -((Δ : ℂ) ^ 2) * hI
    push_cast
    calc (1 : ℂ) = (((x - x₀) ^ 2 + Δ ^ 2 : ℝ) : ℂ) / (((x - x₀) ^ 2 + Δ ^ 2 : ℝ) : ℂ) :=
            (div_self hden_c2).symm
      _ = ((((x - x₀ : ℝ) : ℂ) - (Δ : ℂ) * Complex.I) / (((x - x₀) ^ 2 + Δ ^ 2 : ℝ) : ℂ)) *
            (((x - x₀ : ℝ) : ℂ) + (Δ : ℂ) * Complex.I) := by
            rw [div_mul_eq_mul_div, hmul]
      _ = _ := by push_cast; ring
  have hre_deriv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => Real.log ((t - x₀) ^ 2 + Δ ^ 2) / 2)
        ((x - x₀) / ((x - x₀) ^ 2 + Δ ^ 2)) x := by
    intro x
    have hsub : HasDerivAt (fun t : ℝ => t - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
    have hsq : HasDerivAt (fun t : ℝ => (t - x₀) ^ 2 + Δ ^ 2) (2 * (x - x₀)) x := by
      simpa [pow_one, mul_one] using (hsub.pow 2).add_const (Δ ^ 2)
    have hlog := (hsq.log (hpos x).ne').div_const 2
    exact hlog.congr_deriv (by field_simp [(hpos x).ne'])
  have him_deriv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => Real.arctan ((t - x₀) / Δ))
        (Δ / ((x - x₀) ^ 2 + Δ ^ 2)) x := by
    intro x
    have hsub : HasDerivAt (fun t : ℝ => t - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
    have hatan := (hsub.div_const Δ).arctan
    exact hatan.congr_deriv (by
      have hden1 : 1 + ((x - x₀) / Δ) ^ 2 ≠ 0 := by positivity
      field_simp [hΔ, (hpos x).ne', hden1]
      ring)
  have hre_cont : Continuous (fun x : ℝ => (x - x₀) / ((x - x₀) ^ 2 + Δ ^ 2)) := by
    refine Continuous.div (continuous_id.sub continuous_const)
      (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      fun x => (hpos x).ne'
  have him_cont : Continuous (fun x : ℝ => Δ / ((x - x₀) ^ 2 + Δ ^ 2)) := by
    refine Continuous.div continuous_const
      (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      fun x => (hpos x).ne'
  have hre_int : ∫ x in α..β, (x - x₀) / ((x - x₀) ^ 2 + Δ ^ 2) =
      (Real.log ((β - x₀) ^ 2 + Δ ^ 2) - Real.log ((α - x₀) ^ 2 + Δ ^ 2)) / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hre_deriv x)
      (hre_cont.intervalIntegrable α β)]
    ring
  have him_int : ∫ x in α..β, Δ / ((x - x₀) ^ 2 + Δ ^ 2) =
      Real.arctan ((β - x₀) / Δ) - Real.arctan ((α - x₀) / Δ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => him_deriv x)
      (him_cont.intervalIntegrable α β)
  have h1 : IntervalIntegrable (fun x : ℝ => (((x - x₀) / ((x - x₀) ^ 2 + Δ ^ 2) : ℝ) : ℂ))
      volume α β :=
    (Complex.continuous_ofReal.comp hre_cont).intervalIntegrable α β
  have h2 : IntervalIntegrable
      (fun x : ℝ => (((Δ / ((x - x₀) ^ 2 + Δ ^ 2) : ℝ) : ℂ) * Complex.I)) volume α β :=
    (Continuous.mul (Complex.continuous_ofReal.comp him_cont) continuous_const).intervalIntegrable α β
  calc ∫ x in α..β, (1 : ℂ) / (((x - x₀ : ℝ) : ℂ) + (Δ : ℂ) * Complex.I)
      = ∫ x in α..β, ((((x - x₀) / ((x - x₀) ^ 2 + Δ ^ 2) : ℝ) : ℂ) -
          (((Δ / ((x - x₀) ^ 2 + Δ ^ 2) : ℝ) : ℂ) * Complex.I)) :=
        intervalIntegral.integral_congr fun x _ => hsplit x
    _ = (∫ x in α..β, (((x - x₀) / ((x - x₀) ^ 2 + Δ ^ 2) : ℝ) : ℂ)) -
        (∫ x in α..β, (((Δ / ((x - x₀) ^ 2 + Δ ^ 2) : ℝ) : ℂ) * Complex.I)) :=
        intervalIntegral.integral_sub h1 h2
    _ = ((∫ x in α..β, (x - x₀) / ((x - x₀) ^ 2 + Δ ^ 2) : ℝ) : ℂ) -
        (((∫ x in α..β, Δ / ((x - x₀) ^ 2 + Δ ^ 2) : ℝ) : ℂ) * Complex.I) := by
        rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const,
          intervalIntegral.integral_ofReal]
    _ = _ := by rw [hre_int, him_int]

private lemma arctan_div_add_arctan_div {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.arctan (u / v) + Real.arctan (v / u) = Real.pi / 2 := by
  have h := Real.arctan_inv_of_pos (div_pos hu hv)
  rw [inv_div] at h
  linarith

private lemma rectBoundaryIntegral_inv_sub {a b c d : ℝ} {z₀ : ℂ}
    (ha : a < z₀.re) (hb : z₀.re < b) (hc : c < z₀.im) (hd : z₀.im < d) :
    rectBoundaryIntegral (fun s => 1 / (s - z₀)) a b c d = 2 * Real.pi * Complex.I := by
  set x₀ : ℝ := z₀.re
  set y₀ : ℝ := z₀.im
  set p₁ : ℝ := x₀ - a
  set p₂ : ℝ := b - x₀
  set q₁ : ℝ := y₀ - c
  set q₂ : ℝ := d - y₀
  have hp₁ : 0 < p₁ := sub_pos.mpr ha
  have hp₂ : 0 < p₂ := sub_pos.mpr hb
  have hq₁ : 0 < q₁ := sub_pos.mpr hc
  have hq₂ : 0 < q₂ := sub_pos.mpr hd
  have hz₀_eq : z₀ = (x₀ : ℂ) + (y₀ : ℂ) * Complex.I := (Complex.re_add_im z₀).symm
  have hbot : ∫ x in a..b, (1 : ℂ) / ((x : ℂ) + (c : ℂ) * Complex.I - z₀) =
      (((Real.log (p₂ ^ 2 + q₁ ^ 2) - Real.log (p₁ ^ 2 + q₁ ^ 2)) / 2 : ℝ) : ℂ) +
      (((Real.arctan (p₂ / q₁) + Real.arctan (p₁ / q₁) : ℝ) : ℂ) * Complex.I) := by
    have hcongr : ∫ x in a..b, (1 : ℂ) / ((x : ℂ) + (c : ℂ) * Complex.I - z₀) =
        ∫ x in a..b, (1 : ℂ) / (((x - x₀ : ℝ) : ℂ) + ((-q₁ : ℝ) : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [hz₀_eq]; congr 1; simp only [q₁]; push_cast; ring
    rw [hcongr, intervalIntegral_inv_sub_add_mul_I a b x₀ (-q₁) (neg_ne_zero.mpr hq₁.ne')]
    have h1 : (a - x₀ : ℝ) = -p₁ := by simp [p₁]
    have h2 : (b - x₀ : ℝ) = p₂ := rfl
    rw [h1, h2]
    simp only [neg_sq, div_neg, neg_div, neg_neg, Real.arctan_neg]
    push_cast
    ring
  have htop : ∫ x in a..b, (1 : ℂ) / ((x : ℂ) + (d : ℂ) * Complex.I - z₀) =
      (((Real.log (p₂ ^ 2 + q₂ ^ 2) - Real.log (p₁ ^ 2 + q₂ ^ 2)) / 2 : ℝ) : ℂ) -
      (((Real.arctan (p₂ / q₂) + Real.arctan (p₁ / q₂) : ℝ) : ℂ) * Complex.I) := by
    have hcongr : ∫ x in a..b, (1 : ℂ) / ((x : ℂ) + (d : ℂ) * Complex.I - z₀) =
        ∫ x in a..b, (1 : ℂ) / (((x - x₀ : ℝ) : ℂ) + (q₂ : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [hz₀_eq]; congr 1; simp only [q₂]; push_cast; ring
    rw [hcongr, intervalIntegral_inv_sub_add_mul_I a b x₀ q₂ hq₂.ne']
    have h1 : (a - x₀ : ℝ) = -p₁ := by simp [p₁]
    have h2 : (b - x₀ : ℝ) = p₂ := rfl
    rw [h1, h2]
    simp only [neg_sq, neg_div, Real.arctan_neg]
    push_cast
    ring
  have hvert_id : ∀ (δ y : ℝ),
      Complex.I * ((1 : ℂ) / ((δ : ℂ) + ((y - y₀ : ℝ) : ℂ) * Complex.I)) =
        (1 : ℂ) / (((y - y₀ : ℝ) : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I) := by
    intro δ y
    have hI : Complex.I * (((y - y₀ : ℝ) : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I) =
        (δ : ℂ) + ((y - y₀ : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination -(δ : ℂ) * Complex.I_sq
    rw [← hI, mul_div_assoc', mul_one, div_mul_eq_div_div, div_self Complex.I_ne_zero]
  have hright : Complex.I * ∫ y in c..d, (1 : ℂ) / ((b : ℂ) + (y : ℂ) * Complex.I - z₀) =
      (((Real.log (p₂ ^ 2 + q₂ ^ 2) - Real.log (p₂ ^ 2 + q₁ ^ 2)) / 2 : ℝ) : ℂ) +
      (((Real.arctan (q₂ / p₂) + Real.arctan (q₁ / p₂) : ℝ) : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    have hcongr : ∫ y in c..d, Complex.I * ((1 : ℂ) / ((b : ℂ) + (y : ℂ) * Complex.I - z₀)) =
        ∫ y in c..d, (1 : ℂ) / (((y - y₀ : ℝ) : ℂ) + ((-p₂ : ℝ) : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [← hvert_id p₂ y, hz₀_eq]
      congr 2; simp only [p₂]; push_cast; ring
    rw [hcongr, intervalIntegral_inv_sub_add_mul_I c d y₀ (-p₂) (neg_ne_zero.mpr hp₂.ne')]
    have h1 : (c - y₀ : ℝ) = -q₁ := by simp [q₁]
    have h2 : (d - y₀ : ℝ) = q₂ := rfl
    rw [h1, h2]
    simp only [neg_sq, div_neg, neg_div, neg_neg, Real.arctan_neg, add_comm (q₂ ^ 2), add_comm (q₁ ^ 2)]
    push_cast
    ring
  have hleft : Complex.I * ∫ y in c..d, (1 : ℂ) / ((a : ℂ) + (y : ℂ) * Complex.I - z₀) =
      (((Real.log (p₁ ^ 2 + q₂ ^ 2) - Real.log (p₁ ^ 2 + q₁ ^ 2)) / 2 : ℝ) : ℂ) -
      (((Real.arctan (q₂ / p₁) + Real.arctan (q₁ / p₁) : ℝ) : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    have hcongr : ∫ y in c..d, Complex.I * ((1 : ℂ) / ((a : ℂ) + (y : ℂ) * Complex.I - z₀)) =
        ∫ y in c..d, (1 : ℂ) / (((y - y₀ : ℝ) : ℂ) + (p₁ : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun y _ => ?_
      have hv := hvert_id (-p₁) y
      rw [neg_neg] at hv
      rw [← hv, hz₀_eq]
      congr 2; simp only [p₁]; push_cast; ring
    rw [hcongr, intervalIntegral_inv_sub_add_mul_I c d y₀ p₁ hp₁.ne']
    have h1 : (c - y₀ : ℝ) = -q₁ := by simp [q₁]
    have h2 : (d - y₀ : ℝ) = q₂ := rfl
    rw [h1, h2]
    simp only [neg_sq, neg_div, Real.arctan_neg, add_comm (q₂ ^ 2), add_comm (q₁ ^ 2)]
    push_cast
    ring
  unfold rectBoundaryIntegral
  rw [hbot, htop, hright, hleft]
  have ha1 := arctan_div_add_arctan_div hp₂ hq₁
  have ha2 := arctan_div_add_arctan_div hp₁ hq₁
  have ha3 := arctan_div_add_arctan_div hp₂ hq₂
  have ha4 := arctan_div_add_arctan_div hp₁ hq₂
  have hsum :
      (Real.arctan (p₂ / q₁) + Real.arctan (p₁ / q₁)) +
      (Real.arctan (p₂ / q₂) + Real.arctan (p₁ / q₂)) +
      (Real.arctan (q₂ / p₂) + Real.arctan (q₁ / p₂)) +
      (Real.arctan (q₂ / p₁) + Real.arctan (q₁ / p₁)) = 2 * Real.pi := by
    linarith
  have hsum_c :
      (((Real.arctan (p₂ / q₁) + Real.arctan (p₁ / q₁) : ℝ) : ℂ) +
       ((Real.arctan (p₂ / q₂) + Real.arctan (p₁ / q₂) : ℝ) : ℂ) +
       ((Real.arctan (q₂ / p₂) + Real.arctan (q₁ / p₂) : ℝ) : ℂ) +
       ((Real.arctan (q₂ / p₁) + Real.arctan (q₁ / p₁) : ℝ) : ℂ)) =
      2 * (Real.pi : ℂ) := by
    exact_mod_cast hsum
  have hlog_c :
      (((Real.log (p₂ ^ 2 + q₁ ^ 2) - Real.log (p₁ ^ 2 + q₁ ^ 2)) / 2 : ℝ) : ℂ) -
      (((Real.log (p₂ ^ 2 + q₂ ^ 2) - Real.log (p₁ ^ 2 + q₂ ^ 2)) / 2 : ℝ) : ℂ) +
      (((Real.log (p₂ ^ 2 + q₂ ^ 2) - Real.log (p₂ ^ 2 + q₁ ^ 2)) / 2 : ℝ) : ℂ) -
      (((Real.log (p₁ ^ 2 + q₂ ^ 2) - Real.log (p₁ ^ 2 + q₁ ^ 2)) / 2 : ℝ) : ℂ) = 0 := by
    have hlog_r :
        (Real.log (p₂ ^ 2 + q₁ ^ 2) - Real.log (p₁ ^ 2 + q₁ ^ 2)) / 2 -
        (Real.log (p₂ ^ 2 + q₂ ^ 2) - Real.log (p₁ ^ 2 + q₂ ^ 2)) / 2 +
        (Real.log (p₂ ^ 2 + q₂ ^ 2) - Real.log (p₂ ^ 2 + q₁ ^ 2)) / 2 -
        (Real.log (p₁ ^ 2 + q₂ ^ 2) - Real.log (p₁ ^ 2 + q₁ ^ 2)) / 2 = 0 := by ring
    exact_mod_cast hlog_r
  linear_combination hlog_c + hsum_c * Complex.I

theorem rectBoundaryIntegral_div_sub {Φ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ)
    {a b c d : ℝ} {z₀ : ℂ}
    (ha : a < z₀.re) (hb : z₀.re < b) (hc : c < z₀.im) (hd : z₀.im < d) :
    rectBoundaryIntegral (fun s => Φ s / (s - z₀)) a b c d =
      2 * Real.pi * Complex.I * Φ z₀ := by
  have hdslope : Differentiable ℂ (dslope Φ z₀) :=
    differentiableOn_univ.mp <|
      (Complex.differentiableOn_dslope Filter.univ_mem).mpr (differentiableOn_univ.mpr hΦ)
  have h0 : rectBoundaryIntegral (dslope Φ z₀) a b c d = 0 :=
    rectBoundaryIntegral_eq_zero_of_differentiableOn hdslope.differentiableOn
  have hinv := rectBoundaryIntegral_inv_sub ha hb hc hd
  have hbdy_ne : ∀ s : ℂ,
      ((s.re ∈ Set.Icc a b ∧ (s.im = c ∨ s.im = d)) ∨
       (s.im ∈ Set.Icc c d ∧ (s.re = a ∨ s.re = b))) → s - z₀ ≠ 0 := by
    intro s hs hzero
    have hsz : s = z₀ := sub_eq_zero.mp hzero
    subst hsz
    rcases hs with ⟨_, h1 | h2⟩ | ⟨_, h1 | h2⟩ <;> linarith
  have hcongr : rectBoundaryIntegral (fun s => Φ s / (s - z₀)) a b c d =
      rectBoundaryIntegral (fun s => dslope Φ z₀ s + Φ z₀ * (1 / (s - z₀))) a b c d := by
    refine rectBoundaryIntegral_congr_bdy (by linarith) (by linarith) fun s hs => ?_
    have hne := hbdy_ne s hs
    have hd_eq : (s - z₀) * dslope Φ z₀ s = Φ s - Φ z₀ := by
      simpa [smul_eq_mul] using sub_smul_dslope Φ z₀ s
    field_simp [hne]
    linear_combination -hd_eq
  have hdiff_inv : ∀ s : ℂ, s - z₀ ≠ 0 →
      DifferentiableAt ℂ (fun w => Φ z₀ * (1 / (w - z₀))) s := fun s hne =>
    (differentiableAt_const (Φ z₀)).mul
      ((differentiableAt_const (1 : ℂ)).div (differentiableAt_id.sub (differentiableAt_const z₀)) hne)
  have hab : a ≤ b := by linarith
  have hcd : c ≤ d := by linarith
  obtain ⟨hd1, hd2, hd3, hd4⟩ := rect_edges_integrable_of_differentiableAt (dslope Φ z₀) hab hcd
    fun s _ => hdslope s
  obtain ⟨hi1, hi2, hi3, hi4⟩ := rect_edges_integrable_of_differentiableAt
    (fun w => Φ z₀ * (1 / (w - z₀))) hab hcd fun s hs => hdiff_inv s (hbdy_ne s hs)
  calc rectBoundaryIntegral (fun s => Φ s / (s - z₀)) a b c d
      = rectBoundaryIntegral (fun s => dslope Φ z₀ s + Φ z₀ * (1 / (s - z₀))) a b c d := hcongr
    _ = rectBoundaryIntegral (dslope Φ z₀) a b c d +
          rectBoundaryIntegral (fun s => Φ z₀ * (1 / (s - z₀))) a b c d :=
        rectBoundaryIntegral_add hd1 hd2 hd3 hd4 hi1 hi2 hi3 hi4
    _ = 0 + Φ z₀ * rectBoundaryIntegral (fun s => 1 / (s - z₀)) a b c d := by
        rw [h0, rectBoundaryIntegral_const_mul (Φ z₀) (fun s => 1 / (s - z₀)) a b c d]
    _ = 2 * Real.pi * Complex.I * Φ z₀ := by
        rw [zero_add, hinv]; ring

/-! ### Part 3: Entire-Function Rectangular Argument Principle -/

private lemma analyticOrderAt_ne_top_of_entire {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {w : ℂ} (hw : g w ≠ 0) (z : ℂ) : analyticOrderAt g z ≠ ⊤ := by
  have hAn : AnalyticOnNhd ℂ g Set.univ :=
    (differentiableOn_univ.mpr hg).analyticOnNhd isOpen_univ
  have hw_ord : analyticOrderAt g w ≠ ⊤ := by
    rw [(hg.analyticAt w).analyticOrderAt_eq_zero.mpr hw]
    exact ENat.natCast_ne_top 0
  exact hAn.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ w) (Set.mem_univ z) hw_ord

private lemma exists_entire_factor_single :
    ∀ (n : ℕ) (g : ℂ → ℂ) (z₀ : ℂ),
      Differentiable ℂ g →
      analyticOrderAt g z₀ = (n : ℕ∞) →
      ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ h z₀ ≠ 0 ∧
        ∀ s : ℂ, g s = (s - z₀) ^ n * h s
  | 0, g, z₀, hg, hord => by
    have hne : g z₀ ≠ 0 := (hg.analyticAt z₀).analyticOrderAt_eq_zero.mp (by simpa using hord)
    exact ⟨g, hg, hne, fun s => by simp⟩
  | n + 1, g, z₀, hg, hord => by
    have hg0 : g z₀ = 0 := by
      by_contra hne
      have h0 := (hg.analyticAt z₀).analyticOrderAt_eq_zero.mpr hne
      rw [h0] at hord
      exact Nat.succ_ne_zero n (Nat.cast_eq_zero.mp hord.symm)
    let g₁ : ℂ → ℂ := dslope g z₀
    have hg₁ : Differentiable ℂ g₁ :=
      differentiableOn_univ.mp <|
        (Complex.differentiableOn_dslope Filter.univ_mem).mpr (differentiableOn_univ.mpr hg)
    have hfac : ∀ s : ℂ, g s = (s - z₀) * g₁ s := by
      intro s
      have h := sub_smul_dslope g z₀ s
      simpa [g₁, smul_eq_mul, hg0] using h.symm
    have hsub_an : AnalyticAt ℂ (fun s => s - z₀) z₀ := by fun_prop
    have hmul_ord : analyticOrderAt g z₀ = 1 + analyticOrderAt g₁ z₀ := by
      have heq : g = (fun s => s - z₀) * g₁ := by ext s; exact hfac s
      rw [heq, analyticOrderAt_mul hsub_an (hg₁.analyticAt z₀),
        analyticOrderAt_id_sub_const_self]
    have hg₁_ord : analyticOrderAt g₁ z₀ = (n : ℕ∞) := by
      rw [hord] at hmul_ord
      have hcast : ((n + 1 : ℕ) : ℕ∞) = 1 + (n : ℕ∞) := by
        push_cast; ring
      rw [hcast] at hmul_ord
      exact (WithTop.add_left_cancel (ENat.natCast_ne_top 1) hmul_ord).symm
    obtain ⟨h, hh, hh0, hhfac⟩ := exists_entire_factor_single n g₁ z₀ hg₁ hg₁_ord
    refine ⟨h, hh, hh0, fun s => ?_⟩
    rw [hfac s, hhfac s, pow_succ']
    ring

private lemma exists_entire_factor_finset (S : Finset ℂ) :
    ∀ (g : ℂ → ℂ), Differentiable ℂ g → (∃ w : ℂ, g w ≠ 0) →
      ∃ u : ℂ → ℂ, Differentiable ℂ u ∧
        (∀ z ∈ S, u z ≠ 0) ∧
        (∀ s : ℂ, g s = (∏ z ∈ S, (s - z) ^ analyticOrderNatAt g z) * u s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro g hg _
    exact ⟨g, hg, by simp, fun s => by simp⟩
  | @insert z₀ S' hz₀ ih =>
    intro g hg ⟨w, hw⟩
    have hne_top : analyticOrderAt g z₀ ≠ ⊤ := analyticOrderAt_ne_top_of_entire hg hw z₀
    have hord_eq : analyticOrderAt g z₀ = (analyticOrderNatAt g z₀ : ℕ∞) :=
      (ENat.natCast_toNat hne_top).symm
    obtain ⟨g₁, hg₁, hg₁_z₀, hg₁_fac⟩ := exists_entire_factor_single _ g z₀ hg hord_eq
    have hord_other : ∀ z ∈ S', analyticOrderNatAt g₁ z = analyticOrderNatAt g z := by
      intro z hz
      have hzne : z ≠ z₀ := fun h => hz₀ (h ▸ hz)
      have hpow_an : AnalyticAt ℂ (fun s => (s - z₀) ^ analyticOrderNatAt g z₀) z := by fun_prop
      have hpow_ne : (z - z₀) ^ analyticOrderNatAt g z₀ ≠ 0 :=
        pow_ne_zero _ (sub_ne_zero.mpr hzne)
      have hpow_ord : analyticOrderAt (fun s => (s - z₀) ^ analyticOrderNatAt g z₀) z = 0 :=
        hpow_an.analyticOrderAt_eq_zero.mpr hpow_ne
      have heq : g = (fun s => (s - z₀) ^ analyticOrderNatAt g z₀) * g₁ := by
        ext s; exact hg₁_fac s
      have hord : analyticOrderAt g z = analyticOrderAt g₁ z := by
        rw [heq, analyticOrderAt_mul hpow_an (hg₁.analyticAt z), hpow_ord, zero_add]
      simp only [analyticOrderNatAt, hord]
    obtain ⟨u, hu, hu_S', hu_fac⟩ := ih g₁ hg₁ ⟨z₀, hg₁_z₀⟩
    refine ⟨u, hu, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · intro hu0
        have := hu_fac z
        rw [hu0, mul_zero] at this
        exact hg₁_z₀ this
      · exact hu_S' z hz'
    · intro s
      rw [hg₁_fac s, hu_fac s, Finset.prod_insert hz₀]
      have hprod_eq : (∏ z ∈ S', (s - z) ^ analyticOrderNatAt g₁ z) =
          ∏ z ∈ S', (s - z) ^ analyticOrderNatAt g z :=
        Finset.prod_congr rfl fun z hz => by rw [hord_other z hz]
      rw [hprod_eq]
      ring

private lemma logDeriv_sub_pow (z : ℂ) :
    ∀ (n : ℕ) {s : ℂ}, s ≠ z → logDeriv (fun w : ℂ => (w - z) ^ n) s = (n : ℂ) / (s - z)
  | 0, s, _ => by
    simp [logDeriv_const]
  | n + 1, s, hs => by
    have hne : s - z ≠ 0 := sub_ne_zero.mpr hs
    have heq : (fun w : ℂ => (w - z) ^ (n + 1)) =
        (fun w : ℂ => (w - z) ^ n) * (fun w : ℂ => w - z) := by
      ext w; exact pow_succ (w - z) n
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (w - z) ^ n) s := by fun_prop
    have h2 : DifferentiableAt ℂ (fun w : ℂ => w - z) s := by fun_prop
    have hlog1 : logDeriv (fun w : ℂ => w - z) s = 1 / (s - z) := by
      simp [logDeriv_apply]
    have hmul := logDeriv_mul (f := fun w : ℂ => (w - z) ^ n) (g := fun w : ℂ => w - z)
      s (pow_ne_zero n hne) hne h1 h2
    rw [heq, hmul, logDeriv_sub_pow z n hs, hlog1]
    push_cast
    ring

theorem rectBoundaryIntegral_mul_logDeriv_entire {Φ g : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hg : Differentiable ℂ g)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hbdy : ∀ s : ℂ,
      ((s.re ∈ Set.Icc a b ∧ (s.im = c ∨ s.im = d)) ∨
       (s.im ∈ Set.Icc c d ∧ (s.re = a ∨ s.re = b))) → g s ≠ 0)
    (S : Finset ℂ)
    (hS : ∀ z : ℂ, z ∈ S ↔ a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d ∧ g z = 0) :
    rectBoundaryIntegral (fun s => Φ s * logDeriv g s) a b c d =
      2 * Real.pi * Complex.I * ∑ z ∈ S, (analyticOrderNatAt g z : ℂ) * Φ z := by
  have hg_ne_zero : ∃ w : ℂ, g w ≠ 0 := by
    refine ⟨(a : ℂ) + (c : ℂ) * Complex.I, hbdy _ (Or.inl ⟨?_, Or.inl (by simp)⟩)⟩
    simp [hab.le]
  obtain ⟨u, hu, hu_S, hu_fac⟩ := exists_entire_factor_finset S g hg hg_ne_zero
  have hu_rect : ∀ s ∈ Set.uIcc a b ×ℂ Set.uIcc c d, u s ≠ 0 := by
    intro s hs
    rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hcd.le] at hs
    rcases hs with ⟨hsre, hsim⟩
    by_cases hsS : s ∈ S
    · exact hu_S s hsS
    · have hgs : g s ≠ 0 := by
        by_cases hre_bdy : s.re = a ∨ s.re = b
        · exact hbdy s (Or.inr ⟨hsim, hre_bdy⟩)
        · by_cases him_bdy : s.im = c ∨ s.im = d
          · exact hbdy s (Or.inl ⟨hsre, him_bdy⟩)
          · push Not at hre_bdy him_bdy
            have h1 : a < s.re := lt_of_le_of_ne hsre.1 (Ne.symm hre_bdy.1)
            have h2 : s.re < b := lt_of_le_of_ne hsre.2 hre_bdy.2
            have h3 : c < s.im := lt_of_le_of_ne hsim.1 (Ne.symm him_bdy.1)
            have h4 : s.im < d := lt_of_le_of_ne hsim.2 him_bdy.2
            intro hg0
            exact hsS ((hS s).mpr ⟨h1, h2, h3, h4, hg0⟩)
      intro hu0
      apply hgs
      rw [hu_fac s, hu0, mul_zero]
  have hdu : Differentiable ℂ (deriv u) :=
    fun z => ((hu.analyticAt z).deriv).differentiableAt
  have hu_logDeriv_diff : DifferentiableOn ℂ (fun s => Φ s * logDeriv u s)
      (Set.uIcc a b ×ℂ Set.uIcc c d) := by
    intro s hs
    have hlog : DifferentiableAt ℂ (logDeriv u) s := by
      change DifferentiableAt ℂ (fun z => deriv u z / u z) s
      exact (hdu s).div (hu s) (hu_rect s hs)
    exact ((hΦ s).mul hlog).differentiableWithinAt
  have hu_int_zero : rectBoundaryIntegral (fun s => Φ s * logDeriv u s) a b c d = 0 :=
    rectBoundaryIntegral_eq_zero_of_differentiableOn hu_logDeriv_diff
  have hbdy_in_rect : ∀ s : ℂ,
      ((s.re ∈ Set.Icc a b ∧ (s.im = c ∨ s.im = d)) ∨
       (s.im ∈ Set.Icc c d ∧ (s.re = a ∨ s.re = b))) →
      s ∈ Set.uIcc a b ×ℂ Set.uIcc c d := by
    intro s hs
    rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hcd.le]
    rcases hs with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · exact ⟨h1, Set.mem_preimage.mpr (by rw [h2]; exact Set.left_mem_Icc.mpr hcd.le)⟩
    · exact ⟨h1, Set.mem_preimage.mpr (by rw [h2]; exact Set.right_mem_Icc.mpr hcd.le)⟩
    · exact ⟨Set.mem_preimage.mpr (by rw [h2]; exact Set.left_mem_Icc.mpr hab.le), h1⟩
    · exact ⟨Set.mem_preimage.mpr (by rw [h2]; exact Set.right_mem_Icc.mpr hab.le), h1⟩
  have hbdy_ne_S : ∀ s : ℂ,
      ((s.re ∈ Set.Icc a b ∧ (s.im = c ∨ s.im = d)) ∨
       (s.im ∈ Set.Icc c d ∧ (s.re = a ∨ s.re = b))) →
      ∀ z ∈ S, s ≠ z := by
    intro s hs z hz hsz
    subst hsz
    obtain ⟨h1, h2, h3, h4, _⟩ := (hS s).mp hz
    rcases hs with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> linarith
  have hbdy_eq : ∀ s : ℂ,
      ((s.re ∈ Set.Icc a b ∧ (s.im = c ∨ s.im = d)) ∨
       (s.im ∈ Set.Icc c d ∧ (s.re = a ∨ s.re = b))) →
      Φ s * logDeriv g s =
        (∑ z ∈ S, (analyticOrderNatAt g z : ℂ) * (Φ s / (s - z))) + Φ s * logDeriv u s := by
    intro s hs
    have hus : u s ≠ 0 := hu_rect s (hbdy_in_rect s hs)
    have hprod_ne : (∏ z ∈ S, (s - z) ^ analyticOrderNatAt g z) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun z hz => pow_ne_zero _ (sub_ne_zero.mpr (hbdy_ne_S s hs z hz))
    have hprod_diff : DifferentiableAt ℂ (fun w => ∏ z ∈ S, (w - z) ^ analyticOrderNatAt g z) s := by
      fun_prop
    have hg_eq : g = (fun w => ∏ z ∈ S, (w - z) ^ analyticOrderNatAt g z) * u := by
      ext w; exact hu_fac w
    have hlog_g : logDeriv g s =
        (∑ z ∈ S, (analyticOrderNatAt g z : ℂ) / (s - z)) + logDeriv u s := by
      conv_lhs => rw [hg_eq]
      rw [logDeriv_mul s hprod_ne hus hprod_diff (hu s)]
      congr 1
      have hlp : logDeriv (∏ z ∈ S, fun w : ℂ => (w - z) ^ analyticOrderNatAt g z) s =
          ∑ z ∈ S, logDeriv (fun w : ℂ => (w - z) ^ analyticOrderNatAt g z) s :=
        logDeriv_prod
          (fun z hz => pow_ne_zero _ (sub_ne_zero.mpr (hbdy_ne_S s hs z hz)))
          (fun z _ => (differentiableAt_id.sub (differentiableAt_const z)).pow _)
      have hpeq : (fun w => ∏ z ∈ S, (w - z) ^ analyticOrderNatAt g z) =
          ∏ z ∈ S, fun w : ℂ => (w - z) ^ analyticOrderNatAt g z := by
        ext w; simp [Finset.prod_apply]
      rw [hpeq, hlp]
      refine Finset.sum_congr rfl fun z hz => ?_
      exact logDeriv_sub_pow z (analyticOrderNatAt g z) (hbdy_ne_S s hs z hz)
    rw [hlog_g, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  have hdiff_term : ∀ (z : ℂ) (s : ℂ), s ≠ z →
      DifferentiableAt ℂ (fun w => (analyticOrderNatAt g z : ℂ) * (Φ w / (w - z))) s :=
    fun z s hne => (differentiableAt_const _).mul
      ((hΦ s).div (differentiableAt_id.sub (differentiableAt_const z)) (sub_ne_zero.mpr hne))
  have hdiff_u : ∀ s : ℂ, u s ≠ 0 →
      DifferentiableAt ℂ (fun w => Φ w * logDeriv u w) s := fun s hus =>
    (hΦ s).mul ((hdu s).div (hu s) hus)
  have hterm_edges : ∀ z ∈ S,
      IntervalIntegrable (fun x : ℝ => (analyticOrderNatAt g z : ℂ) *
        (Φ ((x : ℂ) + (c : ℂ) * Complex.I) / (((x : ℂ) + (c : ℂ) * Complex.I) - z))) volume a b ∧
      IntervalIntegrable (fun x : ℝ => (analyticOrderNatAt g z : ℂ) *
        (Φ ((x : ℂ) + (d : ℂ) * Complex.I) / (((x : ℂ) + (d : ℂ) * Complex.I) - z))) volume a b ∧
      IntervalIntegrable (fun y : ℝ => (analyticOrderNatAt g z : ℂ) *
        (Φ ((b : ℂ) + (y : ℂ) * Complex.I) / (((b : ℂ) + (y : ℂ) * Complex.I) - z))) volume c d ∧
      IntervalIntegrable (fun y : ℝ => (analyticOrderNatAt g z : ℂ) *
        (Φ ((a : ℂ) + (y : ℂ) * Complex.I) / (((a : ℂ) + (y : ℂ) * Complex.I) - z))) volume c d :=
    fun z hz => rect_edges_integrable_of_differentiableAt
      (fun w => (analyticOrderNatAt g z : ℂ) * (Φ w / (w - z))) hab.le hcd.le
      fun s hs => hdiff_term z s (hbdy_ne_S s hs z hz)
  obtain ⟨hu1, hu2, hu3, hu4⟩ := rect_edges_integrable_of_differentiableAt
    (fun w => Φ w * logDeriv u w) hab.le hcd.le
    fun s hs => hdiff_u s (hu_rect s (hbdy_in_rect s hs))
  have hstep1 := rectBoundaryIntegral_congr_bdy hab.le hcd.le hbdy_eq
  have hstep2 := rectBoundaryIntegral_add
    (F := fun s => ∑ z ∈ S, (analyticOrderNatAt g z : ℂ) * (Φ s / (s - z)))
    (G := fun s => Φ s * logDeriv u s)
    (intervalIntegrable_finset_sum_fun S _ fun z hz => (hterm_edges z hz).1)
    (intervalIntegrable_finset_sum_fun S _ fun z hz => (hterm_edges z hz).2.1)
    (intervalIntegrable_finset_sum_fun S _ fun z hz => (hterm_edges z hz).2.2.1)
    (intervalIntegrable_finset_sum_fun S _ fun z hz => (hterm_edges z hz).2.2.2)
    hu1 hu2 hu3 hu4
  have hstep3 := rectBoundaryIntegral_finset_sum S
    (fun z s => (analyticOrderNatAt g z : ℂ) * (Φ s / (s - z)))
    (fun z hz => (hterm_edges z hz).1)
    (fun z hz => (hterm_edges z hz).2.1)
    (fun z hz => (hterm_edges z hz).2.2.1)
    (fun z hz => (hterm_edges z hz).2.2.2)
  calc rectBoundaryIntegral (fun s => Φ s * logDeriv g s) a b c d
      = rectBoundaryIntegral
          (fun s => (∑ z ∈ S, (analyticOrderNatAt g z : ℂ) * (Φ s / (s - z))) +
            Φ s * logDeriv u s) a b c d := hstep1
    _ = rectBoundaryIntegral
          (fun s => ∑ z ∈ S, (analyticOrderNatAt g z : ℂ) * (Φ s / (s - z))) a b c d +
        rectBoundaryIntegral (fun s => Φ s * logDeriv u s) a b c d := hstep2
    _ = (∑ z ∈ S, rectBoundaryIntegral
          (fun s => (analyticOrderNatAt g z : ℂ) * (Φ s / (s - z))) a b c d) + 0 :=
        congrArg₂ (· + ·) hstep3 hu_int_zero
    _ = ∑ z ∈ S, rectBoundaryIntegral
          (fun s => (analyticOrderNatAt g z : ℂ) * (Φ s / (s - z))) a b c d := add_zero _
    _ = ∑ z ∈ S, 2 * Real.pi * Complex.I * ((analyticOrderNatAt g z : ℂ) * Φ z) := by
        refine Finset.sum_congr rfl fun z hz => ?_
        obtain ⟨h1, h2, h3, h4, _⟩ := (hS z).mp hz
        calc rectBoundaryIntegral (fun s => (analyticOrderNatAt g z : ℂ) * (Φ s / (s - z))) a b c d
            = (analyticOrderNatAt g z : ℂ) * rectBoundaryIntegral (fun s => Φ s / (s - z)) a b c d :=
              rectBoundaryIntegral_const_mul _ _ a b c d
          _ = (analyticOrderNatAt g z : ℂ) * (2 * Real.pi * Complex.I * Φ z) :=
              congrArg ((analyticOrderNatAt g z : ℂ) * ·) (rectBoundaryIntegral_div_sub hΦ h1 h2 h3 h4)
          _ = 2 * Real.pi * Complex.I * ((analyticOrderNatAt g z : ℂ) * Φ z) := by ring
    _ = 2 * Real.pi * Complex.I * ∑ z ∈ S, (analyticOrderNatAt g z : ℂ) * Φ z := by
        rw [Finset.mul_sum]

/-! ### Part 4: Exact Rectangular Residue Theorem for `completedRiemannZeta` -/

theorem rectBoundaryIntegral_completedRiemannZeta
    {Φ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ) {T : ℝ} (hT : 0 < T)
    (hnozero : ∀ ρ : ℂ, IsNontrivialZero ρ → |ρ.im| ≠ T)
    (S : Finset ℂ)
    (hS : ∀ ρ : ℂ, ρ ∈ S ↔ IsNontrivialZero ρ ∧ |ρ.im| < T) :
    rectBoundaryIntegral (fun s => Φ s * logDeriv completedRiemannZeta s) (-1) 2 (-T) T =
      2 * Real.pi * Complex.I *
        ((∑ ρ ∈ S, (zeroOrder ρ : ℂ) * Φ ρ) - Φ 0 - Φ 1) := by
  have hbdy_ne0 : ∀ s : ℂ,
      ((s.re ∈ Set.Icc (-1 : ℝ) 2 ∧ (s.im = -T ∨ s.im = T)) ∨
       (s.im ∈ Set.Icc (-T) T ∧ (s.re = -1 ∨ s.re = 2))) → s ≠ 0 := by
    intro s hs h0
    subst h0
    rcases hs with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> simp at h <;> linarith
  have hbdy_ne1 : ∀ s : ℂ,
      ((s.re ∈ Set.Icc (-1 : ℝ) 2 ∧ (s.im = -T ∨ s.im = T)) ∨
       (s.im ∈ Set.Icc (-T) T ∧ (s.re = -1 ∨ s.re = 2))) → s ≠ 1 := by
    intro s hs h1
    subst h1
    rcases hs with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> simp at h <;> linarith
  have hbdy_ξ : ∀ s : ℂ,
      ((s.re ∈ Set.Icc (-1 : ℝ) 2 ∧ (s.im = -T ∨ s.im = T)) ∨
       (s.im ∈ Set.Icc (-T) T ∧ (s.re = -1 ∨ s.re = 2))) → xiEntire s ≠ 0 := by
    intro s hs hξ
    have hnt : IsNontrivialZero s := xiEntire_eq_zero_iff.mp hξ
    rcases hs with ⟨_, h | h⟩ | ⟨_, h | h⟩
    · exact hnozero s hnt (by rw [h, abs_neg, abs_of_pos hT])
    · exact hnozero s hnt (by rw [h, abs_of_pos hT])
    · linarith [hnt.2.1]
    · linarith [hnt.2.2]
  have hS_ξ : ∀ z : ℂ,
      z ∈ S ↔ -1 < z.re ∧ z.re < 2 ∧ -T < z.im ∧ z.im < T ∧ xiEntire z = 0 := by
    intro z
    rw [hS z, xiEntire_eq_zero_iff, abs_lt]
    constructor
    · rintro ⟨hnt, hlo, hhi⟩
      exact ⟨by linarith [hnt.2.1], by linarith [hnt.2.2], hlo, hhi, hnt⟩
    · rintro ⟨_, _, hlo, hhi, hnt⟩
      exact ⟨hnt, hlo, hhi⟩
  have hcongr : rectBoundaryIntegral (fun s => Φ s * logDeriv completedRiemannZeta s) (-1) 2 (-T) T =
      rectBoundaryIntegral
        (fun s => (Φ s * logDeriv xiEntire s - Φ s / (s - 0)) - Φ s / (s - 1)) (-1) 2 (-T) T := by
    refine rectBoundaryIntegral_congr_bdy (by norm_num) (by linarith) fun s hs => ?_
    rw [logDeriv_completedRiemannZeta_eq_xiEntire (hbdy_ne0 s hs) (hbdy_ne1 s hs) (hbdy_ξ s hs)]
    ring
  have hdξ : Differentiable ℂ (deriv xiEntire) :=
    fun z => ((differentiable_xiEntire.analyticAt z).deriv).differentiableAt
  have hdiff_ξ : ∀ s : ℂ, xiEntire s ≠ 0 →
      DifferentiableAt ℂ (fun w => Φ w * logDeriv xiEntire w) s := fun s hξ =>
    (hΦ s).mul ((hdξ s).div (differentiable_xiEntire s) hξ)
  have hdiff_pole : ∀ (z₀ s : ℂ), s ≠ z₀ →
      DifferentiableAt ℂ (fun w => Φ w / (w - z₀)) s := fun z₀ s hne =>
    (hΦ s).div (differentiableAt_id.sub (differentiableAt_const z₀)) (sub_ne_zero.mpr hne)
  obtain ⟨hξ1, hξ2, hξ3, hξ4⟩ := rect_edges_integrable_of_differentiableAt
    (fun w => Φ w * logDeriv xiEntire w) (by norm_num) (by linarith)
    fun s hs => hdiff_ξ s (hbdy_ξ s hs)
  obtain ⟨hp01, hp02, hp03, hp04⟩ := rect_edges_integrable_of_differentiableAt
    (fun w => Φ w / (w - 0)) (by norm_num) (by linarith)
    fun s hs => hdiff_pole 0 s (hbdy_ne0 s hs)
  obtain ⟨hp11, hp12, hp13, hp14⟩ := rect_edges_integrable_of_differentiableAt
    (fun w => Φ w / (w - 1)) (by norm_num) (by linarith)
    fun s hs => hdiff_pole 1 s (hbdy_ne1 s hs)
  have hsub1 := rectBoundaryIntegral_sub
    (F := fun s => Φ s * logDeriv xiEntire s - Φ s / (s - 0))
    (G := fun s => Φ s / (s - 1))
    (hξ1.sub hp01) (hξ2.sub hp02) (hξ3.sub hp03) (hξ4.sub hp04)
    hp11 hp12 hp13 hp14
  have hsub2 := rectBoundaryIntegral_sub
    (F := fun s => Φ s * logDeriv xiEntire s)
    (G := fun s => Φ s / (s - 0))
    hξ1 hξ2 hξ3 hξ4 hp01 hp02 hp03 hp04
  have hξ_int := rectBoundaryIntegral_mul_logDeriv_entire hΦ differentiable_xiEntire
    (by norm_num) (by linarith) hbdy_ξ S hS_ξ
  have hp0_int := rectBoundaryIntegral_div_sub hΦ (a := -1) (b := 2) (c := -T) (d := T) (z₀ := 0)
    (by simp) (by simp) (by simpa) (by simpa)
  have hp1_int := rectBoundaryIntegral_div_sub hΦ (a := -1) (b := 2) (c := -T) (d := T) (z₀ := 1)
    (by simp) (by simp) (by simpa) (by simpa)
  have hsum_ord : (∑ ρ ∈ S, (analyticOrderNatAt xiEntire ρ : ℂ) * Φ ρ) =
      ∑ ρ ∈ S, (zeroOrder ρ : ℂ) * Φ ρ :=
    Finset.sum_congr rfl fun ρ hρ => by
      rw [analyticOrderNatAt_xiEntire_eq_zeroOrder ((hS ρ).mp hρ).1]
  calc rectBoundaryIntegral (fun s => Φ s * logDeriv completedRiemannZeta s) (-1) 2 (-T) T
      = rectBoundaryIntegral
          (fun s => (Φ s * logDeriv xiEntire s - Φ s / (s - 0)) - Φ s / (s - 1)) (-1) 2 (-T) T :=
        hcongr
    _ = rectBoundaryIntegral (fun s => Φ s * logDeriv xiEntire s - Φ s / (s - 0)) (-1) 2 (-T) T -
          rectBoundaryIntegral (fun s => Φ s / (s - 1)) (-1) 2 (-T) T := hsub1
    _ = (rectBoundaryIntegral (fun s => Φ s * logDeriv xiEntire s) (-1) 2 (-T) T -
          rectBoundaryIntegral (fun s => Φ s / (s - 0)) (-1) 2 (-T) T) -
          rectBoundaryIntegral (fun s => Φ s / (s - 1)) (-1) 2 (-T) T :=
        congrArg (· - _) hsub2
    _ = (2 * Real.pi * Complex.I * (∑ ρ ∈ S, (analyticOrderNatAt xiEntire ρ : ℂ) * Φ ρ) -
          2 * Real.pi * Complex.I * Φ 0) -
          2 * Real.pi * Complex.I * Φ 1 :=
        congrArg₂ (· - ·) (congrArg₂ (· - ·) hξ_int hp0_int) hp1_int
    _ = 2 * Real.pi * Complex.I * ((∑ ρ ∈ S, (zeroOrder ρ : ℂ) * Φ ρ) - Φ 0 - Φ 1) := by
        rw [hsum_ord]; ring

theorem weil_rect_identity {Φ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ) {T : ℝ} (hT : 0 < T)
    (hnozero : ∀ ρ : ℂ, IsNontrivialZero ρ → |ρ.im| ≠ T)
    (S : Finset ℂ)
    (hS : ∀ ρ : ℂ, ρ ∈ S ↔ IsNontrivialZero ρ ∧ |ρ.im| < T) :
    (∑ ρ ∈ S, (zeroOrder ρ : ℂ) * Φ ρ) - Φ 0 - Φ 1 =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ t in (-T)..T,
          (Φ (2 + (t : ℂ) * Complex.I) + Φ (-1 - (t : ℂ) * Complex.I)) *
            logDeriv completedRiemannZeta (2 + (t : ℂ) * Complex.I)) +
      (1 / (2 * Real.pi * Complex.I)) *
        ((∫ x in (-1 : ℝ)..2, Φ ((x : ℂ) - (T : ℂ) * Complex.I) *
           logDeriv completedRiemannZeta ((x : ℂ) - (T : ℂ) * Complex.I)) -
         (∫ x in (-1 : ℝ)..2, Φ ((x : ℂ) + (T : ℂ) * Complex.I) *
           logDeriv completedRiemannZeta ((x : ℂ) + (T : ℂ) * Complex.I))) := by
  have hrect := rectBoundaryIntegral_completedRiemannZeta hΦ hT hnozero S hS
  unfold rectBoundaryIntegral at hrect
  have hbot_eq :
      (∫ x in (-1 : ℝ)..2,
        Φ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) *
          logDeriv completedRiemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) =
      ∫ x in (-1 : ℝ)..2,
        Φ ((x : ℂ) - (T : ℂ) * Complex.I) *
          logDeriv completedRiemannZeta ((x : ℂ) - (T : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hz : (x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I = (x : ℂ) - (T : ℂ) * Complex.I := by
      push_cast; ring
    rw [hz]
  have hright_ne0 : ∀ t : ℝ, (2 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro t h; have := congrArg Complex.re h; norm_num at this
  have hright_ne1 : ∀ t : ℝ, (2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
    intro t h; have := congrArg Complex.re h; norm_num at this
  have hright_ξ : ∀ t : ℝ, xiEntire ((2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t hξ
    have hnt := xiEntire_eq_zero_iff.mp hξ
    have : ((2 : ℂ) + (t : ℂ) * Complex.I).re = 2 := by simp
    linarith [hnt.2.2]
  have hleft_eq :
      -Complex.I * (∫ t in (-T)..T,
        Φ (((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          logDeriv completedRiemannZeta (((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      Complex.I * (∫ t in (-T)..T,
        Φ (-1 - (t : ℂ) * Complex.I) *
          logDeriv completedRiemannZeta (2 + (t : ℂ) * Complex.I)) := by
    have hsub :
        (∫ t in (-T)..T,
          Φ (((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            logDeriv completedRiemannZeta (((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
        ∫ t in (-T)..T,
          Φ (((-1 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) *
            logDeriv completedRiemannZeta (((-1 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) := by
      have h := intervalIntegral.integral_comp_neg
        (fun t : ℝ => Φ (((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          logDeriv completedRiemannZeta (((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        (a := -T) (b := T)
      simpa using h.symm
    rw [hsub]
    have hneg_integrand :
        (∫ t in (-T)..T,
          Φ (((-1 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) *
            logDeriv completedRiemannZeta (((-1 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) =
        -(∫ t in (-T)..T,
          Φ (-1 - (t : ℂ) * Complex.I) *
            logDeriv completedRiemannZeta (2 + (t : ℂ) * Complex.I)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hw' : ((-1 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I =
          -1 - (t : ℂ) * Complex.I := by push_cast; ring
      have hw : (-1 : ℂ) - (t : ℂ) * Complex.I =
          1 - (2 + (t : ℂ) * Complex.I) := by ring
      rw [hw']
      conv_lhs => arg 2; rw [hw]
      rw [logDeriv_completedRiemannZeta_one_sub (hright_ne0 t) (hright_ne1 t)]
      ring
    rw [hneg_integrand]
    ring
  have hdξ : Differentiable ℂ (deriv xiEntire) :=
    fun z => ((differentiable_xiEntire.analyticAt z).deriv).differentiableAt
  have hdiff_Λ_right : ∀ t : ℝ,
      DifferentiableAt ℂ (fun w => logDeriv xiEntire w - 1 / w - 1 / (w - 1))
        ((2 : ℂ) + (t : ℂ) * Complex.I) := fun t =>
    (((hdξ _).div (differentiable_xiEntire _) (hright_ξ t)).sub
      ((differentiableAt_const (1 : ℂ)).div differentiableAt_id (hright_ne0 t))).sub
      ((differentiableAt_const (1 : ℂ)).div
        (differentiableAt_id.sub (differentiableAt_const 1)) (sub_ne_zero.mpr (hright_ne1 t)))
  have hlin_right : Continuous (fun t : ℝ => (2 : ℂ) + (t : ℂ) * Complex.I) :=
    Continuous.add continuous_const (Continuous.mul Complex.continuous_ofReal continuous_const)
  have hcont_Λ_right : Continuous (fun t : ℝ => logDeriv completedRiemannZeta (2 + (t : ℂ) * Complex.I)) := by
    have heq : (fun t : ℝ => logDeriv completedRiemannZeta (2 + (t : ℂ) * Complex.I)) =
        fun t : ℝ =>
          (fun w => logDeriv xiEntire w - 1 / w - 1 / (w - 1)) ((2 : ℂ) + (t : ℂ) * Complex.I) := by
      ext t
      exact logDeriv_completedRiemannZeta_eq_xiEntire (hright_ne0 t) (hright_ne1 t) (hright_ξ t)
    rw [heq]
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact ContinuousAt.comp
      (g := fun w : ℂ => logDeriv xiEntire w - 1 / w - 1 / (w - 1))
      (f := fun t : ℝ => (2 : ℂ) + (t : ℂ) * Complex.I)
      (hdiff_Λ_right t).continuousAt hlin_right.continuousAt
  have hint_right : IntervalIntegrable
      (fun t : ℝ => Φ (2 + (t : ℂ) * Complex.I) *
        logDeriv completedRiemannZeta (2 + (t : ℂ) * Complex.I)) volume (-T) T :=
    (Continuous.mul (hΦ.continuous.comp hlin_right) hcont_Λ_right).intervalIntegrable (-T) T
  have hint_left : IntervalIntegrable
      (fun t : ℝ => Φ (-1 - (t : ℂ) * Complex.I) *
        logDeriv completedRiemannZeta (2 + (t : ℂ) * Complex.I)) volume (-T) T :=
    (Continuous.mul (hΦ.continuous.comp
      (Continuous.sub continuous_const (Continuous.mul Complex.continuous_ofReal continuous_const)))
      hcont_Λ_right).intervalIntegrable (-T) T
  have hverts :
      Complex.I * (∫ t in (-T)..T,
        Φ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          logDeriv completedRiemannZeta (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
      Complex.I * (∫ t in (-T)..T,
        Φ (((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          logDeriv completedRiemannZeta (((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      Complex.I * (∫ t in (-T)..T,
        (Φ (2 + (t : ℂ) * Complex.I) + Φ (-1 - (t : ℂ) * Complex.I)) *
          logDeriv completedRiemannZeta (2 + (t : ℂ) * Complex.I)) := by
    have h2cast : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
    have hsum_int :
        (∫ t in (-T)..T,
          Φ (2 + (t : ℂ) * Complex.I) * logDeriv completedRiemannZeta (2 + (t : ℂ) * Complex.I)) +
        (∫ t in (-T)..T,
          Φ (-1 - (t : ℂ) * Complex.I) * logDeriv completedRiemannZeta (2 + (t : ℂ) * Complex.I)) =
        ∫ t in (-T)..T,
          (Φ (2 + (t : ℂ) * Complex.I) + Φ (-1 - (t : ℂ) * Complex.I)) *
            logDeriv completedRiemannZeta (2 + (t : ℂ) * Complex.I) := by
      rw [← intervalIntegral.integral_add hint_right hint_left]
      exact intervalIntegral.integral_congr fun t _ => by ring
    calc Complex.I * (∫ t in (-T)..T,
            Φ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              logDeriv completedRiemannZeta (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
          Complex.I * (∫ t in (-T)..T,
            Φ (((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              logDeriv completedRiemannZeta (((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        = Complex.I * (∫ t in (-T)..T,
            Φ (2 + (t : ℂ) * Complex.I) *
              logDeriv completedRiemannZeta (2 + (t : ℂ) * Complex.I)) +
          (-Complex.I * (∫ t in (-T)..T,
            Φ (((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              logDeriv completedRiemannZeta (((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
          rw [h2cast]; ring
      _ = Complex.I * ((∫ t in (-T)..T,
            Φ (2 + (t : ℂ) * Complex.I) *
              logDeriv completedRiemannZeta (2 + (t : ℂ) * Complex.I)) +
            (∫ t in (-T)..T,
              Φ (-1 - (t : ℂ) * Complex.I) *
                logDeriv completedRiemannZeta (2 + (t : ℂ) * Complex.I))) := by
          rw [hleft_eq, ← mul_add]
      _ = Complex.I * (∫ t in (-T)..T,
            (Φ (2 + (t : ℂ) * Complex.I) + Φ (-1 - (t : ℂ) * Complex.I)) *
              logDeriv completedRiemannZeta (2 + (t : ℂ) * Complex.I)) := by
          rw [hsum_int]
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hrect' :
      ((∫ x in (-1 : ℝ)..2, Φ ((x : ℂ) - (T : ℂ) * Complex.I) *
          logDeriv completedRiemannZeta ((x : ℂ) - (T : ℂ) * Complex.I)) -
       (∫ x in (-1 : ℝ)..2, Φ ((x : ℂ) + (T : ℂ) * Complex.I) *
          logDeriv completedRiemannZeta ((x : ℂ) + (T : ℂ) * Complex.I))) +
      Complex.I * (∫ t in (-T)..T,
        (Φ (2 + (t : ℂ) * Complex.I) + Φ (-1 - (t : ℂ) * Complex.I)) *
          logDeriv completedRiemannZeta (2 + (t : ℂ) * Complex.I)) =
      2 * Real.pi * Complex.I * ((∑ ρ ∈ S, (zeroOrder ρ : ℂ) * Φ ρ) - Φ 0 - Φ 1) := by
    rw [← hverts, ← hbot_eq]
    linear_combination hrect
  apply mul_left_cancel₀ h2piI
  rw [← hrect']
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi, Complex.I_ne_zero]
  ring

end HilbertPolya
