import HilbertPolya.DirectSpectrum.Residue

/-!
# `HilbertPolya.DirectSpectrum.Contour`

Contour integration helpers for partial-fraction extraction of the completed zeta logarithmic derivative.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex MeasureTheory Filter
open scoped Topology

namespace HilbertPolya.DirectSpectrum

abbrev Square (T : ℝ) (s : ℂ) : Prop :=
  Edge (1/2 - T) (1/2 + T) (-T) T s

variable {T B : ℝ} {s r t : ℂ} {g : ℂ → ℂ}

lemma square_lower (h : Square T s) : T ≤ ‖s - 1/2‖ := by
  have hre := Complex.abs_re_le_norm (s - 1/2)
  have him := Complex.abs_im_le_norm (s - 1/2)
  rw [show (s - 1/2).re = s.re - 1/2 by simp] at hre
  rw [show (s - 1/2).im = s.im by simp] at him
  obtain ⟨h₁,h₂⟩ := abs_le.mp hre
  obtain ⟨h₃,h₄⟩ := abs_le.mp him
  rcases h with ⟨_,h | h⟩ | ⟨_,h | h⟩ <;> linarith

lemma square_bounds (h : Square T s) :
    1/2 - T ≤ s.re ∧ s.re ≤ 1/2 + T ∧ -T ≤ s.im ∧ s.im ≤ T := by
  rcases h with ⟨⟨h₁,h₂⟩,h | h⟩ | ⟨⟨h₁,h₂⟩,h | h⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma square_upper (h : Square T s) : ‖s‖ ≤ 2*T + 1/2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := square_bounds h
  have hx : |s.re| ≤ T + 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hy : |s.im| ≤ T := abs_le.mpr ⟨h₃,h₄⟩
  exact (Complex.norm_le_abs_re_add_abs_im s).trans (by linarith)

theorem norm_square_integral {F : ℂ → ℂ} (hT : 0 ≤ T)
    (hb : ∀ z, Square T z → ‖F z‖ ≤ B) :
    ‖rectBoundaryIntegral F (1/2-T) (1/2+T) (-T) T‖ ≤ 8 * T * B := by
  have hh : 1/2 - T ≤ 1/2 + T := by linarith
  have hv : -T ≤ T := by linarith
  have hor (u : ℝ) (hu : u = -T ∨ u = T) :
      ‖∫ x in (1/2-T)..(1/2+T), F ((x : ℂ) + (u : ℂ)*I)‖ ≤ 2*T*B := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_).trans ?_
    · intro x hx
      rw [Set.uIoc_of_le hh] at hx
      apply hb
      exact Or.inl ⟨by simpa using (show x ∈ Set.Icc (1/2-T) (1/2+T) from ⟨hx.1.le,hx.2⟩),
        by simpa using hu⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hh)]
      exact le_of_eq (by ring)
  have ver (u : ℝ) (hu : u = 1/2-T ∨ u = 1/2+T) :
      ‖∫ y in (-T)..T, F ((u : ℂ) + (y : ℂ)*I)‖ ≤ 2*T*B := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_).trans ?_
    · intro y hy
      rw [Set.uIoc_of_le hv] at hy
      apply hb
      exact Or.inr ⟨by simpa using (show y ∈ Set.Icc (-T) T from ⟨hy.1.le,hy.2⟩),
        by simpa using hu⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hv)]
      exact le_of_eq (by ring)
  unfold rectBoundaryIntegral
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl).trans ?_
  rw [norm_mul I, norm_mul I, Complex.norm_I, one_mul, one_mul]
  linarith [hor (-T) (Or.inl rfl), hor T (Or.inr rfl),
    ver (1/2 + T) (Or.inr rfl), ver (1/2 - T) (Or.inl rfl)]

lemma norm_quad_lower {z : ℂ} (hT : 0 < T) (hz : T ≤ ‖z‖) (hr : 2*‖r‖ ≤ T) :
    T^2 / 2 ≤ ‖z^2 - r^2‖ := by
  have h₁ := pow_le_pow_left₀ hT.le hz 2
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 2*‖r‖) hr 2
  have h₃ := norm_sub_norm_le (z^2) (r^2)
  rw [norm_pow, norm_pow] at h₃
  linarith [sq_nonneg T]

noncomputable def fourKernel (g : ℂ → ℂ) (r t s : ℂ) : ℂ :=
  logDeriv g s * ((r^2 - t^2) / (((s - 1/2)^2 - r^2) * ((s - 1/2)^2 - t^2)))

lemma norm_fourKernel (hT : 0 < T) (hr : 2*‖r‖ ≤ T) (ht : 2*‖t‖ ≤ T)
    (hB : 0 ≤ B) (hs : Square T s) (hl : ‖logDeriv g s‖ ≤ B*T^2) :
    ‖fourKernel g r t s‖ ≤ 4*B*‖r^2-t^2‖ / T^2 := by
  have hu := norm_quad_lower hT (square_lower hs) hr
  have hv := norm_quad_lower hT (square_lower hs) ht
  rw [fourKernel, norm_mul, norm_div, norm_mul]
  calc
    _ ≤ (B*T^2) * (‖r^2-t^2‖ / ((T^2/2) * (T^2/2))) := by gcongr
    _ = _ := by field_simp; ring

noncomputable def fourIntegral (g : ℂ → ℂ) (r t : ℂ) (T : ℝ) : ℂ :=
  rectBoundaryIntegral (fourKernel g r t) (1/2-T) (1/2+T) (-T) T

theorem norm_fourIntegral (hT : 0 < T) (hr : 2*‖r‖ ≤ T) (ht : 2*‖t‖ ≤ T)
    (hB : 0 ≤ B) (hl : ∀ z, Square T z → ‖logDeriv g z‖ ≤ B*T^2) :
    ‖fourIntegral g r t T‖ ≤ 32*B*‖r^2-t^2‖ / T := by
  refine (norm_square_integral (F := fourKernel g r t) hT.le
    (fun z hz => norm_fourKernel hT hr ht hB hz (hl z hz))).trans ?_
  exact le_of_eq (by field_simp; ring)

/-- A single quadratic upper bound on the four sides suffices. -/
theorem fourIntegral_tendsto_zero {U : ℕ → ℝ} (hu : Tendsto U atTop atTop)
    (hB : 0 ≤ B) (hl : ∀ᶠ n in atTop, ∀ z, Square (U n) z → ‖logDeriv g z‖ ≤ B*(U n)^2)
    (r t : ℂ) : Tendsto (fun n => fourIntegral g r t (U n)) atTop (𝓝 0) := by
  have he : Tendsto (fun n => 32*B*‖r^2-t^2‖ / U n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hu
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' _ _ he
  · exact Eventually.of_forall fun _ => norm_nonneg _
  · filter_upwards [hu.eventually (eventually_gt_atTop 0),
      hu.eventually (eventually_ge_atTop (2*‖r‖)),
      hu.eventually (eventually_ge_atTop (2*‖t‖)), hl] with n h₀ h₁ h₂ hn
    exact norm_fourIntegral h₀ h₁ h₂ hB hn

/-- Simultaneous hypotheses on the square at height T. -/
abbrev RootBox (g : ℂ → ℂ) (T : ℝ) (S : Finset ℂ) :=
  Box g (1/2-T) (1/2+T) (-T) T S

lemma eventual_marks {U : ℕ → ℝ} (hu : Tendsto U atTop atTop)
    (hr : r ≠ 0) (hp : g (1/2+r) ≠ 0) (hm : g (1/2-r) ≠ 0) :
    ∀ᶠ n in atTop, Pair g (1/2-U n) (1/2+U n) (-(U n)) (U n) (1/2) r := by
  filter_upwards [hu.eventually (eventually_gt_atTop ‖r‖)] with n hn
  have ⟨h₁,h₂⟩ := abs_lt.mp ((Complex.abs_re_le_norm r).trans_lt hn)
  have ⟨h₃,h₄⟩ := abs_lt.mp ((Complex.abs_im_le_norm r).trans_lt hn)
  refine ⟨hr, ⟨?_, hp⟩, ⟨?_, hm⟩⟩
  · unfold Inside
    simp only [Complex.add_re, Complex.add_im, show (1/2 : ℂ).re = 1/2 by simp,
      show (1/2 : ℂ).im = 0 by simp]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · unfold Inside
    simp only [Complex.sub_re, Complex.sub_im, show (1/2 : ℂ).re = 1/2 by simp,
      show (1/2 : ℂ).im = 0 by simp]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Two marked values differ by the negatives of the corresponding root sums.
No regularity or summability on an infinite divisor is presumed here. -/
theorem pair_plus_limit_eq {U : ℕ → ℝ} {S : ℕ → Finset ℂ} {p q : ℂ}
    (hu : Tendsto U atTop atTop) (hB : 0 ≤ B)
    (hl : ∀ᶠ n in atTop, ∀ z, Square (U n) z → ‖logDeriv g z‖ ≤ B*(U n)^2)
    (hbox : ∀ᶠ n in atTop, RootBox g (U n) (S n))
    (hr : r ≠ 0) (hrp : g (1/2+r) ≠ 0) (hrm : g (1/2-r) ≠ 0)
    (ht : t ≠ 0) (htp : g (1/2+t) ≠ 0) (htm : g (1/2-t) ≠ 0)
    (hp : Tendsto (fun n => pairSum g (1/2) r (S n)) atTop (𝓝 p))
    (hq : Tendsto (fun n => pairSum g (1/2) t (S n)) atTop (𝓝 q)) :
    pairValue g (1/2) r + p = pairValue g (1/2) t + q := by
  have he : Tendsto (fun n => fourIntegral g r t (U n)) atTop
      (𝓝 (2 * Real.pi * I * ((pairValue g (1/2) r + p) - (pairValue g (1/2) t + q)))) := by
    have h₁ := hp.const_add (pairValue g (1/2) r)
    have h₂ := hq.const_add (pairValue g (1/2) t)
    refine ((h₁.sub h₂).const_mul (2 * Real.pi * I)).congr' ?_
    filter_upwards [hbox, eventual_marks hu hr hrp hrm, eventual_marks hu ht htp htm]
      with n hn h₃ h₄
    exact (rect_four hn h₃ h₄).symm
  have hne : 2 * (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    (tendsto_nhds_unique he (fourIntegral_tendsto_zero hu hB hl r t))).resolve_left hne)

#print axioms norm_fourIntegral
#print axioms fourIntegral_tendsto_zero
#print axioms pair_plus_limit_eq

end HilbertPolya.DirectSpectrum
