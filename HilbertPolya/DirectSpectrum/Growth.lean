import HilbertPolya.DirectSpectrum.Contour
import HilbertPolya.PrimeEstimate.LaplaceIdentity
import HilbertPolya.Analytic.HorizontalBound
import HilbertPolya.Analytic.ArchKernZetaBounds

/-!
# `HilbertPolya.DirectSpectrum.Growth`

Growth estimates for the completed zeta logarithmic derivative on vertical contours.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex Filter
open scoped Topology ArithmeticFunction.vonMangoldt

namespace HilbertPolya.DirectSpectrum

noncomputable def primeBound : ℝ :=
  ∑' n : ℕ, ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) (2 : ℂ) n‖

lemma primeBound_nonneg : 0 ≤ primeBound := tsum_nonneg fun _ => norm_nonneg _

lemma prime_deriv_eq {s : ℂ} (hs : 1 < s.re) :
    deriv riemannZeta s / riemannZeta s =
      - ∑' n : ℕ, LSeries.term (fun k : ℕ => (Λ k : ℂ)) s n := by
  have he : LSeries (fun k : ℕ => (Λ k : ℂ)) s =
      -deriv riemannZeta s / riemannZeta s :=
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  rw [neg_div] at he
  exact (neg_eq_iff_eq_neg.mp he.symm)

lemma prime_deriv_norm_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖deriv riemannZeta s / riemannZeta s‖ ≤ primeBound := by
  have h₂ : LSeriesSummable (fun k : ℕ => (Λ k : ℂ)) (2 : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  have hsum : Summable (fun n : ℕ => ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) (2 : ℂ) n‖) :=
    summable_norm_iff.mpr h₂
  rw [prime_deriv_eq (by linarith : 1 < s.re), norm_neg]
  exact tsum_of_norm_bounded hsum.hasSum
    (LSeries.norm_term_le_of_re_le_re _ (by simpa using hs : (2 : ℂ).re ≤ s.re))

noncomputable def invSquare : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 1)^2

lemma invSquare_nonneg : 0 ≤ invSquare := tsum_nonneg fun _ => by positivity

lemma digamma_outer {z : ℂ} (hz : 1 ≤ z.re) :
    ‖Complex.digamma z‖ ≤ ‖Complex.digamma 1‖ + ‖z-1‖ * invSquare := by
  have he := digamma_sub_digamma_hasSum (s := z) (s₀ := (1 : ℂ))
    (by linarith) (by simp)
  have hb : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1)^2) invSquare := by
    have hs : Summable (fun k : ℕ => 1 / (k : ℝ)^2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have ht : Summable (fun k : ℕ => 1 / ((k : ℝ)+1)^2) := by
      simpa using (summable_nat_add_iff 1).mpr hs
    exact ht.hasSum
  have hterm : ∀ k : ℕ, ‖((1 : ℂ)+k)⁻¹ - (z+k)⁻¹‖ ≤
      ‖z-1‖ * (1 / ((k : ℝ)+1)^2) := by
    intro k
    have hp : 0 < (k : ℝ)+1 := by positivity
    have hu : (k : ℝ)+1 ≤ ‖(1 : ℂ)+k‖ :=
      calc
        _ = ((1 : ℂ)+k).re := by simp [add_comm]
        _ ≤ _ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have hv : (k : ℝ)+1 ≤ ‖z+k‖ :=
      calc
        _ ≤ (z+k).re := by rw [Complex.add_re, Complex.natCast_re]; linarith
        _ ≤ _ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have hu₀ := norm_pos_iff.mp (hp.trans_le hu)
    have hv₀ := norm_pos_iff.mp (hp.trans_le hv)
    have hid : ((1 : ℂ)+k)⁻¹ - (z+k)⁻¹ = (z-1) / ((1+k)*(z+k)) := by
      field_simp
      ring
    rw [hid, norm_div, norm_mul, ← div_eq_mul_one_div, sq]
    gcongr
  have h₁ := he.norm_le_of_bounded (hb.mul_left ‖z-1‖) hterm
  linarith [norm_sub_norm_le (Complex.digamma z) (Complex.digamma 1)]

noncomputable def outerBound : ℝ :=
  2 + ‖(1/2 : ℂ) * (Real.log Real.pi : ℂ)‖ +
    ‖Complex.digamma 1‖ + 3*invSquare + primeBound

lemma outerBound_nonneg : 0 ≤ outerBound := by
  have := invSquare_nonneg
  have hp := primeBound_nonneg
  unfold outerBound
  positivity

lemma right_edge {s : ℂ} {T : ℝ} (hs : 2 ≤ s.re) (hT : 2 ≤ T) (hz : ‖s‖ ≤ 4*T) :
    ‖logDeriv xiEntire s‖ ≤ outerBound * T^2 := by
  have ha : 1 ≤ ‖s‖ :=
    (by linarith : 1 ≤ s.re).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hb : 1 ≤ ‖s-1‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm (s-1)))
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have h₁ : ‖s⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ ha
  have h₂ : ‖(s-1)⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hb
  have h₃ : 1 ≤ (s/2).re := by
    rw [Complex.div_ofNat_re]
    linarith
  have hn : ‖s/2-1‖ ≤ 3*T := by
    have he := norm_sub_le (s/2) 1
    rw [norm_div, norm_one, Complex.norm_ofNat] at he
    linarith
  have hd : ‖(1/2 : ℂ) * Complex.digamma (s/2)‖ ≤
      ‖Complex.digamma 1‖ + 3*T*invSquare := by
    rw [norm_mul]
    have hh : ‖(1/2 : ℂ)‖ ≤ 1 := by norm_num
    exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans
      ((digamma_outer h₃).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hn invSquare_nonneg)))
  rw [logDeriv_apply, PrimeEstimateLaplace.deriv_xiEntire_div_xiEntire (by linarith : 1 < s.re)]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) (prime_deriv_norm_le hs)).trans ?_
  refine (add_le_add (add_le_add (norm_sub_le _ _) hd) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl).trans ?_
  have he : 1 ≤ T^2 := by nlinarith
  have ht : T ≤ T^2 := by nlinarith
  have hp := mul_le_mul_of_nonneg_right ht invSquare_nonneg
  have hk : 0 ≤ 2 + ‖(1/2 : ℂ) * (Real.log Real.pi : ℂ)‖ +
      ‖Complex.digamma 1‖ + primeBound := by
    have := primeBound_nonneg
    positivity
  have hm := mul_le_mul_of_nonneg_left he hk
  unfold outerBound
  linarith

lemma middle_bound {s : ℂ} {T C : ℝ} (hT : 2 ≤ T)
    (hs : |s.im| = T) (hnz : xiEntire s ≠ 0)
    (hw : ‖logDeriv completedRiemannZeta s‖ ≤ C*(2*T)^2) :
    ‖logDeriv xiEntire s‖ ≤ (4*C+2)*T^2 := by
  have h₁ : 1 ≤ ‖s‖ := by linarith [Complex.abs_im_le_norm s]
  have h₂ : 1 ≤ ‖s-1‖ := by
    have he := Complex.abs_im_le_norm (s-1)
    rw [show (s-1).im = s.im by simp] at he
    linarith
  have hs₀ : s ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le h₁)
  have hs₁ : s ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp (zero_lt_one.trans_le h₂))
  have hu : ‖1/s‖ ≤ 1 := by
    rw [one_div, norm_inv]
    exact inv_le_one_of_one_le₀ h₁
  have hv : ‖1/(s-1)‖ ≤ 1 := by
    rw [one_div, norm_inv]
    exact inv_le_one_of_one_le₀ h₂
  have heq : logDeriv xiEntire s =
      logDeriv completedRiemannZeta s + 1/s + 1/(s-1) := by
    rw [logDeriv_completedRiemannZeta_eq_xiEntire hs₀ hs₁ hnz]
    ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add hw hu)) hv).trans ?_
  nlinarith

lemma square_clear {T : ℝ} (hT : 2 ≤ T)
    (hno : ∀ z : ℂ, IsNontrivialZero z → |z.im| ≠ T) :
    ∀ s, Square T s → xiEntire s ≠ 0 := by
  intro s hs h
  have hz := xiEntire_eq_zero_iff.mp h
  have h₁ := hz.2.1
  have h₂ := hz.2.2
  apply hno s hz
  have ht : 0 ≤ T := by linarith
  rcases hs with ⟨_,h | h⟩ | ⟨_,h | h⟩
  · rw [h, abs_neg, abs_of_nonneg ht]
  · rw [h, abs_of_nonneg ht]
  · linarith
  · linarith

/-- A sequence of squares on which the full logarithmic derivative grows at most
quadratically, with no zero on the boundary. -/
theorem good_squares :
    ∃ (U : ℕ → ℝ) (B : ℝ), Tendsto U atTop atTop ∧ 0 ≤ B ∧
      (∀ n, 2 ≤ U n) ∧
      (∀ n s, Square (U n) s → xiEntire s ≠ 0) ∧
      (∀ n s, Square (U n) s → ‖logDeriv xiEntire s‖ ≤ B*(U n)^2) := by
  obtain ⟨U,C,hC,hU,hno,hmid⟩ := exists_good_heights_logDeriv_completedRiemannZeta_bound
  have hlo (n : ℕ) : 2 ≤ U n := by
    linarith [(hU n).1, Nat.cast_nonneg (α := ℝ) n]
  have hau : Tendsto U atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    linarith [(hU n).1]
  have hne (n : ℕ) := square_clear (hlo n) (hno n)
  let B := max outerBound (4*C+2)
  refine ⟨U,B,hau,outerBound_nonneg.trans (le_max_left _ _),hlo,hne,?_⟩
  intro n s hs
  have hz := square_upper hs
  have ht := hlo n
  have hlarge : outerBound*(U n)^2 ≤ B*(U n)^2 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  by_cases hright : 2 ≤ s.re
  · exact (right_edge hright ht (by linarith)).trans hlarge
  by_cases hleft : s.re ≤ -1
  · have hr : 2 ≤ (1-s).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have hw : ‖1-s‖ ≤ 4*U n := by
      have hp := norm_sub_le 1 s
      rw [norm_one] at hp
      linarith
    have hh := right_edge hr ht hw
    rw [logDeriv_xiEntire_one_sub, norm_neg] at hh
    exact hh.trans hlarge
  have hi : s.re ∈ Set.Icc (-1 : ℝ) 2 := ⟨by linarith,by linarith⟩
  have him : s.im = -(U n) ∨ s.im = U n := by
    rcases hs with ⟨_,he⟩ | ⟨_,he | he⟩
    · exact he
    · linarith
    · linarith
  have habs : |s.im| = U n := by
    rcases him with h | h
    · rw [h, abs_neg, abs_of_nonneg (by linarith : 0 ≤ U n)]
    · rw [h, abs_of_nonneg (by linarith : 0 ≤ U n)]
  have hc : ‖logDeriv completedRiemannZeta s‖ ≤ C*((n : ℝ)+4)^2 := by
    obtain ⟨hplus,hminus⟩ := hmid n s.re hi
    rcases him with h | h
    · have he : (s.re : ℂ) - (U n : ℂ)*I = s := by
        apply Complex.ext <;> simp [h]
      rwa [he] at hminus
    · have he : (s.re : ℂ) + (U n : ℂ)*I = s := by
        apply Complex.ext <;> simp [h]
      rwa [he] at hplus
  have hr : (n : ℝ)+4 ≤ 2*U n := by linarith [(hU n).1]
  have hd : ‖logDeriv completedRiemannZeta s‖ ≤ C*(2*U n)^2 :=
    hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2) hC.le)
  exact (middle_bound ht habs (hne n s hs) hd).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

#print axioms prime_deriv_norm_le
#print axioms digamma_outer
#print axioms good_squares

end HilbertPolya.DirectSpectrum
