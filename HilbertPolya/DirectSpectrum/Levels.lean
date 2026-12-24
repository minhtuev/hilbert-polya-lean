import HilbertPolya.DirectSpectrum.Growth
import HilbertPolya.PrimeEstimate.Assembly
import HilbertPolya.PrimeEstimate.ElemRect
import HilbertPolya.Analytic.ZeroSummability

/-!
# `HilbertPolya.DirectSpectrum.Levels`

Distinct positive nontrivial zeta-zero levels, multiplicities, and spectral nodes `x_t = (1 + t^2)^{-1}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex Filter
open scoped Topology Classical

namespace HilbertPolya.DirectSpectrum

theorem no_right (h : PrimeEstimate.PrimeSumEstimate) {s : ℂ} (hs : 1/2 < s.re) :
    xiEntire s ≠ 0 := by
  obtain ⟨u, _, hu⟩ := PrimeEstimate.approximation_of_window (PrimeEstimate.window_of_estimate h)
  have hopen : IsOpen {s : ℂ | (1/2 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  exact xiEntire_ne_zero_of_locallyUniform_approx hopen
    (P := fun n => PrimeEstimateTransform.approxP (u n))
    (fun n => PrimeEstimateTransform.differentiableOn_approxP (u n)) hu hs

theorem on_line (h : PrimeEstimate.PrimeSumEstimate) {s : ℂ} (hs : xiEntire s = 0) :
    s.re = 1/2 := by
  apply le_antisymm
  · exact le_of_not_gt (fun hgt => no_right h hgt hs)
  · by_contra! he
    have ht : 1/2 < (1-s).re := by rw [sub_re, one_re]; linarith
    exact no_right h ht ((xiEntire_one_sub s).trans hs)

theorem rh_of_estimate (h : PrimeEstimate.PrimeSumEstimate) : RiemannHypothesis :=
  riemannHypothesis_of_xiEntire_ne_zero_right fun _ hs => no_right h hs

noncomputable def site (y : ℝ) : ℂ := 1/2 + (y : ℂ)*I

@[simp] lemma site_re (y : ℝ) : (site y).re = 1/2 := by simp [site]
@[simp] lemma site_im (y : ℝ) : (site y).im = y := by simp [site]

lemma site_injective : Function.Injective site := by
  intro a b he
  simpa using congrArg Complex.im he

lemma site_neg (y : ℝ) : site (-y) = 1 - site y := by
  simp only [site, Complex.ofReal_neg]
  ring

theorem ord_pos_iff (y : ℝ) :
    0 < zeroOrder (site y) ↔ xiEntire (site y) = 0 := by
  constructor
  · intro hy
    apply xiEntire_eq_zero_iff.mpr
    refine ⟨?_, by rw [site_re]; norm_num, by rw [site_re]; norm_num⟩
    exact apply_eq_zero_of_analyticOrderNatAt_ne_zero (Nat.ne_of_gt hy)
  · intro hy
    rw [← analyticOrderNatAt_xiEntire_eq_zeroOrder (xiEntire_eq_zero_iff.mp hy),
      analyticOrderNatAt]
    exact ENat.toNat_pos ((differentiable_xiEntire.analyticAt _).analyticOrderAt_ne_zero.mpr hy)
      (analyticOrderAt_xiEntire_ne_top_all _)

theorem order_reflect (s : ℂ) :
    analyticOrderNatAt xiEntire (1-s) = analyticOrderNatAt xiEntire s := by
  have h₁ : AnalyticAt ℂ (fun z : ℂ => 1-z) s := analyticAt_const.sub analyticAt_id
  have h₂ : deriv (fun z : ℂ => 1-z) s ≠ 0 := by simp
  have h₃ : xiEntire ∘ (fun z : ℂ => 1-z) = xiEntire := funext xiEntire_one_sub
  have h₄ := analyticOrderAt_comp_of_deriv_ne_zero (f := xiEntire) h₁ h₂
  rw [h₃] at h₄
  exact congrArg ENat.toNat h₄.symm

theorem zeroOrder_reflect (y : ℝ) (hy : xiEntire (site y) = 0) :
    zeroOrder (site (-y)) = zeroOrder (site y) := by
  have hz : xiEntire (site (-y)) = 0 := by rw [site_neg, xiEntire_one_sub, hy]
  rw [← analyticOrderNatAt_xiEntire_eq_zeroOrder (xiEntire_eq_zero_iff.mp hz),
    ← analyticOrderNatAt_xiEntire_eq_zeroOrder (xiEntire_eq_zero_iff.mp hy),
    site_neg, order_reflect]

/-- Positive distinct ordinates occur solely in the comparator. -/
abbrev Level := {y : ℝ // 0 < y ∧ 0 < zeroOrder (site y)}

namespace Level

def y (q : Level) : ℝ := q.val
noncomputable def d (q : Level) : ℕ := zeroOrder (site q.y)
noncomputable def x (q : Level) : ℝ := 1 / (1 + q.y^2)
noncomputable def pos (q : Level) : ℂ := site q.y
noncomputable def neg (q : Level) : ℂ := site (-q.y)

lemma y_pos (q : Level) : 0 < q.y := q.property.1
lemma d_pos (q : Level) : 0 < q.d := q.property.2
lemma x_pos (q : Level) : 0 < q.x := by unfold x; positivity
lemma x_lt (q : Level) : q.x < 1 := by
  have := q.y_pos
  unfold x
  exact (div_lt_one (by positivity)).mpr (by nlinarith)

lemma y_inj : Function.Injective y := fun _ _ h => Subtype.ext h

lemma x_inj : Function.Injective x := by
  intro p q hp
  apply y_inj
  have he : 1 + p.y^2 = 1 + q.y^2 := by simpa [x, one_div] using hp
  nlinarith [p.y_pos, q.y_pos]

lemma pos_inj : Function.Injective pos := fun _ _ h => y_inj (site_injective h)
lemma neg_injective : Function.Injective neg := fun _ _ h => y_inj (neg_inj.mp (site_injective h))

lemma is_root (q : Level) : xiEntire q.pos = 0 :=
  (ord_pos_iff _).mp q.d_pos

lemma is_root_neg (q : Level) : xiEntire q.neg = 0 := by
  rw [neg, site_neg, xiEntire_one_sub]
  exact q.is_root

lemma pos_order (q : Level) : analyticOrderNatAt xiEntire q.pos = q.d :=
  analyticOrderNatAt_xiEntire_eq_zeroOrder (xiEntire_eq_zero_iff.mp q.is_root)

lemma neg_order (q : Level) : analyticOrderNatAt xiEntire q.neg = q.d := by
  rw [neg, site_neg, order_reflect]
  exact q.pos_order

lemma mass_summable : Summable (fun q : Level => (q.d : ℝ) * q.x) := by
  simp only [d, x, site, mul_one_div]
  exact summable_zeroOrder_div_one_add_sq.comp_injective y_inj

noncomputable def term (a : ℝ) (q : Level) : ℝ := (q.d : ℝ)/(a^2+q.y^2)

lemma term_pos (a : ℝ) (q : Level) : 0 < term a q := by
  have hq := q.y_pos
  have hd := q.d_pos
  unfold term
  positivity

lemma term_le {a : ℝ} (ha : 1/2 ≤ a) (q : Level) : term a q ≤ 4 * ((q.d : ℝ)*q.x) := by
  unfold term x
  have hp := q.y_pos
  rw [mul_one_div, ← mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (q.d : ℝ) * (4*(a^2 + q.y^2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg q.y]) (by positivity)
    _ = _ := by ring

lemma term_summable {a : ℝ} (ha : 1/2 ≤ a) : Summable (term a) :=
  (mass_summable.mul_left 4).of_nonneg_of_le (fun q => (term_pos a q).le) (term_le ha)

noncomputable def total (a : ℝ) : ℝ := ∑' q : Level, term a q

lemma below_finite (T : ℝ) : {q : Level | q.y < T}.Finite := by
  have hl : 0 < 1/(1+T^2) := by positivity
  have he := mass_summable.tendsto_cofinite_zero.eventually (gt_mem_nhds hl)
  refine (show {q : Level | ¬(q.d : ℝ)*q.x < 1/(1+T^2)}.Finite from he).subset ?_
  intro q hq
  change q.y < T at hq
  change ¬(q.d : ℝ)*q.x < 1/(1+T^2)
  have hd : 1 ≤ (q.d : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt q.d_pos)
  apply not_lt_of_ge
  calc
    _ ≤ q.x := one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl
      (pow_le_pow_left₀ q.y_pos.le hq.le 2))
    _ ≤ _ := le_mul_of_one_le_left q.x_pos.le hd

noncomputable def below (T : ℝ) : Finset Level := (below_finite T).toFinset

@[simp] lemma mem_below {q : Level} {T : ℝ} : q ∈ below T ↔ q.y < T :=
  Set.Finite.mem_toFinset _

lemma below_tendsto {U : ℕ → ℝ} (hu : Tendsto U atTop atTop) :
    Tendsto (fun n => below (U n)) atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  have he : ∀ᶠ n in atTop, ∀ q ∈ s, q.y < U n :=
    (eventually_all_finset s).2 (fun q _ => hu.eventually (eventually_gt_atTop q.y))
  exact he.mono fun n hn q hq => mem_below.mpr (hn q hq)

end Level

lemma root_parts (h : PrimeEstimate.PrimeSumEstimate) {s : ℂ} (hs : xiEntire s = 0) :
    ∃ q : Level, q.y = |s.im| ∧ (q.pos = s ∨ q.neg = s) := by
  have he := on_line h hs
  have hr : site s.im = s := by
    apply Complex.ext
    · rw [site_re, he]
    · exact site_im _
  have h₀ : s.im ≠ 0 := by
    intro he₀
    exact xiEntire_ne_zero_on_rect (s := s) (by linarith) (by linarith)
      (by rw [he₀, abs_zero]; norm_num) hs
  rcases lt_or_gt_of_ne h₀ with hn | hp
  · have hroot : xiEntire (site (-s.im)) = 0 := by
      rw [site_neg, xiEntire_one_sub, hr, hs]
    refine ⟨⟨-s.im, neg_pos.mpr hn, (ord_pos_iff _).mpr hroot⟩, ?_, Or.inr ?_⟩
    · exact (abs_of_neg hn).symm
    · change site (- -s.im) = s
      rw [neg_neg, hr]
  · have hroot : xiEntire (site s.im) = 0 := by rw [hr, hs]
    exact ⟨⟨s.im, hp, (ord_pos_iff _).mpr hroot⟩, (abs_of_pos hp).symm, Or.inl hr⟩

noncomputable def rootsBelow (T : ℝ) : Finset ℂ :=
  (Level.below T).image Level.pos ∪ (Level.below T).image Level.neg

theorem box_for_levels (h : PrimeEstimate.PrimeSumEstimate) {T : ℝ} (ht : 2 ≤ T)
    (hb : ∀ s, Square T s → xiEntire s ≠ 0) :
    RootBox xiEntire T (rootsBelow T) := by
  refine ⟨differentiable_xiEntire, by linarith, by linarith, hb, ?_⟩
  intro s
  rw [rootsBelow, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩)
    · have hu := Level.mem_below.mp hq
      have hp := q.y_pos
      refine ⟨?_, ?_, ?_, ?_, q.is_root⟩ <;> simp only [Level.pos, site_re, site_im] <;> linarith
    · have hu := Level.mem_below.mp hq
      have hp := q.y_pos
      refine ⟨?_, ?_, ?_, ?_, q.is_root_neg⟩ <;>
        simp only [Level.neg, site_re, site_im] <;> linarith
  · rintro ⟨_,_,hs,hs',hz⟩
    obtain ⟨q,he,hq⟩ := root_parts h hz
    have hm : q ∈ Level.below T := Level.mem_below.mpr (by rw [he]; exact abs_lt.mpr ⟨hs,hs'⟩)
    exact hq.elim (fun hp => Or.inl ⟨q,hm,hp⟩) (fun hn => Or.inr ⟨q,hm,hn⟩)

lemma pair_at_site (a y : ℝ) :
    (site y - 1/2)^2 - (a : ℂ)^2 = -(((a^2+y^2 : ℝ) : ℂ)) := by
  simp only [site, add_sub_cancel_left, mul_pow, Complex.I_sq, Complex.ofReal_add,
    Complex.ofReal_pow]
  ring

lemma pairSum_eq (T a : ℝ) :
    pairSum xiEntire (1/2) (a : ℂ) (rootsBelow T) =
      (-2 : ℂ) * ((∑ q ∈ Level.below T, Level.term a q : ℝ) : ℂ) := by
  have hd : Disjoint ((Level.below T).image Level.pos) ((Level.below T).image Level.neg) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨q,_,he⟩ := Finset.mem_image.mp hz'
    have hneg : -q.y = p.y := site_injective he
    linarith [p.y_pos, q.y_pos]
  rw [pairSum, rootsBelow, Finset.sum_union hd, Finset.sum_image Level.pos_inj.injOn,
    Finset.sum_image Level.neg_injective.injOn, ← Finset.sum_add_distrib, Complex.ofReal_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [q.pos_order, q.neg_order, Level.pos, Level.neg, pair_at_site, pair_at_site, neg_sq,
    Level.term, Complex.ofReal_div, Complex.ofReal_natCast, div_neg]
  ring

theorem limit_pairSum {U : ℕ → ℝ} (hu : Tendsto U atTop atTop)
    {a : ℝ} (ha : 1/2 ≤ a) :
    Tendsto (fun n => pairSum xiEntire (1/2) (a : ℂ) (rootsBelow (U n))) atTop
      (𝓝 ((-2 : ℂ) * (Level.total a : ℂ))) := by
  have hc : Tendsto (fun n => ∑ q ∈ Level.below (U n), Level.term a q)
      atTop (𝓝 (Level.total a)) :=
    (Level.term_summable ha).hasSum.comp (Level.below_tendsto hu)
  simp only [pairSum_eq]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hc).const_mul (-2 : ℂ)

lemma pairValue_xi (a : ℝ) :
    pairValue xiEntire (1/2) (a : ℂ) =
      logDeriv xiEntire (1/2 + (a : ℂ)) / (a : ℂ) := by
  apply pairValue_of_odd
  rw [show (1/2 : ℂ) - (a : ℂ) = 1 - (1/2+(a : ℂ)) by ring, logDeriv_xiEntire_one_sub]

lemma marks_ok (h : PrimeEstimate.PrimeSumEstimate) {a : ℝ} (ha : 1/2 ≤ a) :
    (a : ℂ) ≠ 0 ∧ xiEntire (1/2+(a : ℂ)) ≠ 0 ∧ xiEntire (1/2-(a : ℂ)) ≠ 0 := by
  have hp : (1/2 : ℝ) < (1/2 + (a : ℂ)).re := by
    rw [Complex.add_re, Complex.ofReal_re, show (1/2 : ℂ).re = 1/2 by simp]
    linarith
  refine ⟨Complex.ofReal_ne_zero.mpr (by linarith), no_right h hp, ?_⟩
  rw [show (1/2 : ℂ) - (a : ℂ) = 1 - (1/2+(a : ℂ)) by ring, xiEntire_one_sub]
  exact no_right h hp

/-- This difference must be constant for all positive real samples a ≥ 1/2. -/
noncomputable def discrepancy (a : ℝ) : ℝ :=
  (logDeriv xiEntire (1/2 + (a : ℂ))).re / a - 2 * Level.total a

theorem discrepancy_const (h : PrimeEstimate.PrimeSumEstimate) {a b : ℝ}
    (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) : discrepancy a = discrepancy b := by
  obtain ⟨U,B,hu,hB,hlo,hcl,hbd⟩ := good_squares
  have hbox (n : ℕ) := box_for_levels h (hlo n) (hcl n)
  obtain ⟨ha₀,ha₁,ha₂⟩ := marks_ok h ha
  obtain ⟨hb₀,hb₁,hb₂⟩ := marks_ok h hb
  have he := pair_plus_limit_eq hu hB (Eventually.of_forall hbd) (Eventually.of_forall hbox)
    ha₀ ha₁ ha₂ hb₀ hb₁ hb₂ (limit_pairSum hu ha) (limit_pairSum hu hb)
  rw [pairValue_xi, pairValue_xi] at he
  have hr := congrArg Complex.re he
  simpa [discrepancy, Complex.div_ofReal_re, Complex.mul_re, sub_eq_add_neg] using hr

#print axioms no_right
#print axioms root_parts
#print axioms pairSum_eq
#print axioms discrepancy_const

end HilbertPolya.DirectSpectrum
