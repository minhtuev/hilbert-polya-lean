import HilbertPolya.Analytic.RectResidue

/-!
# `HilbertPolya.DirectSpectrum.Residue`

Residue extraction for the partial-fraction expansion of `xi'(1/2 + a) / (2 a xi(1/2 + a))`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex MeasureTheory

namespace HilbertPolya.DirectSpectrum

/-- Boundary of the rectangle with real interval [a,b] and imaginary interval [c,d]. -/
def Edge (a b c d : ℝ) (z : ℂ) : Prop :=
  (z.re ∈ Set.Icc a b ∧ (z.im = c ∨ z.im = d)) ∨
  (z.im ∈ Set.Icc c d ∧ (z.re = a ∨ z.re = b))

/-- Open rectangle. -/
def Inside (a b c d : ℝ) (z : ℂ) : Prop :=
  a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d

/-- Hypotheses of the existing entire-function residue identity. -/
structure Box (g : ℂ → ℂ) (a b c d : ℝ) (S : Finset ℂ) : Prop where
  entire : Differentiable ℂ g
  width : a < b
  height : c < d
  clear : ∀ z : ℂ, Edge a b c d z → g z ≠ 0
  roots : ∀ z : ℂ, z ∈ S ↔ a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d ∧ g z = 0

/-- A marked point may be anywhere strictly inside provided it is not a zero. -/
structure Mark (g : ℂ → ℂ) (a b c d : ℝ) (p : ℂ) : Prop where
  inside : Inside a b c d p
  nonzero : g p ≠ 0

variable {g : ℂ → ℂ} {a b c d : ℝ} {S : Finset ℂ} {p z : ℂ}

lemma Mark.edge_ne (hp : Mark g a b c d p) (hz : Edge a b c d z) : z ≠ p := by
  intro he
  subst z
  obtain ⟨ha,hb,hc,hd⟩ := hp.inside
  rcases hz with ⟨_,h | h⟩ | ⟨_,h | h⟩ <;> linarith

lemma Mark.root_ne (hp : Mark g a b c d p) (h : Box g a b c d S) (hz : z ∈ S) :
    z ≠ p := by
  intro he
  subst z
  exact hp.nonzero ((h.roots p).mp hz).2.2.2.2

/-- Combine continuous boundary summands. Nothing is required at poles in the interior. -/
lemma boundary_combine {F G H : ℂ → ℂ} (hab : a ≤ b) (hcd : c ≤ d) (α β : ℂ)
    (hf : ∀ s, Edge a b c d s → ContinuousAt F s)
    (hg : ∀ s, Edge a b c d s → ContinuousAt G s)
    (he : ∀ s, Edge a b c d s → H s = α * F s + β * G s) :
    rectBoundaryIntegral H a b c d =
      α * rectBoundaryIntegral F a b c d + β * rectBoundaryIntegral G a b c d := by
  have side (u v : ℝ) (γ : ℝ → ℂ) (hγ : Continuous γ)
      (hE : ∀ t ∈ Set.uIcc u v, Edge a b c d (γ t)) :
      (∫ t in u..v, H (γ t)) =
        α * (∫ t in u..v, F (γ t)) + β * (∫ t in u..v, G (γ t)) := by
    have h₁ : IntervalIntegrable (fun t => α * F (γ t)) volume u v := by
      refine ContinuousOn.intervalIntegrable ?_
      intro t ht
      exact (continuousAt_const.mul
        ((hf _ (hE t ht)).comp hγ.continuousAt)).continuousWithinAt
    have h₂ : IntervalIntegrable (fun t => β * G (γ t)) volume u v := by
      refine ContinuousOn.intervalIntegrable ?_
      intro t ht
      exact (continuousAt_const.mul
        ((hg _ (hE t ht)).comp hγ.continuousAt)).continuousWithinAt
    calc
      _ = ∫ t in u..v, α * F (γ t) + β * G (γ t) :=
        intervalIntegral.integral_congr (fun t ht => he _ (hE t ht))
      _ = _ := by
        rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
  have h₁ := side a b (fun x => (x : ℂ) + (c : ℂ) * I) (by fun_prop)
    (fun _ hx => Or.inl ⟨by simpa [Set.uIcc_of_le hab] using hx, Or.inl (by simp)⟩)
  have h₂ := side a b (fun x => (x : ℂ) + (d : ℂ) * I) (by fun_prop)
    (fun _ hx => Or.inl ⟨by simpa [Set.uIcc_of_le hab] using hx, Or.inr (by simp)⟩)
  have h₃ := side c d (fun y => (b : ℂ) + (y : ℂ) * I) (by fun_prop)
    (fun _ hy => Or.inr ⟨by simpa [Set.uIcc_of_le hcd] using hy, Or.inr (by simp)⟩)
  have h₄ := side c d (fun y => (a : ℂ) + (y : ℂ) * I) (by fun_prop)
    (fun _ hy => Or.inr ⟨by simpa [Set.uIcc_of_le hcd] using hy, Or.inl (by simp)⟩)
  simp only [rectBoundaryIntegral, h₁, h₂, h₃, h₄]
  ring

lemma Box.deriv_entire (h : Box g a b c d S) : Differentiable ℂ (deriv g) :=
  fun s => ((h.entire.analyticAt s).deriv).differentiableAt

lemma Box.continuousAt_log (h : Box g a b c d S) (hz : Edge a b c d z) :
    ContinuousAt (logDeriv g) z := by
  change ContinuousAt (fun s => deriv g s / g s) z
  exact (h.deriv_entire z).continuousAt.div (h.entire z).continuousAt (h.clear z hz)

/-- DirectSpectrum (4). The sign is fixed by the denominator z - p in the sum. -/
theorem rect_marked (h : Box g a b c d S) (hp : Mark g a b c d p) :
    rectBoundaryIntegral (fun s => logDeriv g s / (s - p)) a b c d =
      2 * Real.pi * I *
        (logDeriv g p + ∑ z ∈ S, (analyticOrderNatAt g z : ℂ) / (z - p)) := by
  let Φ : ℂ → ℂ := fun s => -(dslope g p s) / g p
  let Ψ : ℂ → ℂ := fun s => deriv g s / g p
  have hd : Differentiable ℂ (dslope g p) :=
    differentiableOn_univ.mp <|
      (Complex.differentiableOn_dslope Filter.univ_mem).mpr (differentiableOn_univ.mpr h.entire)
  have hΦ : Differentiable ℂ Φ := hd.neg.div_const _
  have hΨ : Differentiable ℂ Ψ := h.deriv_entire.div_const _
  have hsplit := boundary_combine (F := fun s => Ψ s / (s - p))
    (G := fun s => Φ s * logDeriv g s) (H := fun s => logDeriv g s / (s - p))
    h.width.le h.height.le 1 1
    (fun s hs => (hΨ s).continuousAt.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr (hp.edge_ne hs)))
    (fun s hs => (hΦ s).continuousAt.mul (h.continuousAt_log hs))
  have heq : ∀ s, Edge a b c d s →
      logDeriv g s / (s - p) = 1 * (Ψ s / (s - p)) + 1 * (Φ s * logDeriv g s) := by
    intro s hs
    have hsp := hp.edge_ne hs
    dsimp only [Φ, Ψ]
    rw [dslope_of_ne g hsp, slope_def_field, logDeriv_apply]
    field_simp [h.clear s hs, hp.nonzero, sub_ne_zero.mpr hsp]
    ring
  have hsum : (∑ z ∈ S, (analyticOrderNatAt g z : ℂ) * Φ z) =
      ∑ z ∈ S, (analyticOrderNatAt g z : ℂ) / (z - p) := by
    refine Finset.sum_congr rfl fun z hz => ?_
    have hzp := hp.root_ne h hz
    dsimp only [Φ]
    rw [dslope_of_ne g hzp, slope_def_field, ((h.roots z).mp hz).2.2.2.2]
    field_simp [hp.nonzero, sub_ne_zero.mpr hzp]
    ring
  obtain ⟨ha,hb,hc,hc'⟩ := hp.inside
  rw [hsplit heq, rectBoundaryIntegral_div_sub hΨ ha hb hc hc',
    rectBoundaryIntegral_mul_logDeriv_entire hΦ h.entire h.width h.height h.clear S h.roots,
    hsum]
  simp only [one_mul, Ψ, logDeriv_apply, mul_add]

variable {m r t : ℂ}

/-- A symmetric pair of marked points. -/
structure Pair (g : ℂ → ℂ) (a b c d : ℝ) (m r : ℂ) : Prop where
  radius : r ≠ 0
  plus : Mark g a b c d (m + r)
  minus : Mark g a b c d (m - r)

lemma quad_ne (hu : z ≠ m + r) (hv : z ≠ m - r) : (z - m)^2 - r^2 ≠ 0 := by
  rw [show (z - m)^2 - r^2 = (z - (m + r)) * (z - (m - r)) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hv)

lemma pair_split (y : ℂ) (hr : r ≠ 0) (hu : z ≠ m + r) (hv : z ≠ m - r) :
    y / ((z - m)^2 - r^2) =
      (2*r)⁻¹ * (y / (z - (m + r))) + (-(2*r)⁻¹) * (y / (z - (m - r))) := by
  rw [show (z - m)^2 - r^2 = (z - (m + r)) * (z - (m - r)) by ring]
  field_simp [hr, sub_ne_zero.mpr hu, sub_ne_zero.mpr hv]
  ring

/-- The normalized contribution of the two marked poles. -/
noncomputable def pairValue (g : ℂ → ℂ) (m r : ℂ) : ℂ :=
  (logDeriv g (m+r) - logDeriv g (m-r)) / (2*r)

/-- The finite sum includes every zero with its analytic order. -/
noncomputable def pairSum (g : ℂ → ℂ) (m r : ℂ) (S : Finset ℂ) : ℂ :=
  ∑ z ∈ S, (analyticOrderNatAt g z : ℂ) / ((z - m)^2 - r^2)

lemma Pair.continuousAt (hp : Pair g a b c d m r) (h : Box g a b c d S)
    (hz : Edge a b c d z) :
    ContinuousAt (fun s => logDeriv g s / ((s - m)^2 - r^2)) z :=
  (h.continuousAt_log hz).div (by fun_prop)
    (quad_ne (hp.plus.edge_ne hz) (hp.minus.edge_ne hz))

theorem rect_pair (h : Box g a b c d S) (hp : Pair g a b c d m r) :
    rectBoundaryIntegral (fun s => logDeriv g s / ((s - m)^2 - r^2)) a b c d =
      2 * Real.pi * I * (pairValue g m r + pairSum g m r S) := by
  have hs := boundary_combine
    (F := fun s => logDeriv g s / (s - (m + r)))
    (G := fun s => logDeriv g s / (s - (m - r)))
    (H := fun s => logDeriv g s / ((s - m)^2 - r^2))
    h.width.le h.height.le (2*r)⁻¹ (-(2*r)⁻¹)
    (fun s hz => (h.continuousAt_log hz).div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr (hp.plus.edge_ne hz)))
    (fun s hz => (h.continuousAt_log hz).div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr (hp.minus.edge_ne hz)))
    (fun s hz => pair_split _ hp.radius (hp.plus.edge_ne hz) (hp.minus.edge_ne hz))
  have hsum : pairSum g m r S =
      (2*r)⁻¹ * (∑ z ∈ S, (analyticOrderNatAt g z : ℂ) / (z - (m + r))) +
      (-(2*r)⁻¹) * (∑ z ∈ S, (analyticOrderNatAt g z : ℂ) / (z - (m - r))) := by
    rw [pairSum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun z hz =>
      pair_split _ hp.radius (hp.plus.root_ne h hz) (hp.minus.root_ne h hz))
  have hv : pairValue g m r =
      (2*r)⁻¹ * logDeriv g (m+r) + (-(2*r)⁻¹) * logDeriv g (m-r) := by
    rw [pairValue, div_eq_mul_inv]
    ring
  rw [hs, rect_marked h hp.plus, rect_marked h hp.minus, hsum, hv]
  ring

/-- Four marked poles. There is no requirement that the two radii be distinct. -/
theorem rect_four (h : Box g a b c d S)
    (hp : Pair g a b c d m r) (hq : Pair g a b c d m t) :
    rectBoundaryIntegral
      (fun s => logDeriv g s * ((r^2 - t^2) /
        (((s - m)^2 - r^2) * ((s - m)^2 - t^2)))) a b c d =
      2 * Real.pi * I * ((pairValue g m r + pairSum g m r S) -
                          (pairValue g m t + pairSum g m t S)) := by
  have hs := boundary_combine
    (F := fun s => logDeriv g s / ((s - m)^2 - r^2))
    (G := fun s => logDeriv g s / ((s - m)^2 - t^2))
    (H := fun s => logDeriv g s * ((r^2 - t^2) /
        (((s - m)^2 - r^2) * ((s - m)^2 - t^2))))
    h.width.le h.height.le 1 (-1)
    (fun _ hz => hp.continuousAt h hz)
    (fun _ hz => hq.continuousAt h hz)
    (by
      intro s hz
      have hu := quad_ne (hp.plus.edge_ne hz) (hp.minus.edge_ne hz)
      have hv := quad_ne (hq.plus.edge_ne hz) (hq.minus.edge_ne hz)
      field_simp [hu, hv]
      ring)
  rw [hs, rect_pair h hp, rect_pair h hq]
  ring

/-- For an odd logarithmic derivative about the center the marked term is L(m+r)/r. -/
theorem pairValue_of_odd (h : logDeriv g (m-r) = -logDeriv g (m+r)) :
    pairValue g m r = logDeriv g (m+r) / r := by
  rw [pairValue, h, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
  ring

#print axioms rect_marked
#print axioms rect_pair
#print axioms rect_four
#print axioms pairValue_of_odd

end HilbertPolya.DirectSpectrum
