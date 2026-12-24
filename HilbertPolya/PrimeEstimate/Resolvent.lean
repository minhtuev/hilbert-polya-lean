import HilbertPolya.Analytic.TierABridge

/-!
# `HilbertPolya.PrimeEstimate.Resolvent`

Resolvent and full-spectrum definitions (`fullSpectrum`, `ShiftInverse`) for unbounded self-adjoint operators.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal BigOperators

namespace HilbertPolya.PrimeEstimateResolvent

/- Private test-function lemmas reproduced from
HilbertPolya.Analytic.WeilPositivityEquiv, lines 517–537 and 847–877. -/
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

private lemma isCc2Test_add {f g : ℝ → ℂ} (hf : IsCc2Test f) (hg : IsCc2Test g) :
    IsCc2Test (f + g) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

private lemma isCc2Test_smul (c : ℂ) {f : ℝ → ℂ} (hf : IsCc2Test f) :
    IsCc2Test (c • f) :=
  ⟨hf.1.const_smul c, hf.2.smul_left⟩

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

private theorem q_scale (c : ℂ) {f : ℝ → ℂ} (hf : IsCc2Test f) :
    (weilFormZetaFull (c • f)).re = ‖c‖^2 * (weilFormZetaFull f).re := by
  have h : weilFormZetaFull (c • f) = (c * star c) * weilFormZetaFull f := by
    rw [weilExplicitFormula_unconditional (isCc2Test_smul c hf),
      weilExplicitFormula_unconditional hf, ← tsum_mul_left]
    refine tsum_congr fun ρ => ?_
    simp only [weilPhi, poleEval_smul, star_mul]
    ring
  rw [h, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem q_parallel {g f : ℝ → ℂ} (hg : IsCc2Test g) (hf : IsCc2Test f) :
    (weilFormZetaFull (g + f)).re + (weilFormZetaFull (g + (-1 : ℂ) • f)).re =
      2 * ((weilFormZetaFull g).re + (weilFormZetaFull f).re) := by
  have hm := isCc2Test_smul (-1) hf
  have h₁ := isCc2Test_add hg hf
  have h₂ := isCc2Test_add hg hm
  have h : weilFormZetaFull (g + f) + weilFormZetaFull (g + (-1 : ℂ) • f) =
      2 * (weilFormZetaFull g + weilFormZetaFull f) := by
    rw [weilExplicitFormula_unconditional h₁, weilExplicitFormula_unconditional h₂,
      weilExplicitFormula_unconditional hg, weilExplicitFormula_unconditional hf,
      ← (summable_strip_zeroOrder_mul_weilPhi h₁).tsum_add
        (summable_strip_zeroOrder_mul_weilPhi h₂),
      ← (summable_strip_zeroOrder_mul_weilPhi hg).tsum_add
        (summable_strip_zeroOrder_mul_weilPhi hf), ← tsum_mul_left]
    refine tsum_congr fun ρ => ?_
    simp only [weilPhi, poleEval_add hg hf, poleEval_add hg hm, poleEval_smul, star_add,
      star_mul, star_neg, star_one]
    ring
  simpa only [two_mul, Complex.add_re] using congrArg Complex.re h

/-- A strictly positive variational mass at even one frequency forces
nonnegativity on the whole test space. If f is in the evaluation
kernel, both g+f and g-f are admissible whenever g is. Infimizing
the parallelogram identity avoids any supposition of attainment. -/
theorem positivity_of_mass {r : ℝ} (hm : 0 < cdMass weilFormZetaFull r) :
    ∀ f : ℝ → ℂ, IsCc2Test f → 0 ≤ (weilFormZetaFull f).re := by
  let S := {y : ℝ | ∃ f : ℝ → ℂ, IsCc2Test f ∧ fourierEval f r = 1 ∧
    y = (weilFormZetaFull f).re}
  change 0 < sInf S at hm
  have hne : S.Nonempty :=
    ⟨_, windowTest r 1, windowTest_isCc2 r one_pos, fourierEval_windowTest_self r one_pos, rfl⟩
  have hbd : BddBelow S := by
    by_contra h
    exact hm.ne' (Real.sInf_of_not_bddBelow h)
  have hle : ∀ g : ℝ → ℂ, IsCc2Test g → fourierEval g r = 1 →
      sInf S ≤ (weilFormZetaFull g).re :=
    fun g hg h => csInf_le hbd ⟨g, hg, h, rfl⟩
  intro f hf
  by_cases h0 : fourierEval f r = 0
  · have h' : sInf S - (weilFormZetaFull f).re ≤ sInf S := by
      apply le_csInf hne
      rintro _ ⟨g, hg, hgn, rfl⟩
      have hn := isCc2Test_smul (-1) hf
      have hp := hle _ (isCc2Test_add hg hf) (by
        unfold fourierEval at hgn h0 ⊢
        rw [poleEval_add hg hf, hgn, h0, add_zero])
      have hn' := hle _ (isCc2Test_add hg hn) (by
        unfold fourierEval at hgn h0 ⊢
        rw [poleEval_add hg hn, poleEval_smul, hgn, h0, mul_zero, add_zero])
      linarith [q_parallel hg hf]
    linarith
  · let c := (fourierEval f r)⁻¹
    have hc : fourierEval (c • f) r = 1 := by
      rw [fourierEval, poleEval_smul]
      exact inv_mul_cancel₀ h0
    have h := hm.trans_le (hle _ (isCc2Test_smul c hf) hc)
    rw [q_scale c hf] at h
    exact (pos_of_mul_pos_right h (sq_nonneg _)).le

/-- If global Weil positivity fails, the CD construction has no
coordinates. This prevents using compactness alone as evidence of
any spectral match. -/
theorem no_index_of_failed_positivity
    (h : ¬ ∀ f : ℝ → ℂ, IsCc2Test f → 0 ≤ (weilFormZetaFull f).re) :
    IsEmpty (CDIndex weilFormZetaFull) := by
  refine ⟨fun i => ?_⟩
  have h₁ : 1 ≤ cdMass weilFormZetaFull i.1 := by
    by_contra ht
    have h0 := Nat.floor_eq_zero.mpr (not_le.mp ht)
    exact (Fin.pos i.2).ne' h0
  exact h (positivity_of_mass (zero_lt_one.trans_le h₁))

/-- Local finiteness requires no arithmetic input. In proving a given
frequency belongs to a finite comparison set, its own occupancy
supplies the needed positivity. -/
theorem occupied_finite (B : ℝ) :
    {r : ℝ | |r| ≤ B ∧ 1 ≤ cdMass weilFormZetaFull r}.Finite := by
  let Z := {z : ℂ // IsNontrivialZero z}
  let a : Z → ℝ := fun z => (zeroOrder z.1 : ℝ) / (1 + z.1.im^2)
  let ε : ℝ := 1 / (1+B^2)
  have hε : 0 < ε := by unfold ε; positivity
  have ha : Summable a := summable_strip_zeroOrder_div_one_add_im_sq
  have hsmall : ∀ᶠ z in cofinite, a z < ε :=
    ha.tendsto_cofinite_zero.eventually (gt_mem_nhds hε)
  have hfin : {z : Z | ¬ a z < ε}.Finite := eventually_cofinite.mp hsmall
  apply (hfin.image (fun z : Z => z.1.im)).subset
  intro r hr
  have hm : 1 ≤ cdMass weilFormZetaFull r := hr.2
  have hpos := positivity_of_mass (zero_lt_one.trans_le hm)
  have hspec := isHilbertPolyaUnboundedStrip_weilCDHamiltonian_of_weilPositivity hpos
  have hn : 0 < Nat.floor (cdMass weilFormZetaFull r) := by
    by_contra ht
    exact (not_lt_of_ge hm) (Nat.floor_eq_zero.mp (show Nat.floor (cdMass weilFormZetaFull r) = 0 by omega))
  have hzero : IsNontrivialZero (1/2 + (r : ℂ) * Complex.I) :=
    (hspec.2.1 r).mp ((cdHamiltonian_hasEigenvalue_iff_floor weilFormZetaFull r).mpr
      ⟨r, rfl, hn⟩)
  let z : Z := ⟨_, hzero⟩
  have him : z.1.im = r := by simp [z]
  have horder : 1 ≤ (zeroOrder z.1 : ℝ) := by
    rw [cdMass_weilFormZetaFull_eq_zeroOrder_of_rh
      (riemannHypothesis_of_weilPositivity hpos)] at hm
    exact hm
  refine ⟨z, ?_, him⟩
  change ¬ a z < ε
  apply not_lt.mpr
  dsimp only [a, ε]
  rw [him]
  have hsq : r^2 ≤ B^2 := by
    have h₁ : |r| ≤ B := hr.1
    nlinarith [sq_abs r, abs_nonneg r]
  exact div_le_div₀ (by positivity) horder (by positivity) (by linarith)

theorem compact_weil_resolvent : IsCompactOperator weilCDResolvent :=
  cdResolvent_isCompact_of_discrete weilFormZetaFull occupied_finite

#print axioms positivity_of_mass
#print axioms no_index_of_failed_positivity
#print axioms occupied_finite
#print axioms compact_weil_resolvent

section Ordinary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The two inverse identities for the densely defined shift H−z.
In particular R maps the entire space into the domain. -/
def ShiftInverse (H : E →ₗ.[ℂ] E) (z : ℂ) (R : E →L[ℂ] E) : Prop :=
  (∀ x : H.domain, R (H x - z • (x : E)) = (x : E)) ∧
  ∀ y : E, ∃ x : H.domain, (x : E) = R y ∧ H x - z • (x : E) = y

/-- The spectrum in terms of absence of a bounded, everywhere-defined
two-sided inverse. No compactness restriction on that inverse. -/
def fullSpectrum (H : E →ₗ.[ℂ] E) : Set ℂ :=
  {z | ¬ ∃ R : E →L[ℂ] E, ShiftInverse H z R}

theorem eigen_mem_full {H : E →ₗ.[ℂ] E} {z : ℂ}
    (h : ∃ x : H.domain, x ≠ 0 ∧ H x = z • (x : E)) :
    z ∈ fullSpectrum H := by
  obtain ⟨x, hne, hx⟩ := h
  rintro ⟨R, hr⟩
  apply hne
  have h0 := hr.1 x
  rw [hx, sub_self, map_zero] at h0
  exact Subtype.ext h0.symm

end Ordinary

private theorem bound_scalar {ι : Type} {C : ℝ} (hC : 0 ≤ C)
    {w : ι → ℂ} (hw : ∀ i, ‖w i‖ ≤ C)
    (x : lp (fun _ : ι => ℂ) 2) (i : ι) :
    ‖w i * x i‖ ≤ ‖((C : ℂ) • x) i‖ := by
  rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hC, norm_mul]
  exact mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)

private noncomputable def scalarMap {ι : Type} (w : ι → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ i, ‖w i‖ ≤ C) :
    lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => w i * x i,
        (lp.memℓp ((C : ℂ) • x)).mono' (bound_scalar hC hw x)⟩
      map_add' := fun x y => by
        ext i
        change w i * (x i + y i) = w i * x i + w i * y i
        ring
      map_smul' := fun c x => by
        ext i
        simp [mul_left_comm] }
    C
    (fun x => by
      have he : ‖((C : ℂ) • x)‖ = C * ‖x‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
      rw [← he]
      exact lp.norm_mono (by norm_num) (bound_scalar hC hw x))

private noncomputable def ratio (z : ℂ) (r : ℝ) : ℂ :=
  ((Real.sqrt (1/4 + r^2) : ℝ) : ℂ) / ((r : ℂ) - z)

private theorem ratio_tail {z : ℂ} {r : ℝ} (hr : 2 * (‖z‖ + 1) < |r|) :
    ‖ratio z r‖ ≤ 2 := by
  have h := norm_sub_norm_le (r : ℂ) z
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  have hd : 0 < ‖(r : ℂ) - z‖ := by linarith [norm_nonneg z]
  have hs : Real.sqrt (1/4 + r^2) ≤ |r| + 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_abs r, abs_nonneg r]⟩
  rw [ratio, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ hd]
  linarith

private theorem mass_ge_one {W : (ℝ → ℂ) → ℂ} (i : CDIndex W) :
    1 ≤ cdMass W i.1 := by
  by_contra h
  exact (Fin.pos i.2).ne' (Nat.floor_eq_zero.mpr (not_le.mp h))

private theorem ratio_bound (W : (ℝ → ℂ) → ℂ)
    (hf : ∀ B : ℝ, {r : ℝ | |r| ≤ B ∧ 1 ≤ cdMass W r}.Finite) (z : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : CDIndex W, ‖ratio z i.1‖ ≤ C := by
  obtain ⟨M, hM⟩ := ((hf (2 * (‖z‖ + 1))).image fun r => ‖ratio z r‖).bddAbove
  refine ⟨max M 2, (by norm_num : (0:ℝ) ≤ 2).trans (le_max_right _ _), ?_⟩
  intro i
  rcases le_or_gt |i.1| (2 * (‖z‖ + 1)) with h | h
  · exact (hM ⟨i.1, ⟨h, mass_ge_one i⟩, rfl⟩).trans (le_max_left _ _)
  · exact (ratio_tail h).trans (le_max_right _ _)

/-- For every locally finite function of CD masses, the actual
resolvent at z factors through the existing compact embedding, with
bounded scalar multiplier sqrt(1/4+r^2)/(r-z). -/
theorem inverse_of_discrete (W : (ℝ → ℂ) → ℂ)
    (hf : ∀ B : ℝ, {r : ℝ | |r| ≤ B ∧ 1 ≤ cdMass W r}.Finite) (z : ℂ)
    (hne : ¬ ∃ x : (cdHamiltonian W).domain, x ≠ 0 ∧
      cdHamiltonian W x = z • (x : CDHilbert W)) :
    ∃ R : CDHilbert W →L[ℂ] CDHilbert W, ShiftInverse (cdHamiltonian W) z R ∧
      IsCompactOperator R := by
  have hz (i : CDIndex W) : ((i.1 : ℝ) : ℂ) - z ≠ 0 := by
    intro h
    exact hne ((cdHamiltonian_hasEigenvalue_iff_floor W z).mpr
      ⟨i.1, (sub_eq_zero.mp h).symm, Fin.pos i.2⟩)
  obtain ⟨C, hC, hb⟩ := ratio_bound W hf z
  let A := scalarMap (fun i : CDIndex W => ratio z i.1) C hC hb
  let R := A.comp (cdEmbedding W)
  have hcomp : IsCompactOperator (cdEmbedding W) :=
    (formResolvent_isCompactOperator_iff (cdEmbedding W)).mp (cdResolvent_isCompact_of_discrete W hf)
  have hmul (y : CDHilbert W) (i : CDIndex W) :
      (((i.1 : ℝ) : ℂ) - z) * R y i = y i := by
    let d : ℝ := Real.sqrt (1/4 + i.1^2)
    have hd : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold d; positivity)
    change (((i.1 : ℝ) : ℂ) - z) * (((d : ℂ) / ((i.1 : ℂ) - z)) *
      (((1 / d : ℝ) : ℂ) * y i)) = y i
    rw [Complex.ofReal_div, Complex.ofReal_one]
    have hn := hz i
    field_simp
  refine ⟨R, ⟨?_, ?_⟩, hcomp.clm_comp A⟩
  · intro x
    ext i
    apply mul_left_cancel₀ (hz i)
    rw [hmul, lp.coeFn_sub, Pi.sub_apply, cdHamiltonian_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, sub_mul]
  · intro y
    have hfun : (fun i : CDIndex W => ((i.1 : ℝ) : ℂ) * R y i) = ⇑(y + z • R y) := by
      funext i
      rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      have h := hmul y i
      rw [sub_mul] at h
      exact sub_eq_iff_eq_add.mp h
    have hdom : R y ∈ (cdHamiltonian W).domain := by
      change Memℓp (fun i : CDIndex W => ((i.1 : ℝ) : ℂ) * R y i) 2
      rw [hfun]
      exact lp.memℓp _
    refine ⟨⟨R y, hdom⟩, rfl, ?_⟩
    ext i
    rw [lp.coeFn_sub, Pi.sub_apply, cdHamiltonian_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul]
    exact (sub_mul _ _ _).symm.trans (hmul y i)

/-- A complete dichotomy, including all nonreal shifts. -/
theorem full_iff_eigen (z : ℂ) :
    z ∈ fullSpectrum weilCDHamiltonian ↔
      ∃ x : weilCDHamiltonian.domain, x ≠ 0 ∧
        weilCDHamiltonian x = z • (x : CDHilbert weilFormZetaFull) := by
  refine ⟨fun h => ?_, eigen_mem_full⟩
  by_contra hn
  obtain ⟨R, hR, _⟩ := inverse_of_discrete weilFormZetaFull occupied_finite z hn
  exact h ⟨R, hR⟩

theorem compact_inverse_off_spectrum (z : ℂ) (hz : z ∉ fullSpectrum weilCDHamiltonian) :
    ∃ R : CDHilbert weilFormZetaFull →L[ℂ] CDHilbert weilFormZetaFull,
      ShiftInverse weilCDHamiltonian z R ∧ IsCompactOperator R :=
  inverse_of_discrete weilFormZetaFull occupied_finite z (fun h => hz (eigen_mem_full h))

/-- A concrete nonempty resolvent set, independently of the comparison. -/
theorem compact_inverse_I :
    ∃ R : CDHilbert weilFormZetaFull →L[ℂ] CDHilbert weilFormZetaFull,
      ShiftInverse weilCDHamiltonian Complex.I R ∧ IsCompactOperator R := by
  apply compact_inverse_off_spectrum
  rw [full_iff_eigen, weilCDHamiltonian, cdHamiltonian_hasEigenvalue_iff_floor]
  rintro ⟨r, h, _⟩
  have hi := congrArg Complex.im h
  simp at hi

/-- Any verified point-spectrum comparison gives the *full* complex
spectrum, with compact resolvent at every other point. -/
theorem full_iff_zero (h : IsHilbertPolyaUnboundedStrip weilCDHamiltonian) (z : ℂ) :
    z ∈ fullSpectrum weilCDHamiltonian ↔ IsNontrivialZero (1/2 + z * Complex.I) :=
  (full_iff_eigen z).trans (h.2.1 z)

#hp_natural ShiftInverse
#hp_natural fullSpectrum
#hp_natural inverse_of_discrete
#print axioms full_iff_eigen
#print axioms compact_inverse_off_spectrum
#print axioms compact_inverse_I
#print axioms full_iff_zero

end HilbertPolya.PrimeEstimateResolvent
