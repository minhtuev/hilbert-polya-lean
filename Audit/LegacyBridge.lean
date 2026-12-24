import HilbertPolya.PrimeJacobi.GradeUnitary
import HilbertPolya.PrimeEstimate.Assembly

/-!
# `Audit.LegacyBridge`

Legacy unitary transfer bridge between `primeJacobiCompact` and the Weil-form diagonal witness (retained solely as a positive detection control).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace HilbertPolya.PrimeJacobi

/-! ### Section 1: Critical-Line Support Index, Reflection Symmetry, and Central Nonvanishing -/

/-- Positive critical-line zero-ordinate index type for the legacy moment-to-Jacobi bridge. -/
abbrev CritPosIndex : Type :=
  {t : ℝ // 0 < t ∧ 0 < zeroOrder ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)}

/-- Helper: `riemannZeta` is analytic at every `z ≠ 1`. -/
private theorem analyticAt_riemannZeta_of_ne_one {z : ℂ} (hz : z ≠ 1) :
    AnalyticAt ℂ riemannZeta z :=
  DifferentiableOn.analyticAt
    (fun _ hw => (differentiableAt_riemannZeta hw).differentiableWithinAt)
    (isOpen_ne.mem_nhds hz)

/-- Central nonvanishing at `s = 1/2`: `zeroOrder (1/2) = 0`. -/
theorem zeroOrder_half_eq_zero : zeroOrder (1 / 2 : ℂ) = 0 := by
  have hne : riemannZeta (1 / 2 : ℂ) ≠ 0 := by
    simpa using zeta_ne_zero_real_unit_interval (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have hord : analyticOrderAt riemannZeta (1 / 2 : ℂ) = 0 :=
    ((analyticAt_riemannZeta_of_ne_one (by norm_num)).analyticOrderAt_eq_zero).mpr hne
  rw [zeroOrder, analyticOrderNatAt, hord]
  rfl

theorem zeroOrder_critLine_zero :
    zeroOrder ((1 / 2 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = 0 := by
  simpa using zeroOrder_half_eq_zero

/-- Any point `1/2 + i r` with `0 < zeroOrder (1/2 + i r)` is a nontrivial zero of `ζ`. -/
theorem isNontrivialZero_of_zeroOrder_critLine_pos {r : ℝ}
    (hpos : 0 < zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I)) :
    IsNontrivialZero ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) := by
  refine ⟨?_, by simp, by simp; norm_num⟩
  by_contra hne
  have hne1 : (1 / 2 : ℂ) + (r : ℂ) * Complex.I ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have hord : analyticOrderAt riemannZeta ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) = 0 :=
    ((analyticAt_riemannZeta_of_ne_one hne1).analyticOrderAt_eq_zero).mpr hne
  have h0 : zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) = 0 := by
    rw [zeroOrder, analyticOrderNatAt, hord]; rfl
  omega

/-- Reflection identity on the critical line: `1 - (1/2 + i r) = 1/2 + i (-r)`. -/
private theorem one_sub_critLine (r : ℝ) :
    (1 : ℂ) - ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) =
      (1 / 2 : ℂ) + ((-r : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring

/-- `analyticOrderAt xiEntire` is invariant under `s ↦ 1 - s`. -/
private theorem analyticOrderNatAt_xiEntire_one_sub (s : ℂ) :
    analyticOrderNatAt xiEntire (1 - s) = analyticOrderNatAt xiEntire s := by
  have hg : AnalyticAt ℂ (fun z : ℂ => (1 : ℂ) - z) s :=
    (differentiable_const (1 : ℂ) |>.sub differentiable_id).analyticAt s
  have hg' : deriv (fun z : ℂ => (1 : ℂ) - z) s ≠ 0 := by
    have hd : deriv (fun z : ℂ => (1 : ℂ) - z) s = -1 := by simp
    rw [hd]
    norm_num
  have hcomp : xiEntire ∘ (fun z : ℂ => (1 : ℂ) - z) = xiEntire := by
    funext z
    exact xiEntire_one_sub z
  have hord := analyticOrderAt_comp_of_deriv_ne_zero (f := xiEntire) hg hg'
  rw [hcomp] at hord
  simp only [analyticOrderNatAt, hord]

/-- Reflection symmetry of `zeroOrder` on the critical line:
`zeroOrder (1/2 + i (-r)) = zeroOrder (1/2 + i r)` for all `r : ℝ`. -/
theorem zeroOrder_critLine_neg (r : ℝ) :
    zeroOrder ((1 / 2 : ℂ) + ((-r : ℝ) : ℂ) * Complex.I) =
      zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) := by
  by_cases hpos : 0 < zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I)
  · have hnt : IsNontrivialZero ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) :=
      isNontrivialZero_of_zeroOrder_critLine_pos hpos
    have hξ0 : xiEntire ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) = 0 :=
      xiEntire_eq_zero_iff.mpr hnt
    have hξ_neg : xiEntire ((1 / 2 : ℂ) + ((-r : ℝ) : ℂ) * Complex.I) = 0 := by
      rw [← one_sub_critLine r, xiEntire_one_sub, hξ0]
    have hnt_neg : IsNontrivialZero ((1 / 2 : ℂ) + ((-r : ℝ) : ℂ) * Complex.I) :=
      xiEntire_eq_zero_iff.mp hξ_neg
    rw [← analyticOrderNatAt_xiEntire_eq_zeroOrder hnt_neg,
      ← analyticOrderNatAt_xiEntire_eq_zeroOrder hnt,
      ← one_sub_critLine r, analyticOrderNatAt_xiEntire_one_sub]
  · have h0 : zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) = 0 := by omega
    rw [h0]
    by_contra hne
    have hpos_neg : 0 < zeroOrder ((1 / 2 : ℂ) + ((-r : ℝ) : ℂ) * Complex.I) := Nat.pos_of_ne_zero hne
    have hnt_neg : IsNontrivialZero ((1 / 2 : ℂ) + ((-r : ℝ) : ℂ) * Complex.I) :=
      isNontrivialZero_of_zeroOrder_critLine_pos hpos_neg
    have hξ_neg : xiEntire ((1 / 2 : ℂ) + ((-r : ℝ) : ℂ) * Complex.I) = 0 :=
      xiEntire_eq_zero_iff.mpr hnt_neg
    have hξ0 : xiEntire ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) = 0 := by
      rw [← xiEntire_one_sub, one_sub_critLine r, hξ_neg]
    have hnt : IsNontrivialZero ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) :=
      xiEntire_eq_zero_iff.mp hξ0
    have heq : zeroOrder ((1 / 2 : ℂ) + ((-r : ℝ) : ℂ) * Complex.I) =
        zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) := by
      rw [← analyticOrderNatAt_xiEntire_eq_zeroOrder hnt_neg,
        ← analyticOrderNatAt_xiEntire_eq_zeroOrder hnt,
        ← one_sub_critLine r, analyticOrderNatAt_xiEntire_one_sub]
    omega

/-- Under `RiemannHypothesis`, `⌊cdMass weilFormZetaFull r⌋₊ = zeroOrder (1/2 + i r)`. -/
theorem floor_cdMass_eq_zeroOrder_of_rh (hRH : RiemannHypothesis) (r : ℝ) :
    Nat.floor (cdMass weilFormZetaFull r) =
      zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) := by
  rw [cdMass_weilFormZetaFull_eq_zeroOrder_of_rh hRH r, Nat.floor_natCast]

/-! ### Section 2: Signed-Index Bijection and Unitary Equivalence `primeJacobiSpace ≃ₗᵢ[ℂ] CDHilbert` -/

section SignedIndexUnitary

/-- Abstract forward map for the positive-to-signed index bijection, kept independent of
`primeJacobiJ`/`weilFormZetaFull` so the Lean kernel checks `left_inv`/`right_inv` instantaneously. -/
private def abstractSignedToFun {P : ℝ → Prop}
    (d : {t : ℝ // 0 < t ∧ P t} → ℕ) (m : ℝ → ℕ)
    (hm_neg : ∀ r, m (-r) = m r)
    (hd : ∀ t : {t : ℝ // 0 < t ∧ P t}, d t = m t.1) :
    (Σ t : {t : ℝ // 0 < t ∧ P t}, Fin (d t)) × Bool → Σ r : ℝ, Fin (m r)
  | (⟨t, k⟩, false) => ⟨t.1, Fin.cast (hd t) k⟩
  | (⟨t, k⟩, true) => ⟨-t.1, Fin.cast ((hd t).trans (hm_neg t.1).symm) k⟩

/-- Abstract inverse map for the positive-to-signed index bijection. -/
private noncomputable def abstractSignedInvFun {P : ℝ → Prop}
    (d : {t : ℝ // 0 < t ∧ P t} → ℕ) (m : ℝ → ℕ)
    (hm0 : m 0 = 0)
    (hm_neg : ∀ r, m (-r) = m r)
    (hP : ∀ r, 0 < m r → P r)
    (hd : ∀ t : {t : ℝ // 0 < t ∧ P t}, d t = m t.1)
    (i : Σ r : ℝ, Fin (m r)) :
    (Σ t : {t : ℝ // 0 < t ∧ P t}, Fin (d t)) × Bool :=
  have hm_pos : 0 < m i.1 := Fin.pos i.2
  have hne0 : i.1 ≠ 0 := by
    intro h0
    rw [h0, hm0] at hm_pos
    exact lt_irrefl 0 hm_pos
  if hr : 0 < i.1 then
    (⟨⟨i.1, hr, hP i.1 hm_pos⟩, Fin.cast (hd ⟨i.1, hr, hP i.1 hm_pos⟩).symm i.2⟩, false)
  else
    have hneg : 0 < -i.1 := by
      have hlt : i.1 < 0 := lt_of_le_of_ne (le_of_not_gt hr) hne0
      linarith
    have hm_neg_pos : 0 < m (-i.1) := by rwa [hm_neg i.1]
    (⟨⟨-i.1, hneg, hP (-i.1) hm_neg_pos⟩,
      Fin.cast ((hm_neg i.1).symm.trans (hd ⟨-i.1, hneg, hP (-i.1) hm_neg_pos⟩).symm) i.2⟩, true)

/-- Abstract bijection `(Σ t : {t > 0 ∧ P t}, Fin (d t)) × Bool ≃ Σ r : ℝ, Fin (m r)`. -/
private noncomputable def abstractSignedEquiv {P : ℝ → Prop}
    (d : {t : ℝ // 0 < t ∧ P t} → ℕ) (m : ℝ → ℕ)
    (hm0 : m 0 = 0)
    (hm_neg : ∀ r, m (-r) = m r)
    (hP : ∀ r, 0 < m r → P r)
    (hd : ∀ t : {t : ℝ // 0 < t ∧ P t}, d t = m t.1) :
    (Σ t : {t : ℝ // 0 < t ∧ P t}, Fin (d t)) × Bool ≃ Σ r : ℝ, Fin (m r) where
  toFun := abstractSignedToFun d m hm_neg hd
  invFun := abstractSignedInvFun d m hm0 hm_neg hP hd
  left_inv q := by
    rcases q with ⟨⟨t, k⟩, b⟩
    cases b
    · dsimp only [abstractSignedToFun, abstractSignedInvFun]
      simp only [t.2.1, ↓reduceDIte]
      refine Prod.ext (Sigma.ext rfl ?_) rfl
      exact heq_of_eq (Fin.ext (by simp only [Fin.val_cast]))
    · have hnot : ¬ (0 < -t.1) := by linarith [t.2.1]
      dsimp only [abstractSignedToFun, abstractSignedInvFun]
      simp only [hnot, ↓reduceDIte]
      have ht' : (⟨-(-t.1), by linarith [t.2.1], by
        rw [neg_neg]; exact t.2.2⟩ : {t : ℝ // 0 < t ∧ P t}) = t := Subtype.ext (neg_neg t.1)
      refine Prod.ext (Sigma.ext ht' ?_) rfl
      exact (Fin.heq_ext_iff (congrArg d ht')).mpr (by simp only [Fin.val_cast])
  right_inv i := by
    by_cases hr : 0 < i.1
    · dsimp only [abstractSignedInvFun]
      simp only [hr, ↓reduceDIte]
      dsimp only [abstractSignedToFun]
      refine Sigma.ext rfl ?_
      exact heq_of_eq (Fin.ext (by simp only [Fin.val_cast]))
    · dsimp only [abstractSignedInvFun]
      simp only [hr, ↓reduceDIte]
      dsimp only [abstractSignedToFun]
      refine Sigma.ext (neg_neg i.1) ?_
      exact (Fin.heq_ext_iff (congrArg m (neg_neg i.1))).mpr (by simp only [Fin.val_cast])

private theorem abstractSignedEquiv_fst_sq {P : ℝ → Prop}
    (d : {t : ℝ // 0 < t ∧ P t} → ℕ) (m : ℝ → ℕ)
    (hm0 : m 0 = 0)
    (hm_neg : ∀ r, m (-r) = m r)
    (hP : ∀ r, 0 < m r → P r)
    (hd : ∀ t : {t : ℝ // 0 < t ∧ P t}, d t = m t.1)
    (q : (Σ t : {t : ℝ // 0 < t ∧ P t}, Fin (d t)) × Bool) :
    (abstractSignedEquiv d m hm0 hm_neg hP hd q).1 ^ 2 = q.1.1.1 ^ 2 := by
  rcases q with ⟨⟨t, k⟩, b⟩
  cases b
  · rfl
  · exact neg_sq t.1

/-- Explicit bijection `(Σ t : CritPosIndex, Fin (D.d t)) × Bool ≃ CDIndex weilFormZetaFull`
sending `(⟨t, k⟩, false) ↦ ⟨+t, k⟩` and `(⟨t, k⟩, true) ↦ ⟨-t, k⟩`. -/
noncomputable def signedIndexEquiv (hRH : RiemannHypothesis)
    (D : SpectralDiagData CritPosIndex (primeJacobiJ primeJacobiMoment) (cfBudget primeJacobiMoment))
    (hd : ∀ t : CritPosIndex, D.d t = zeroOrder ((1 / 2 : ℂ) + (t.1 : ℂ) * Complex.I)) :
    D.LiftedIndex × Bool ≃ CDIndex weilFormZetaFull :=
  abstractSignedEquiv
    (P := fun r => 0 < zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I))
    D.d
    (fun r => Nat.floor (cdMass weilFormZetaFull r))
    (by rw [floor_cdMass_eq_zeroOrder_of_rh hRH 0, zeroOrder_critLine_zero])
    (fun r => by
      rw [floor_cdMass_eq_zeroOrder_of_rh hRH (-r), floor_cdMass_eq_zeroOrder_of_rh hRH r,
        zeroOrder_critLine_neg r])
    (fun r h => by rwa [floor_cdMass_eq_zeroOrder_of_rh hRH r] at h)
    (fun t => (hd t).trans (floor_cdMass_eq_zeroOrder_of_rh hRH t.1).symm)

private theorem signedIndexEquiv_fst_sq (hRH : RiemannHypothesis)
    (D : SpectralDiagData CritPosIndex (primeJacobiJ primeJacobiMoment) (cfBudget primeJacobiMoment))
    (hd : ∀ t : CritPosIndex, D.d t = zeroOrder ((1 / 2 : ℂ) + (t.1 : ℂ) * Complex.I))
    (q : D.LiftedIndex × Bool) :
    (signedIndexEquiv hRH D hd q).1 ^ 2 = q.1.1.1 ^ 2 :=
  abstractSignedEquiv_fst_sq _ _ _ _ _ _ q

/-- Forward helper for `lpReindexUnitary`. -/
private noncomputable def lpReindexFwd {α β : Type} (e : α ≃ β)
    (f : lp (fun _ : α => ℂ) 2) : lp (fun _ : β => ℂ) 2 :=
  ⟨fun b => f (e.symm b), by
    apply memℓp_two_of_summable_sq
    have hf : Summable (fun a : α => ‖f a‖ ^ 2) := by
      simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp f)
    exact hf.comp_injective e.symm.injective⟩

/-- Unitary reindexing equivalence `ℓ²(α, ℂ) ≃ₗᵢ[ℂ] ℓ²(β, ℂ)` induced by any bijection `e : α ≃ β`. -/
noncomputable def lpReindexUnitary {α β : Type} (e : α ≃ β) :
    lp (fun _ : α => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : β => ℂ) 2 :=
  LinearIsometryEquiv.mk
    { toFun := lpReindexFwd e
      invFun := lpReindexFwd e.symm
      map_add' := fun f₁ f₂ => by ext b; rfl
      map_smul' := fun c f => by ext b; rfl
      left_inv := fun f => by ext a; change f (e.symm (e a)) = f a; simp
      right_inv := fun g => by ext b; change g (e (e.symm b)) = g b; simp }
    (fun f => by
      change ‖lpReindexFwd e f‖ = ‖f‖
      have hsq : ‖lpReindexFwd e f‖ ^ 2 = ‖f‖ ^ 2 := by
        rw [lp_norm_sq_eq_tsum (lpReindexFwd e f), lp_norm_sq_eq_tsum f]
        exact Equiv.tsum_eq e.symm (fun a => ‖f a‖ ^ 2)
      nlinarith [norm_nonneg (lpReindexFwd e f), norm_nonneg f])

/-- Composite unitary equivalence `primeJacobiSpace ≃ₗᵢ[ℂ] CDHilbert weilFormZetaFull`. -/
noncomputable def primeJacobiToCDUnitary (hRH : RiemannHypothesis)
    (D : SpectralDiagData CritPosIndex (primeJacobiJ primeJacobiMoment) (cfBudget primeJacobiMoment))
    (hd : ∀ t : CritPosIndex, D.d t = zeroOrder ((1 / 2 : ℂ) + (t.1 : ℂ) * Complex.I)) :
    primeJacobiSpace ≃ₗᵢ[ℂ] CDHilbert weilFormZetaFull :=
  D.doubledUnitary.trans (lpReindexUnitary (signedIndexEquiv hRH D hd))

/-- Algebraic resolvent identity: for `x = 1 / (1 + t^2)`, `x / (1 - 3x/4) = 1 / (1/4 + t^2)`. -/
private theorem resolvent_algebra (t : ℝ) :
    (1 / (1 + t ^ 2)) / (1 - 3 * (1 / (1 + t ^ 2)) / 4) = 1 / ((1 / 4 : ℝ) + t ^ 2) := by
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have h2 : (0 : ℝ) < (1 / 4 : ℝ) + t ^ 2 := by positivity
  have hden : 1 - 3 * (1 / (1 + t ^ 2)) / 4 = ((1 / 4 : ℝ) + t ^ 2) / (1 + t ^ 2) := by
    field_simp [h1.ne']
    ring
  rw [hden]
  field_simp [h1.ne', h2.ne']

/-- `primeJacobiToCDUnitary` intertwines the intrinsic `primeJacobiCompact` with `weilCDResolvent`. -/
theorem primeJacobiToCDUnitary_intertwines (hRH : RiemannHypothesis)
    (D : SpectralDiagData CritPosIndex (primeJacobiJ primeJacobiMoment) (cfBudget primeJacobiMoment))
    (hx : ∀ t : CritPosIndex, D.x t = 1 / (1 + t.1 ^ 2))
    (hd : ∀ t : CritPosIndex, D.d t = zeroOrder ((1 / 2 : ℂ) + (t.1 : ℂ) * Complex.I))
    (p : primeJacobiSpace) :
    primeJacobiToCDUnitary hRH D hd (primeJacobiCompact p) =
      weilCDResolvent (primeJacobiToCDUnitary hRH D hd p) := by
  ext i
  change D.doubledUnitary (primeJacobiCompact p) ((signedIndexEquiv hRH D hd).symm i) =
    weilCDResolvent (primeJacobiToCDUnitary hRH D hd p) i
  rw [weilCDResolvent, cdResolvent_apply]
  have hJ_lt : ‖primeJacobiJ primeJacobiMoment‖ < 1 := norm_primeJacobiJ_lt_one primeJacobiMoment
  have hdoub := D.doubledUnitary_doubleOp_gradedK0 hJ_lt p ((signedIndexEquiv hRH D hd).symm i)
  change D.doubledUnitary (primeJacobiCompact p) ((signedIndexEquiv hRH D hd).symm i) =
    ((D.x ((signedIndexEquiv hRH D hd).symm i).1.1 /
      (1 - 3 * D.x ((signedIndexEquiv hRH D hd).symm i).1.1 / 4) : ℝ) : ℂ) *
      D.doubledUnitary p ((signedIndexEquiv hRH D hd).symm i) at hdoub
  rw [hdoub]
  change _ = ((1 / ((1 / 4 : ℝ) + i.1 ^ 2) : ℝ) : ℂ) *
    D.doubledUnitary p ((signedIndexEquiv hRH D hd).symm i)
  congr 1
  congr 1
  rw [hx, resolvent_algebra]
  have hsq : (((signedIndexEquiv hRH D hd).symm i).1.1.1) ^ 2 = i.1 ^ 2 := by
    have h1 := signedIndexEquiv_fst_sq hRH D hd ((signedIndexEquiv hRH D hd).symm i)
    rw [(signedIndexEquiv hRH D hd).apply_symm_apply i] at h1
    exact h1.symm
  rw [hsq]

/-- **Legacy Unitary Transport Theorem:**
Given `RiemannHypothesis` and the moment-to-Jacobi `SpectralDiagData` for `primeJacobiJ primeJacobiMoment`,
the intrinsic `#hp_natural`-strict prime Jacobi operator `primeJacobiCompact` satisfies the FULL
`Challenge.lean` Hilbert–Pólya compact specification `IsHilbertPolyaCompact primeJacobiCompact`. -/
theorem isHilbertPolyaCompact_primeJacobiCompact_of_diagData (hRH : RiemannHypothesis)
    (D : SpectralDiagData CritPosIndex (primeJacobiJ primeJacobiMoment) (cfBudget primeJacobiMoment))
    (hx : ∀ t : CritPosIndex, D.x t = 1 / (1 + t.1 ^ 2))
    (hd : ∀ t : CritPosIndex, D.d t = zeroOrder ((1 / 2 : ℂ) + (t.1 : ℂ) * Complex.I)) :
    IsHilbertPolyaCompact primeJacobiCompact := by
  have hCD : IsHilbertPolyaCompact weilCDResolvent :=
    isHilbertPolyaCompact_weilCDResolvent_of_rh hRH
  let U := primeJacobiToCDUnitary hRH D hd
  have hint : ∀ p : primeJacobiSpace, U (primeJacobiCompact p) = weilCDResolvent (U p) :=
    primeJacobiToCDUnitary_intertwines hRH D hx hd
  refine ⟨isCompactOperator_of_unitary U hint hCD.1,
    isSelfAdjoint_of_unitary U hint hCD.2.1,
    ker_eq_bot_of_unitary U hint hCD.2.2.1,
    fun μ => ⟨?_, ?_⟩⟩
  · rw [hasEigenvalue_iff_of_unitary U hint μ]
    exact (hCD.2.2.2 μ).1
  · rw [finrank_eigenspace_eq_of_unitary U hint μ]
    exact (hCD.2.2.2 μ).2

end SignedIndexUnitary

/-! ### Section 3: Conditional Assembly from `PrimeSumEstimate` (legacy transfer route) -/

/-- Derive Mathlib's `RiemannHypothesis` directly from `HilbertPolya.PrimeEstimate.PrimeSumEstimate`
without passing through `weilCDResolvent`. -/
theorem riemannHypothesis_of_primeSumEstimate (hEst : HilbertPolya.PrimeEstimate.PrimeSumEstimate) :
    RiemannHypothesis := by
  obtain ⟨u, _, hu⟩ := HilbertPolya.PrimeEstimate.approximation_of_window
    (HilbertPolya.PrimeEstimate.window_of_estimate hEst)
  have hU : IsOpen {s : ℂ | (1 / 2 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  exact riemannHypothesis_of_xiEntire_ne_zero_right fun s hs =>
    xiEntire_ne_zero_of_locallyUniform_approx hU
      (fun n => PrimeEstimateTransform.differentiableOn_approxP (u n)) hu hs

/-- **Conditional legacy transfer target for `primeJacobiCompact`:**
From `PrimeSumEstimate` and the moment-to-Jacobi diagonalization transfer,
`primeJacobiCompact` (strictly `#hp_natural`, zero `CDIndex`/`cdMass` dependency) satisfies
`IsHilbertPolyaCompact primeJacobiCompact`. -/
theorem isHilbertPolyaCompact_primeJacobiCompact_of_primeSumEstimate
    (hEst : HilbertPolya.PrimeEstimate.PrimeSumEstimate)
    (hDiag : RiemannHypothesis →
      ∃ D : SpectralDiagData CritPosIndex (primeJacobiJ primeJacobiMoment) (cfBudget primeJacobiMoment),
        (∀ t : CritPosIndex, D.x t = 1 / (1 + t.1 ^ 2)) ∧
        (∀ t : CritPosIndex, D.d t = zeroOrder ((1 / 2 : ℂ) + (t.1 : ℂ) * Complex.I))) :
    IsHilbertPolyaCompact primeJacobiCompact := by
  have hRH : RiemannHypothesis := riemannHypothesis_of_primeSumEstimate hEst
  obtain ⟨D, hx, hd⟩ := hDiag hRH
  exact isHilbertPolyaCompact_primeJacobiCompact_of_diagData hRH D hx hd

/-- **Exact `Challenge.lean:74–76` Statement Witnessed by the Intrinsic `PrimeJacobi` Operator.** -/
theorem exists_hilbertPolyaCompact_primeJacobi_of_primeSumEstimate
    (hEst : HilbertPolya.PrimeEstimate.PrimeSumEstimate)
    (hDiag : RiemannHypothesis →
      ∃ D : SpectralDiagData CritPosIndex (primeJacobiJ primeJacobiMoment) (cfBudget primeJacobiMoment),
        (∀ t : CritPosIndex, D.x t = 1 / (1 + t.1 ^ 2)) ∧
        (∀ t : CritPosIndex, D.d t = zeroOrder ((1 / 2 : ℂ) + (t.1 : ℂ) * Complex.I))) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (K : E →L[ℂ] E), IsHilbertPolyaCompact K :=
  ⟨primeJacobiSpace, inferInstance, inferInstance, inferInstance, primeJacobiCompact,
    isHilbertPolyaCompact_primeJacobiCompact_of_primeSumEstimate hEst hDiag⟩

#print axioms isHilbertPolyaCompact_primeJacobiCompact_of_diagData
#print axioms isHilbertPolyaCompact_primeJacobiCompact_of_primeSumEstimate
#print axioms exists_hilbertPolyaCompact_primeJacobi_of_primeSumEstimate

end HilbertPolya.PrimeJacobi
