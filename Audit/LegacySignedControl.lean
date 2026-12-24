import Audit.LegacyCompactControl
import HilbertPolya.DirectSpectrum.Graph
import HilbertPolya.DirectSpectrum.Root
import HilbertPolya.PrimeJacobi.Hamiltonian

/-!
# `Audit.LegacySignedControl`

Legacy transfer-route signed spectral proof (retained solely as a positive detection control for route-separation audits).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped Classical InnerProductSpace
namespace HilbertPolya.DirectSpectrum
open PrimeJacobi PrimeEstimateResolvent

abbrev HalfGraded := GradedSpace (primeJacobiJ primeJacobiMoment) (primeJacobiB primeJacobiMoment)
noncomputable def Y0 := gradedY (primeJacobiJ primeJacobiMoment) (primeJacobiB primeJacobiMoment)
noncomputable def R0 := primeJacobiBoundedInv primeJacobiMoment
abbrev Labels := CDIndex weilFormZetaFull

variable (h : PrimeEstimate.PrimeSumEstimate)

noncomputable def switchIndex :
    (dataOfEstimate h).LiftedIndex × Bool ≃ Labels :=
  signedIndexEquiv (rh_of_estimate h) (dataOfEstimate h) (fun _ => rfl)

noncomputable def signedU : primeJacobiSpace ≃ₗᵢ[ℂ] CDHilbert weilFormZetaFull :=
  (sumDiffUnitary HalfGraded).trans
    (primeJacobiToCDUnitary (rh_of_estimate h) (dataOfEstimate h) (fun _ => rfl))

lemma signed_apply (p : primeJacobiSpace) (q : (dataOfEstimate h).LiftedIndex × Bool) :
    signedU h p (switchIndex h q) =
      (dataOfEstimate h).doubledUnitary (sumDiffUnitary HalfGraded p) q := by
  change (dataOfEstimate h).doubledUnitary (sumDiffUnitary HalfGraded p)
    ((switchIndex h).symm (switchIndex h q)) = _
  rw [Equiv.symm_apply_apply]

lemma half_result :
    IsSelfAdjoint Y0 ∧ ∀ (f : HalfGraded) (i : (dataOfEstimate h).LiftedIndex),
      (dataOfEstimate h).gradeUnitary (Y0 f) i =
      ((1 / i.1.val : ℝ) : ℂ) * (dataOfEstimate h).gradeUnitary f i := by
  let D := dataOfEstimate h
  apply root_of_ratio D.gradeUnitary (gradedX (primeJacobiJ primeJacobiMoment) (primeJacobiB primeJacobiMoment))
    (fun i => i.1.val) (fun i => i.1.property.1) D.hc_lt
  · intro i
    have he : 1 ≤ (D.d i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (D.hd_pos i.1)
    exact (le_mul_of_one_le_left (D.hx_pos i.1).le he).trans (D.dx_le_c i.1)
  · exact isUnit_one_sub_gradedX (norm_primeJacobiJ_lt_one _)
  · exact D.gradeUnitary_gradedX

include h in
lemma label_ne (i : Labels) : i.1 ≠ 0 := by
  obtain ⟨⟨⟨q,k⟩,b⟩,rfl⟩ := (switchIndex h).surjective i
  cases b
  · exact q.property.1.ne'
  · exact neg_ne_zero.mpr q.property.1.ne'

lemma signed_R (p : primeJacobiSpace) (i : Labels) :
    signedU h (R0 p) i = ((1/i.1 : ℝ) : ℂ) * signedU h p i := by
  obtain ⟨⟨⟨q,k⟩,b⟩,rfl⟩ := (switchIndex h).surjective i
  rw [signed_apply,signed_apply]
  cases b
  · change (dataOfEstimate h).gradeUnitary
      (sumDiffUnitary HalfGraded (swapOp Y0 p)).fst ⟨q,k⟩ =
      ((1/q.val : ℝ) : ℂ) *
        (dataOfEstimate h).gradeUnitary (sumDiffUnitary HalfGraded p).fst ⟨q,k⟩
    rw [sumDiffUnitary_swapOp_fst,(half_result h).2]
  · change (dataOfEstimate h).gradeUnitary
      (sumDiffUnitary HalfGraded (swapOp Y0 p)).snd ⟨q,k⟩ =
      ((1/ -q.val : ℝ) : ℂ) *
        (dataOfEstimate h).gradeUnitary (sumDiffUnitary HalfGraded p).snd ⟨q,k⟩
    rw [sumDiffUnitary_swapOp_snd]
    have hn := congrArg
      (fun z : lp (fun _ : (dataOfEstimate h).LiftedIndex => ℂ) 2 => z ⟨q,k⟩)
      (map_neg (dataOfEstimate h).gradeUnitary (Y0 (sumDiffUnitary HalfGraded p).snd))
    refine hn.trans ?_
    change -((dataOfEstimate h).gradeUnitary
      (Y0 (sumDiffUnitary HalfGraded p).snd) ⟨q,k⟩) = _
    rw [(half_result h).2,div_neg,Complex.ofReal_neg,neg_mul]

lemma signed_K (p : primeJacobiSpace) (i : Labels) :
    signedU h (primeJacobiCompact p) i =
      ((1/(1/4+i.1^2) : ℝ) : ℂ) * signedU h p i := by
  have he : sumDiffUnitary HalfGraded (primeJacobiCompact p) =
      primeJacobiCompact (sumDiffUnitary HalfGraded p) := sumDiffUnitary_doubleOp _ _
  have hd : signedU h (primeJacobiCompact p) = weilCDResolvent (signedU h p) := by
    unfold signedU
    rw [LinearIsometryEquiv.trans_apply,he]
    exact primeJacobiToCDUnitary_intertwines (rh_of_estimate h) (dataOfEstimate h)
      (fun _ => rfl) (fun _ => rfl) _
  rw [hd,weilCDResolvent,cdResolvent_apply]

include h in
theorem R0_ker : LinearMap.ker (R0 : primeJacobiSpace →ₗ[ℂ] primeJacobiSpace) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro x hx
  change R0 x = 0 at hx
  apply (signedU h).injective
  rw [map_zero]
  apply lp.ext
  funext i
  have he := signed_R h x i
  rw [hx,map_zero,lp.coeFn_zero,Pi.zero_apply] at he
  exact (mul_eq_zero.mp he.symm).resolve_left
    (Complex.ofReal_ne_zero.mpr (one_div_ne_zero (label_ne h i)))

include h in
lemma graph_iff (p v : primeJacobiSpace) :
    (p,v) ∈ primeJacobiHamiltonian.graph ↔ p = R0 v := by
  have hk := R0_ker h
  change (p,v) ∈ ((R0 : primeJacobiSpace →ₗ[ℂ] primeJacobiSpace).toPMap ⊤).inverse.graph ↔ _
  rw [LinearPMap.inverse_graph (toPMap_top_ker_eq_bot hk)]
  constructor
  · rintro ⟨w,hw,he⟩
    obtain ⟨u,rfl⟩ := (LinearPMap.mem_graph_iff' _).mp hw
    change (R0 u.val,u.val) = (p,v) at he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    rw [← h₁,← h₂]
  · rintro rfl
    let f := (R0 : primeJacobiSpace →ₗ[ℂ] primeJacobiSpace).toPMap ⊤
    exact ⟨_,f.mem_graph ⟨v,trivial⟩,rfl⟩

lemma cd_graph_iff (p v : CDHilbert weilFormZetaFull) :
    (p,v) ∈ weilCDHamiltonian.graph ↔ ∀ i : Labels, (i.1 : ℂ)*p i = v i := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨u,hu,he⟩
    change (u : CDHilbert weilFormZetaFull) = p at hu
    change weilCDHamiltonian u = v at he
    subst p; subst v
    exact fun _ => rfl
  · intro he
    have hp : p ∈ weilCDHamiltonian.domain := by
      change Memℓp (fun i : Labels => (i.1 : ℂ)*p i) 2
      rw [show (fun i : Labels => (i.1 : ℂ)*p i) = ⇑v from funext he]
      exact lp.memℓp v
    exact ⟨⟨p,hp⟩,rfl,lp.ext (funext he)⟩

theorem graph_signed : GraphMatch (signedU h) primeJacobiHamiltonian weilCDHamiltonian := by
  intro p v
  rw [graph_iff h,cd_graph_iff]
  constructor
  · rintro rfl i
    rw [signed_R,Complex.ofReal_div,Complex.ofReal_one,one_div,
      ← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (label_ne h i)),one_mul]
  · intro he
    apply (signedU h).injective
    apply lp.ext
    funext i
    rw [signed_R,Complex.ofReal_div,Complex.ofReal_one,one_div,
      ← he i,← mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (label_ne h i)),one_mul]

include h in
theorem factors :
    (1 + ((1/4 : ℝ) : ℂ) • (R0.comp R0)).comp primeJacobiCompact = R0.comp R0 ∧
    primeJacobiCompact.comp (1 + ((1/4 : ℝ) : ℂ) • (R0.comp R0)) = R0.comp R0 := by
  constructor <;> apply ContinuousLinearMap.ext <;> intro p <;>
    apply (signedU h).injective <;> apply lp.ext <;> funext i
  all_goals
    have hi := Complex.ofReal_ne_zero.mpr (label_ne h i)
    have hc : (1:ℂ)/4 + (i.1 : ℂ)^2 ≠ 0 := by
      have he : ((1/4+i.1^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      push_cast at he
      exact he
    simp only [ContinuousLinearMap.comp_apply,add_apply,one_apply_eq_self,smul_apply,
      signed_K,signed_R,map_add,map_smul,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,
      Pi.smul_apply,smul_eq_mul]
    push_cast
    generalize (1 : ℂ) / 4 = a at hc ⊢
    field_simp [hi,hc]
    <;> ring

include h in
theorem H_self : IsSelfAdjoint primeJacobiHamiltonian :=
  isSelfAdjoint_inverse_of_selfAdjoint_injective
    (show IsSelfAdjoint R0 from swapOp_isSelfAdjoint (half_result h).1) (R0_ker h)

/-- Both resolvent identities, including the two domain memberships needed
for applying H twice on the right inverse. -/
def ResolventPair {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : E →ₗ.[ℂ] E) (K : E →L[ℂ] E) : Prop :=
  (∀ x : E, ∃ (hx1 : K x ∈ H.domain) (hx2 : H ⟨K x,hx1⟩ ∈ H.domain),
    H ⟨H ⟨K x,hx1⟩,hx2⟩ + ((1/4 : ℝ) : ℂ) • K x = x) ∧
  (∀ (x : H.domain) (hx2 : H x ∈ H.domain),
    K (H ⟨H x,hx2⟩ + ((1/4 : ℝ) : ℂ) • (x : E)) = (x : E))

include h in
theorem resolvent_pair : ResolventPair primeJacobiHamiltonian primeJacobiCompact :=
  ⟨inverse_comp_right (R0_ker h) (factors h).1,
    inverse_comp_left (R0_ker h) (factors h).2⟩

include h in
theorem both_forms :
    IsHilbertPolyaCompact primeJacobiCompact ∧
    ResolventPair primeJacobiHamiltonian primeJacobiCompact ∧
    IsHilbertPolyaUnboundedStrip primeJacobiHamiltonian ∧
    (∀ z, z ∈ fullSpectrum primeJacobiHamiltonian ↔ IsNontrivialZero (1/2 + z * Complex.I)) ∧
    (∀ z, z ∉ fullSpectrum primeJacobiHamiltonian →
      ∃ R : primeJacobiSpace →L[ℂ] primeJacobiSpace,
        ShiftInverse primeJacobiHamiltonian z R ∧ IsCompactOperator R) ∧
    (∃ R : primeJacobiSpace →L[ℂ] primeJacobiSpace,
      ShiftInverse primeJacobiHamiltonian Complex.I R ∧ IsCompactOperator R) :=
  ⟨compact_statement h,resolvent_pair h,
    unbounded_transfer (graph_signed h) (H_self h) (rh_of_estimate h)⟩

#hp_natural HilbertPolya.PrimeJacobi.primeJacobiHamiltonian
#print axioms graph_signed
#print axioms both_forms

end HilbertPolya.DirectSpectrum
