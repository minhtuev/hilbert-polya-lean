/-
Two-coordinate unitary transport of partial-operator graphs.
The result uses the guarded strip predicate and two-sided bounded inverses.
-/
import HilbertPolya.PrimeEstimate.Resolvent

/-!
# `HilbertPolya.DirectSpectrum.Graph`

Inverse-graph operator matching (`GraphMatch`) and `unbounded_transfer` helper used by the legacy transfer control.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Classical
namespace HilbertPolya.DirectSpectrum
open PrimeEstimateResolvent

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def GraphMatch (U : E ≃ₗᵢ[ℂ] F) (H : E →ₗ.[ℂ] E) (G : F →ₗ.[ℂ] F) : Prop :=
  ∀ x y : E, (x,y) ∈ H.graph ↔ (U x,U y) ∈ G.graph

namespace GraphMatch
variable {U : E ≃ₗᵢ[ℂ] F} {H : E →ₗ.[ℂ] E} {G : F →ₗ.[ℂ] F}

lemma symm (h : GraphMatch U H G) : GraphMatch U.symm G H := by
  intro x y
  simpa using (h (U.symm x) (U.symm y)).symm

lemma domains (h : GraphMatch U H G) (x : E) : x ∈ H.domain ↔ U x ∈ G.domain := by
  rw [LinearPMap.mem_domain_iff,LinearPMap.mem_domain_iff]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨U y,(h x y).mp hy⟩
  · rintro ⟨y,hy⟩
    refine ⟨U.symm y,(h x _).mpr ?_⟩
    rwa [U.apply_symm_apply]

noncomputable def dom (h : GraphMatch U H G) : H.domain ≃ₗ[ℂ] G.domain :=
  U.toLinearEquiv.ofSubmodules _ _ (by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (h.domains x).mp hx
    · intro hy
      exact ⟨U.symm y, (h.domains _).mpr (by simpa using hy), U.apply_symm_apply _⟩)

lemma dom_coe (h : GraphMatch U H G) (x : H.domain) :
    (h.dom x : F) = U (x : E) := rfl

lemma action (h : GraphMatch U H G) (x : H.domain) :
    G (h.dom x) = U (H x) :=
  G.mem_graph_snd_inj (G.mem_graph _) ((h _ _).mp (H.mem_graph x)) rfl

lemma eig (h : GraphMatch U H G) (z : ℂ) (x : H.domain) :
    G (h.dom x) = z • (h.dom x : F) ↔ H x = z • (x : E) := by
  rw [h.action,h.dom_coe,← map_smul,U.injective.eq_iff]

lemma eigen_iff (h : GraphMatch U H G) (z : ℂ) :
    (∃ x : H.domain, x ≠ 0 ∧ H x = z • (x : E)) ↔
    (∃ x : G.domain, x ≠ 0 ∧ G x = z • (x : F)) := by
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨h.dom x, by simpa using hx, (h.eig z x).mpr he⟩
  · rintro ⟨x,hx,he⟩
    exact ⟨h.symm.dom x, by simpa using hx, (h.symm.eig z x).mpr he⟩

lemma finrank (h : GraphMatch U H G) (z : ℂ) :
    Module.finrank ℂ (LinearMap.ker (H.toFun - z • H.domain.subtype)) =
    Module.finrank ℂ (LinearMap.ker (G.toFun - z • G.domain.subtype)) := by
  let A := LinearMap.ker (H.toFun - z • H.domain.subtype)
  let B := LinearMap.ker (G.toFun - z • G.domain.subtype)
  have he (x : H.domain) : h.dom x ∈ B ↔ x ∈ A := by
    simp only [A,B,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,
      Submodule.subtype_apply,sub_eq_zero]
    exact h.eig z x
  refine (h.dom.ofSubmodules A B ?_).finrank_eq
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (he x).mpr hx
  · intro hy
    obtain ⟨x,rfl⟩ := h.dom.surjective y
    exact ⟨x,(he x).mp hy,rfl⟩

def eigSet (H : E →ₗ.[ℂ] E) : Set E :=
  {v : E | ∃ (x : H.domain) (z : ℂ), (x : E) = v ∧ v ≠ 0 ∧ H x = z • v}

lemma map_span (h : GraphMatch U H G) :
    Submodule.span ℂ (eigSet H) ≤
      (Submodule.span ℂ (eigSet G)).comap U.toLinearEquiv.toLinearMap := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x,z,rfl,hne,he⟩
  exact Submodule.subset_span ⟨h.dom x,z,rfl, by simpa using hne,(h.eig z x).mpr he⟩

lemma dense (h : GraphMatch U H G)
    (hd : Dense ((Submodule.span ℂ (eigSet G) : Submodule ℂ F) : Set F)) :
    Dense ((Submodule.span ℂ (eigSet H) : Submodule ℂ E) : Set E) := by
  refine (U.symm.surjective.denseRange.dense_image U.symm.continuous hd).mono ?_
  rintro _ ⟨x,hx,rfl⟩
  exact h.symm.map_span hx

noncomputable def liftInv (U : E ≃ₗᵢ[ℂ] F) (R : F →L[ℂ] F) : E →L[ℂ] E :=
  U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (R.comp U.toContinuousLinearEquiv.toContinuousLinearMap)

lemma unit_lift (U : E ≃ₗᵢ[ℂ] F) (R : F →L[ℂ] F) (v : E) :
    U (liftInv U R v) = R (U v) := U.apply_symm_apply _

theorem shift (h : GraphMatch U H G) {z : ℂ} {R : F →L[ℂ] F}
    (hr : ShiftInverse G z R) : ShiftInverse H z (liftInv U R) := by
  constructor
  · intro x
    apply U.injective
    rw [unit_lift, map_sub, map_smul, ← h.action, ← h.dom_coe]
    exact hr.1 (h.dom x)
  · intro y
    obtain ⟨w,hw,hg⟩ := hr.2 (U y)
    obtain ⟨x,rfl⟩ := h.dom.surjective w
    refine ⟨x, U.injective ?_, U.injective ?_⟩
    · rw [unit_lift]; exact hw
    · rw [map_sub,map_smul,← h.action,← h.dom_coe]; exact hg

theorem full (h : GraphMatch U H G) (z : ℂ) :
    z ∈ fullSpectrum H ↔ z ∈ fullSpectrum G := by
  apply not_congr
  constructor
  · rintro ⟨R,hr⟩
    exact ⟨_,h.symm.shift hr⟩
  · rintro ⟨R,hr⟩
    exact ⟨_,h.shift hr⟩

theorem compact_shift (h : GraphMatch U H G) {z : ℂ}
    (hr : ∃ R : F →L[ℂ] F, ShiftInverse G z R ∧ IsCompactOperator R) :
    ∃ S : E →L[ℂ] E, ShiftInverse H z S ∧ IsCompactOperator S := by
  obtain ⟨R,hr,hm⟩ := hr
  exact ⟨_,h.shift hr, (hm.comp_clm U.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap⟩

variable [CompleteSpace E] [CompleteSpace F]
theorem strip (h : GraphMatch U H G) (hs : IsSelfAdjoint H)
    (hg : IsHilbertPolyaUnboundedStrip G) : IsHilbertPolyaUnboundedStrip H :=
  ⟨hs,fun z => (h.eigen_iff z).trans (hg.2.1 z),
    fun z => (h.finrank z).trans (hg.2.2.1 z), h.dense hg.2.2.2⟩

end GraphMatch

variable [CompleteSpace E]
theorem unbounded_transfer {H : E →ₗ.[ℂ] E}
    {U : E ≃ₗᵢ[ℂ] CDHilbert weilFormZetaFull}
    (hu : GraphMatch U H weilCDHamiltonian) (hs : IsSelfAdjoint H)
    (hr : RiemannHypothesis) :
    IsHilbertPolyaUnboundedStrip H ∧
    (∀ z, z ∈ fullSpectrum H ↔ IsNontrivialZero (1/2 + z * Complex.I)) ∧
    (∀ z, z ∉ fullSpectrum H →
      ∃ R : E →L[ℂ] E, ShiftInverse H z R ∧ IsCompactOperator R) ∧
    (∃ R : E →L[ℂ] E, ShiftInverse H Complex.I R ∧ IsCompactOperator R) := by
  have hg := isHilbertPolyaUnboundedStrip_weilCDHamiltonian_of_rh hr
  exact ⟨hu.strip hs hg,fun z => (hu.full z).trans (full_iff_zero hg z),
    fun z hz => hu.compact_shift (compact_inverse_off_spectrum z (mt (hu.full z).mpr hz)),
    hu.compact_shift compact_inverse_I⟩

#print axioms GraphMatch.strip
#print axioms GraphMatch.full
#print axioms unbounded_transfer

end HilbertPolya.DirectSpectrum
