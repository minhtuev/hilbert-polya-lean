import HilbertPolya.DirectSpectrum.Pair
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# `HilbertPolya.DirectSpectrum.Shifts`

Unconditional compact shifted resolvents `(H - z I)^{-1}` off the discrete spectrum for arbitrary real moment sequences.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped InnerProductSpace
open ContinuousLinearMap

namespace HilbertPolya.DirectSpectrum.Raw
open PrimeJacobi

section General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def Point (H : E →ₗ.[ℂ] E) (z : ℂ) : Prop :=
  ∃ x : H.domain, x ≠ 0 ∧ H x = z • (x : E)

def Shift (H : E →ₗ.[ℂ] E) (z : ℂ) (S : E →L[ℂ] E) : Prop :=
  (∀ x : H.domain, S (H x - z • (x : E)) = (x : E)) ∧
  ∀ y : E, ∃ x : H.domain, (x : E) = S y ∧ H x - z • (x : E) = y

def Vectors (H : E →ₗ.[ℂ] E) : Set E :=
  {v : E | ∃ (x : H.domain) (z : ℂ), (x : E) = v ∧ v ≠ 0 ∧ H x = z • v}

structure InverseGraph (H : E →ₗ.[ℂ] E) (R : E →L[ℂ] E) : Prop where
  right : ∀ y : E, ∃ x : H.domain, (x : E) = R y ∧ H x = y
  left : ∀ x : H.domain, R (H x) = (x : E)

namespace InverseGraph
variable {H : E →ₗ.[ℂ] E} {R : E →L[ℂ] E}

theorem inj (g : InverseGraph H R) : Function.Injective R := by
  intro x y he
  obtain ⟨a,ha,ha'⟩ := g.right x
  obtain ⟨b,hb,hb'⟩ := g.right y
  have hab : a = b := Subtype.ext (ha.trans (he.trans hb.symm))
  exact ha'.symm.trans ((congrArg (fun t : H.domain => H t) hab).trans hb')

lemma lift (g : InverseGraph H R) (z : ℂ) (v : E) (hv : z • R v = v) :
    ∃ x : H.domain, (x : E) = v ∧ H x = z • v := by
  obtain ⟨x,hx,he⟩ := g.right (z • v)
  rw [map_smul,hv] at hx
  exact ⟨x,hx,he⟩

lemma fixed (g : InverseGraph H R) (z : ℂ) (x : H.domain) :
    H x = z • (x : E) ↔
      (x : E) ∈ Module.End.eigenspace ((z • R : E →L[ℂ] E) : Module.End ℂ E) 1 := by
  rw [Module.End.mem_eigenspace_iff,one_smul]
  change H x = z • (x : E) ↔ z • R (x : E) = (x : E)
  constructor
  · intro he
    have hh := g.left x
    rw [he,map_smul] at hh
    exact hh
  · intro he
    apply g.inj
    rw [g.left,map_smul,he]

theorem point (g : InverseGraph H R) (z : ℂ) :
    Point H z ↔ Module.End.HasEigenvalue ((z • R : E →L[ℂ] E) : Module.End ℂ E) 1 := by
  constructor
  · rintro ⟨x,hx,he⟩
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := (x : E))
    exact ⟨(g.fixed z x).mp he, fun hh => hx (Subtype.ext hh)⟩
  · intro hh
    obtain ⟨v,hv,hne⟩ := hh.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff,one_smul] at hv
    obtain ⟨x,hx,he⟩ := g.lift z v hv
    refine ⟨x,?_,he.trans (congrArg (fun w : E => z • w) hx.symm)⟩
    intro h0
    exact hne (hx.symm.trans (congrArg (fun y : H.domain => (y : E)) h0))

noncomputable def fibreEquiv (g : InverseGraph H R) (z : ℂ) :
    LinearMap.ker (H.toFun - z • H.domain.subtype) ≃ₗ[ℂ]
      Module.End.eigenspace ((z • R : E →L[ℂ] E) : Module.End ℂ E) 1 := by
  let A := LinearMap.ker (H.toFun - z • H.domain.subtype)
  let B := Module.End.eigenspace ((z • R : E →L[ℂ] E) : Module.End ℂ E) 1
  have he (x : H.domain) : x ∈ A ↔ (x : E) ∈ B := by
    simp only [A,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,
      Submodule.subtype_apply,sub_eq_zero]
    exact g.fixed z x
  let f : A →ₗ[ℂ] B :=
    (H.domain.subtype.comp A.subtype).codRestrict B (fun x => (he x.1).mp x.2)
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun v : B => v.1) h))
  · intro v
    have hv := v.2
    change v.1 ∈ Module.End.eigenspace ((z • R : E →L[ℂ] E) : Module.End ℂ E) 1 at hv
    rw [Module.End.mem_eigenspace_iff,one_smul] at hv
    obtain ⟨x,hx,_⟩ := g.lift z v.1 hv
    have hxB : (x : E) ∈ B := by
      rw [hx]
      exact v.2
    exact ⟨⟨x,(he x).mpr hxB⟩,Subtype.ext hx⟩

variable [CompleteSpace E]

theorem finite (g : InverseGraph H R) (hc : IsCompactOperator R) (z : ℂ) :
    FiniteDimensional ℂ (LinearMap.ker (H.toFun - z • H.domain.subtype)) := by
  have hz : IsCompactOperator (z • R : E →L[ℂ] E) := hc.smul z
  letI := ContinuousLinearMap.finite_dimensional_eigenspace hz 1 one_ne_zero
  exact (g.fibreEquiv z).symm.finiteDimensional

theorem dense (g : InverseGraph H R) (hc : IsCompactOperator R) (hs : IsSelfAdjoint R) :
    Dense ((Submodule.span ℂ (Vectors H) : Submodule ℂ E) : Set E) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  have hle : (⨆ μ : ℂ, Module.End.eigenspace (R : Module.End ℂ E) μ) ≤
      Submodule.span ℂ (Vectors H) := by
    refine iSup_le fun μ v hv => ?_
    by_cases hn : v = 0
    · rw [hn]
      exact Submodule.zero_mem _
    have he : R v = μ • v := Module.End.mem_eigenspace_iff.mp hv
    have hm : μ ≠ 0 := by
      intro h
      rw [h,zero_smul] at he
      exact hn (g.inj (he.trans (map_zero R).symm))
    have hh : μ⁻¹ • R v = v := by rw [he,inv_smul_smul₀ hm]
    obtain ⟨x,hx,hv'⟩ := g.lift μ⁻¹ v hh
    exact Submodule.subset_span (show v ∈ Vectors H from ⟨x,μ⁻¹,hx,hn,hv'⟩)
  exact bot_unique ((Submodule.orthogonal_le hle).trans
    (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs.isSymmetric).le)

theorem real (g : InverseGraph H R) (hs : IsSelfAdjoint R)
    {z : ℂ} (hp : Point H z) : starRingEnd ℂ z = z := by
  obtain ⟨x,hx,he⟩ := hp
  have hn : (x : E) ≠ 0 := fun hh => hx (Subtype.ext hh)
  have hsym := hs.isSymmetric (H x) (H x)
  change ⟪R (H x), H x⟫_ℂ = ⟪H x, R (H x)⟫_ℂ at hsym
  rw [g.left,he,inner_smul_left,inner_smul_right] at hsym
  have hn' : ⟪(x : E), (x : E)⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hn
  exact mul_right_cancel₀ hn' hsym.symm

theorem shifts (g : InverseGraph H R) (hc : IsCompactOperator R)
    (z : ℂ) (hn : ¬ Point H z) :
    ∃ S : E →L[ℂ] E, Shift H z S ∧ IsCompactOperator S := by
  have hz : IsCompactOperator (z • R : E →L[ℂ] E) := hc.smul z
  have hr : (1 : ℂ) ∈ resolventSet ℂ (z • R : E →L[ℂ] E) :=
    (hz.hasEigenvalue_or_mem_resolventSet one_ne_zero).resolve_left
      (fun he => hn ((g.point z).mpr he))
  rw [spectrum.mem_resolventSet_iff,map_one] at hr
  let T : E →L[ℂ] E := 1 - z • R
  let U := Ring.inverse T
  have hl : U * T = 1 := Ring.inverse_mul_cancel T hr
  have hu : T * U = 1 := Ring.mul_inverse_cancel T hr
  refine ⟨R.comp U, ⟨?_,?_⟩,hc.comp_clm U⟩
  · intro x
    have he : T (H x) = H x - z • (x : E) := by
      change H x - z • R (H x) = _
      rw [g.left]
    change R (U (H x - z • (x : E))) = _
    rw [← he]
    change R ((U * T) (H x)) = _
    rw [hl]
    exact g.left x
  · intro y
    obtain ⟨x,hx,hy⟩ := g.right (U y)
    refine ⟨x,hx,?_⟩
    rw [hy,hx]
    change (T * U) y = y
    exact congrArg (fun a : E →L[ℂ] E => a y) hu

theorem full (g : InverseGraph H R) (hc : IsCompactOperator R) (z : ℂ) :
    (¬ ∃ S : E →L[ℂ] E, Shift H z S) ↔ Point H z := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨S,hs,_⟩ := g.shifts hc z hn
    exact h ⟨S,hs⟩
  · rintro ⟨x,hx,hz⟩ ⟨S,hs⟩
    have he := hs.1 x
    rw [hz,sub_self,map_zero] at he
    exact hx (Subtype.ext he.symm)

theorem atI (g : InverseGraph H R) (hc : IsCompactOperator R) (hs : IsSelfAdjoint R) :
    ∃ S : E →L[ℂ] E, Shift H Complex.I S ∧ IsCompactOperator S := by
  apply g.shifts hc
  intro hp
  have he := congrArg Complex.im (g.real hs hp)
  norm_num [Complex.conj_I] at he

end InverseGraph

end General

theorem raw_graph (m : ℕ → ℝ) :
    InverseGraph (primeJacobiHamiltonianOp m) (primeJacobiBoundedInv m) := by
  obtain ⟨hr,hl⟩ := inverse_at_zero m
  refine ⟨?_,hl⟩
  intro x
  obtain ⟨hx,he⟩ := hr x
  exact ⟨⟨_,hx⟩,rfl,he⟩

/-- Every spectral point is an eigenvalue of finite multiplicity.
There is a compact two-sided resolvent at every other point. -/
theorem raw_spectrum (m : ℕ → ℝ) :
    let H := primeJacobiHamiltonianOp m
    IsSelfAdjoint H ∧ Dense (H.domain : Set (Full m)) ∧
    Dense ((Submodule.span ℂ (Vectors H) : Submodule ℂ (Full m)) : Set (Full m)) ∧
    (∀ z : ℂ, (¬ ∃ S : Full m →L[ℂ] Full m, Shift H z S) ↔ Point H z) ∧
    (∀ z : ℂ, Point H z → starRingEnd ℂ z = z) ∧
    (∀ z : ℂ, FiniteDimensional ℂ (LinearMap.ker (H.toFun - z • H.domain.subtype))) ∧
    (∀ z : ℂ, ¬ Point H z →
      ∃ S : Full m →L[ℂ] Full m, Shift H z S ∧ IsCompactOperator S) ∧
    (∃ S : Full m →L[ℂ] Full m, Shift H Complex.I S ∧ IsCompactOperator S) := by
  obtain ⟨hc,hs,_⟩ := inverse_properties m
  obtain ⟨ha,hd⟩ := hamiltonian_properties m
  have g := raw_graph m
  exact ⟨ha,hd,g.dense hc hs,g.full hc,fun _ hp => g.real hs hp,
    g.finite hc,g.shifts hc,g.atI hc hs⟩

#hp_natural HilbertPolya.DirectSpectrum.Raw.raw_graph
#hp_natural HilbertPolya.DirectSpectrum.Raw.raw_spectrum
#print axioms HilbertPolya.DirectSpectrum.Raw.InverseGraph.fibreEquiv
#print axioms HilbertPolya.DirectSpectrum.Raw.InverseGraph.shifts
#print axioms HilbertPolya.DirectSpectrum.Raw.raw_spectrum

end HilbertPolya.DirectSpectrum.Raw
