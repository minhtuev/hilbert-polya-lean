import HilbertPolya.PrimeJacobi.Hamiltonian
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# `HilbertPolya.DirectSpectrum.Sign`

Unconditional compactness, self-adjointness, and sign structure of the commutator pinching `B` and threshold operators `D_j`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap

namespace HilbertPolya.DirectSpectrum.Raw
open PrimeJacobi

section Average

variable {J C B : HalfLine →L[ℂ] HalfLine}

theorem compact_of_limit (hJ : IsCompactOperator J) (hC : IsCompactOperator C)
    (hB : IsCommutatorLimit J C B) : IsCompactOperator B := by
  let S := {T : HalfLine →L[ℂ] HalfLine | ∃ Y : HalfLine →L[ℂ] HalfLine,
    T = J.comp Y - Y.comp J}
  let K := {T : HalfLine →L[ℂ] HalfLine | IsCompactOperator T}
  have hclosed : IsClosed K := isClosed_setOfPred_isCompactOperator
  have hs : S ⊆ K := by
    rintro T ⟨Y, rfl⟩
    exact (hJ.comp_clm Y).sub (hJ.clm_comp Y)
  have hdiff : IsCompactOperator (C - B) :=
    (closure_minimal hs hclosed) hB.2
  have hc : IsCompactOperator (C - (C - B)) := hC.sub hdiff
  rwa [sub_sub_cancel] at hc

theorem star_limit (hJ : IsSelfAdjoint J) (hC : IsSelfAdjoint C)
    (hB : IsCommutatorLimit J C B) : IsCommutatorLimit J C (star B) := by
  let S := {T : HalfLine →L[ℂ] HalfLine | ∃ Y : HalfLine →L[ℂ] HalfLine,
    T = J.comp Y - Y.comp J}
  have hsub (V W : HalfLine →L[ℂ] HalfLine) :
      star (V - W) = star V - star W := by
    change adjoint (V - W) = adjoint V - adjoint W
    exact map_sub (adjoint (𝕜 := ℂ) (E := HalfLine) (F := HalfLine)) V W
  have hcont : Continuous (star : (HalfLine →L[ℂ] HalfLine) → (HalfLine →L[ℂ] HalfLine)) :=
    (adjoint (𝕜 := ℂ) (E := HalfLine) (F := HalfLine)).continuous
  have hmaps : Set.MapsTo star S S := by
    rintro T ⟨Y, rfl⟩
    refine ⟨-star Y, ?_⟩
    change star (J * Y - Y * J) = J * (-star Y) - (-star Y) * J
    rw [hsub, star_mul, star_mul, hJ.star_eq]
    apply ContinuousLinearMap.ext
    intro x
    change (star Y) (J x) - J ((star Y) x) =
      J (-((star Y) x)) - (-((star Y) (J x)))
    rw [map_neg J]
    exact (neg_sub_neg (J ((star Y) x)) ((star Y) (J x))).symm
  constructor
  · have hm : J * B = B * J := hB.1
    have h := congrArg star hm
    rw [star_mul, star_mul, hJ.star_eq] at h
    exact h.symm
  · have h : star (C - B) ∈ closure S := hmaps.closure hcont hB.2
    rw [hsub, hC.star_eq] at h
    exact h

theorem average (hcJ : IsCompactOperator J) (hsJ : IsSelfAdjoint J)
    (hcC : IsCompactOperator C) (hsC : IsSelfAdjoint C) :
    IsCompactOperator (commutatorAvg J C) ∧ IsSelfAdjoint (commutatorAvg J C) := by
  classical
  by_cases he : ∃! T, IsCommutatorLimit J C T
  · obtain ⟨T,hT,hu⟩ := he
    rw [commutatorAvg_eq_of_unique hT hu]
    exact ⟨compact_of_limit hcJ hcC hT, hu _ (star_limit hsJ hsC hT)⟩
  · simp only [commutatorAvg, he, ↓reduceDIte]
    refine ⟨isCompactOperator_zero, ?_⟩
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    exact map_zero (adjoint (𝕜 := ℂ) (E := HalfLine) (F := HalfLine))

theorem seed_self (m : ℕ → ℝ) : IsSelfAdjoint (primeJacobiSeedOp m) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro v w
  change ⟪primeJacobiSeedOp m v, w⟫_ℂ = ⟪v, primeJacobiSeedOp m w⟫_ℂ
  rw [primeJacobiSeedOp_apply, primeJacobiSeedOp_apply, inner_smul_left, inner_smul_right]
  simp [stdBasis, lp.inner_single_left, lp.inner_single_right, RCLike.inner_apply, map_mul]
  <;> ring

theorem seed_compact (m : ℕ → ℝ) : IsCompactOperator (primeJacobiSeedOp m) := by
  have h : IsCompactOperator (PrimeJacobi.coordCLM 0) :=
    isCompactOperator_of_locallyCompactSpace_dom (PrimeJacobi.coordCLM 0)
  exact (h.clm_comp (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 0)).smul
    ((cfBudget m : ℝ) : ℂ)

theorem average_raw (m : ℕ → ℝ) :
    IsCompactOperator (primeJacobiB m) ∧ IsSelfAdjoint (primeJacobiB m) :=
  average (primeJacobiJ_isCompactOperator m) (primeJacobiJ_isSelfAdjoint m) (seed_compact m) (seed_self m)

end Average

section Cut

private theorem positive_of_exclusion {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E}
    (hc : IsCompactOperator T) (hs : IsSelfAdjoint T)
    (hx : ∀ μ : ℝ, μ < 0 → ∀ x : E, T x = (μ : ℂ) • x → x = 0) :
    T.IsPositive := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mp
  rw [nonneg_iff_isSelfAdjoint_and_quasispectrumRestricts, QuasispectrumRestricts.nnreal_iff]
  refine ⟨hs, ?_⟩
  intro μ hμ
  by_contra! hneg
  have hm : μ ∈ spectrum ℝ T := (mem_quasispectrum_iff.mp hμ).resolve_left hneg.ne
  have hm' : (μ : ℂ) ∈ spectrum ℂ T := (spectrum.algebraMap_mem_iff ℂ).mpr hm
  have he := (hc.hasEigenvalue_iff_mem_spectrum (Complex.ofReal_ne_zero.mpr hneg.ne)).mpr hm'
  obtain ⟨x,hx',hne⟩ := he.exists_hasEigenvector
  exact hne (hx μ hneg x (Module.End.mem_eigenspace_iff.mp hx'))

private noncomputable def cut (D : HalfLine →L[ℂ] HalfLine) : Submodule ℂ HalfLine :=
  (Submodule.span ℂ
     (⋃ (μ : ℝ) (_ : 0 < μ),
       (LinearMap.ker (((D - (μ : ℂ) • ContinuousLinearMap.id ℂ HalfLine) :
         HalfLine →L[ℂ] HalfLine) : HalfLine →ₗ[ℂ] HalfLine) : Set HalfLine)))ᗮ

private theorem mem_cut (D : HalfLine →L[ℂ] HalfLine) (x : HalfLine) :
    x ∈ cut D ↔ ∀ μ : ℝ, 0 < μ → ∀ y : HalfLine, D y = (μ : ℂ) • y → ⟪y,x⟫_ℂ = 0 := by
  unfold cut
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hx μ hμ y hy
    apply hx y
    apply Submodule.subset_span
    rw [Set.mem_iUnion₂]
    exact ⟨μ, hμ, show D y - (μ : ℂ) • y = 0 from sub_eq_zero.mpr hy⟩
  · intro hx w hw
    refine Submodule.span_induction (p := fun z _ => ⟪z,x⟫_ℂ = 0)
      (fun z hz => ?_) (by simp) (fun z y _ _ h k => by rw [inner_add_left,h,k,add_zero])
      (fun a z _ h => by rw [inner_smul_left,h,mul_zero]) hw
    rw [Set.mem_iUnion₂] at hz
    obtain ⟨μ,hμ,hz⟩ := hz
    exact hx μ hμ z (sub_eq_zero.mp (show D z - (μ : ℂ) • z = 0 from hz))

private theorem cut_nonpos {D : HalfLine →L[ℂ] HalfLine}
    (hc : IsCompactOperator D) (hs : IsSelfAdjoint D) (x : HalfLine) (hx : x ∈ cut D) :
    (⟪D x,x⟫_ℂ).re ≤ 0 := by
  have hi : ∀ z ∈ cut D, (-D) z ∈ cut D := by
    intro z hz
    rw [mem_cut]
    intro μ hμ y hy
    have hs' : ⟪D y,z⟫_ℂ = ⟪y,D z⟫_ℂ := hs.isSymmetric y z
    change ⟪y,-(D z)⟫_ℂ = 0
    rw [inner_neg_right, ← hs', hy, inner_smul_left, (mem_cut D z).mp hz μ hμ y hy,
      mul_zero, neg_zero]
  have hclosed : IsClosed (cut D : Set HalfLine) := Submodule.isClosed_orthogonal _
  letI : CompleteSpace (cut D) := hclosed.completeSpace_coe
  let R : (cut D) →L[ℂ] (cut D) := (-D).restrict hi
  have hc' : IsCompactOperator (-D) := hc.neg
  have hrc : IsCompactOperator R := hc'.restrict' hi
  have hrs : IsSelfAdjoint R := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    exact hs.neg.isSymmetric.restrict_invariant hi
  have hrp : R.IsPositive := by
    apply positive_of_exclusion hrc hrs
    intro μ hμ y hy
    have hh : -(D y.1) = (μ : ℂ) • y.1 :=
      congrArg (fun z : cut D => z.1) hy
    have hd : D y.1 = ((-μ : ℝ) : ℂ) • y.1 := by
      rw [Complex.ofReal_neg, neg_smul, ← hh, neg_neg]
    have he : ⟪y.1,y.1⟫_ℂ = 0 :=
      (mem_cut D y.1).mp y.2 (-μ) (neg_pos.mpr hμ) y.1 hd
    exact Subtype.ext (inner_self_eq_zero.mp he)
  have hr := ((ContinuousLinearMap.isPositive_iff_complex R).mp hrp ⟨x,hx⟩).2
  change 0 ≤ (⟪-(D x),x⟫_ℂ).re at hr
  rwa [inner_neg_left, Complex.neg_re, neg_nonneg] at hr

theorem grade_form {J B : HalfLine →L[ℂ] HalfLine}
    (hcJ : IsCompactOperator J) (hsJ : IsSelfAdjoint J)
    (hcB : IsCompactOperator B) (hsB : IsSelfAdjoint B)
    {j : ℕ} (hj : 1 < j) (x : HalfLine) (hx : x ∈ gradeSpace J B j) :
    ((j : ℝ) - 1/2) * (⟪J x,x⟫_ℂ).re ≤ ‖B‖ * ‖x‖ ^ 2 := by
  let a : ℝ := (j : ℝ) - 1/2
  let D := gradeDiffOp J B j
  have hc : IsCompactOperator D := (hcJ.smul (a : ℂ)).sub hcB
  have hs : IsSelfAdjoint D := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro v w
    change ⟪(a : ℂ) • J v - B v, w⟫_ℂ = ⟪v, (a : ℂ) • J w - B w⟫_ℂ
    have hJvw : ⟪J v,w⟫_ℂ = ⟪v,J w⟫_ℂ := hsJ.isSymmetric v w
    have hBvw : ⟪B v,w⟫_ℂ = ⟪v,B w⟫_ℂ := hsB.isSymmetric v w
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hJvw, hBvw]
  have hm : x ∈ cut D := by
    rw [gradeSpace, if_neg (not_le.mpr hj)] at hx
    exact hx.2
  have h := cut_nonpos hc hs x hm
  change (⟪(a : ℂ) • J x - B x,x⟫_ℂ).re ≤ 0 at h
  rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  calc
    _ ≤ (⟪B x,x⟫_ℂ).re := sub_nonpos.mp h
    _ ≤ ‖⟪B x,x⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖B x‖ * ‖x‖ := norm_inner_le_norm _ _
    _ ≤ ‖B‖ * ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg _)
    _ = _ := by ring

theorem raw_tail (m : ℕ → ℝ) {j : ℕ} (hj : 1 < j)
    (x : HalfLine) (hx : x ∈ gradeSpace (primeJacobiJ m) (primeJacobiB m) j) :
    ((j : ℝ) - 1/2) * ‖adjoint (primeJacobiL0 m) x‖ ^ 2 ≤ ‖primeJacobiB m‖ * ‖x‖ ^ 2 := by
  obtain ⟨hc,hs⟩ := average_raw m
  have h := grade_form (primeJacobiJ_isCompactOperator m) (primeJacobiJ_isSelfAdjoint m) hc hs hj x hx
  have he : (⟪primeJacobiJ m x,x⟫_ℂ).re = ‖adjoint (primeJacobiL0 m) x‖ ^ 2 := by
    change (⟪primeJacobiL0 m (adjoint (primeJacobiL0 m) x),x⟫_ℂ).re = _
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (adjoint (primeJacobiL0 m) x)
  rwa [he] at h

end Cut

#hp_natural HilbertPolya.DirectSpectrum.Raw.average_raw
#hp_natural HilbertPolya.DirectSpectrum.Raw.grade_form
#hp_natural HilbertPolya.DirectSpectrum.Raw.raw_tail
#print axioms HilbertPolya.DirectSpectrum.Raw.average_raw
#print axioms HilbertPolya.DirectSpectrum.Raw.grade_form
#print axioms HilbertPolya.DirectSpectrum.Raw.raw_tail

end HilbertPolya.DirectSpectrum.Raw
