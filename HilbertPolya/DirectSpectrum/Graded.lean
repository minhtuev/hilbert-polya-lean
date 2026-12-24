import HilbertPolya.DirectSpectrum.Sign

/-!
# `HilbertPolya.DirectSpectrum.Graded`

Unconditional factorization `X = F^* F`, compactness, positivity, injectivity, and strict contractivity `‖X‖ < 1` of the graded compression `gradedX` on `ℰ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap

namespace HilbertPolya.DirectSpectrum.Raw
open PrimeJacobi

abbrev Space (m : ℕ → ℝ) := GradedSpace (primeJacobiJ m) (primeJacobiB m)

noncomputable def factor (m : ℕ → ℝ) : Space m →L[ℂ] GradedAmbient :=
  (gradedApply (adjoint (primeJacobiL0 m))).comp (gradedSubmodule (primeJacobiJ m) (primeJacobiB m)).subtypeL

theorem factor_slice (m : ℕ → ℝ) (g : ℕ) (x : Space m) :
    gradeSlice g (factor m x) = adjoint (primeJacobiL0 m) (gradeSlice g x.1) :=
  gradeSlice_gradedApply _ _ _

theorem factor_form (m : ℕ → ℝ) (x y : Space m) :
    ⟪gradedX (primeJacobiJ m) (primeJacobiB m) x,y⟫_ℂ = ⟪factor m x,factor m y⟫_ℂ := by
  let ι := (gradedSubmodule (primeJacobiJ m) (primeJacobiB m)).subtypeL
  let z := gradedApply (primeJacobiJ m) x.1
  change ⟪adjoint ι z,y⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪z,y.1⟫_ℂ = _
  rw [lp.inner_eq_tsum (𝕜 := ℂ), lp.inner_eq_tsum (𝕜 := ℂ)]
  have h1 := lp.summable_inner (𝕜 := ℂ) z y.1
  have h2 := lp.summable_inner (𝕜 := ℂ) (factor m x) (factor m y)
  rw [h1.tsum_prod,h2.tsum_prod]
  refine tsum_congr fun g => ?_
  have h3 : (∑' k : ℕ, ⟪z (g,k),y.1 (g,k)⟫_ℂ) =
      ⟪primeJacobiJ m (gradeSlice g x.1),gradeSlice g y.1⟫_ℂ :=
    (lp.inner_eq_tsum (𝕜 := ℂ) (primeJacobiJ m (gradeSlice g x.1)) (gradeSlice g y.1)).symm
  have h4 : (∑' k : ℕ, ⟪factor m x (g,k),factor m y (g,k)⟫_ℂ) =
      ⟪gradeSlice g (factor m x),gradeSlice g (factor m y)⟫_ℂ :=
    (lp.inner_eq_tsum (𝕜 := ℂ) (gradeSlice g (factor m x)) (gradeSlice g (factor m y))).symm
  rw [h3,h4,factor_slice,factor_slice,ContinuousLinearMap.adjoint_inner_right]
  <;> rfl

theorem factorization (m : ℕ → ℝ) :
    gradedX (primeJacobiJ m) (primeJacobiB m) = (adjoint (factor m)).comp (factor m) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [factor_form, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]

theorem factor_injective (m : ℕ → ℝ) : Function.Injective (factor m) := by
  suffices ∀ x : Space m, factor m x = 0 → x = 0 by
    intro x y he
    exact sub_eq_zero.mp (this (x-y) (by rw [map_sub,he,sub_self]))
  intro x hx
  have hzero (g : ℕ) : gradeSlice g x.1 = 0 := by
    let v := gradeSlice g x.1
    have hv : v ∈ gradeSpaceOne (primeJacobiJ m) := by
      have h := x.2 g
      change v ∈ gradeSpace (primeJacobiJ m) (primeJacobiB m) (g+1) at h
      rw [gradeSpace] at h
      split_ifs at h
      · exact h
      · exact h.1
    have hker : v ∈ LinearMap.ker (primeJacobiJ m : HalfLine →ₗ[ℂ] HalfLine) := by
      change primeJacobiL0 m (adjoint (primeJacobiL0 m) (gradeSlice g x.1)) = 0
      rw [← factor_slice,hx,map_zero,map_zero]
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ v).mp hv v hker)
  apply Subtype.ext
  apply lp.ext
  funext p
  exact congrArg (fun u : HalfLine => u p.2) (hzero p.1)

theorem graded_kernel (m : ℕ → ℝ) :
    Function.Injective (gradedX (primeJacobiJ m) (primeJacobiB m)) := by
  intro x y h
  have hz : gradedX (primeJacobiJ m) (primeJacobiB m) (x - y) = 0 := by
    rw [map_sub,h,sub_self]
  have hi := factor_form m (x-y) (x-y)
  rw [hz,inner_zero_left] at hi
  have hf : factor m (x-y) = 0 := inner_self_eq_zero.mp hi.symm
  exact sub_eq_zero.mp (factor_injective m (hf.trans (map_zero (factor m)).symm))

theorem graded_pos (m : ℕ → ℝ) :
    (gradedX (primeJacobiJ m) (primeJacobiB m)).IsPositive := by
  rw [factorization]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self _

private theorem row_adjoint (g i : ℕ) (v : HalfLine) :
    gradeSlice g (adjoint (gradeSlice i) v) = if i = g then v else 0 := by
  apply lp.ext
  funext k
  let e := lp.single (E := fun _ : ℕ × ℕ => ℂ) 2 (g,k) (1 : ℂ)
  have h (w : GradedAmbient) : gradeSlice g w k = ⟪e,w⟫_ℂ := by
    simp [e,lp.inner_single_left,RCLike.inner_apply]
  rw [h,ContinuousLinearMap.adjoint_inner_right]
  by_cases hi : i = g
  · subst i
    have he : gradeSlice g e = stdBasis k := by
      apply lp.ext
      funext l
      by_cases hl : l = k
      · subst l
        simp [e,stdBasis]
      · have hgl : (g,l) ≠ (g,k) := fun h' => hl (Prod.mk.inj h').2
        change lp.single (E := fun _ : ℕ × ℕ => ℂ) 2 (g,k) 1 (g,l) =
          lp.single (E := fun _ : ℕ => ℂ) 2 k 1 l
        rw [lp.single_apply_ne _ _ _ hgl, lp.single_apply_ne _ _ _ hl]
    rw [he,if_pos rfl]
    simp [stdBasis,lp.inner_single_left,RCLike.inner_apply]
  · have he : gradeSlice i e = 0 := by
      apply lp.ext
      funext l
      have hil : (i,l) ≠ (g,k) := fun h' => hi (Prod.mk.inj h').1
      exact lp.single_apply_ne (E := fun _ : ℕ × ℕ => ℂ) 2 (g,k) 1 hil
    rw [he,if_neg hi,inner_zero_left]
    <;> rfl

private noncomputable def finiteGrades (m : ℕ → ℝ) :
    ℕ → Space m →L[ℂ] GradedAmbient
  | 0 => 0
  | N+1 => (adjoint (gradeSlice N)).comp ((gradeSlice N).comp (factor m)) + finiteGrades m N

private theorem finiteGrades_compact (m : ℕ → ℝ) (N : ℕ) :
    IsCompactOperator (finiteGrades m N) := by
  have hL : IsCompactOperator (adjoint (primeJacobiL0 m)) := by
    apply HilbertPolya.isCompactOperator_of_adjoint
    rw [adjoint_adjoint]
    exact bidiagOp_isCompactOperator (cappedB_nonneg m) (summable_cappedB m)
  have hr (g : ℕ) : IsCompactOperator ((gradeSlice g).comp (factor m)) := by
    let ι := (gradedSubmodule (primeJacobiJ m) (primeJacobiB m)).subtypeL
    have he : (gradeSlice g).comp (factor m) =
        (adjoint (primeJacobiL0 m)).comp ((gradeSlice g).comp ι) :=
      ContinuousLinearMap.ext (fun x => factor_slice m g x)
    rw [he]
    exact hL.comp_clm _
  induction N with
  | zero => exact isCompactOperator_zero
  | succ n ih =>
    rw [finiteGrades]
    exact ((hr n).clm_comp (adjoint (gradeSlice n))).add ih

private theorem finiteGrades_slice (m : ℕ → ℝ) (N g : ℕ) (x : Space m) :
    gradeSlice g (finiteGrades m N x) =
      if g < N then gradeSlice g (factor m x) else 0 := by
  induction N with
  | zero => simp [finiteGrades]
  | succ n ih =>
    rw [finiteGrades,ContinuousLinearMap.add_apply,map_add,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,row_adjoint,ih]
    by_cases he : n = g
    · subst n
      simp
    · by_cases hg : g < n
      · rw [if_neg he,if_pos hg,if_pos (Nat.lt_succ_of_lt hg),zero_add]
      · rw [if_neg he,if_neg hg,if_neg (by omega : ¬g < n+1),zero_add]

private theorem slice_summable (v : GradedAmbient) :
    Summable (fun g : ℕ => ‖gradeSlice g v‖ ^ 2) := by
  have hs : Summable (fun p : ℕ × ℕ => ‖v p‖ ^ 2) := by
    simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp v)
  have houter : Summable (fun g : ℕ => ∑' k : ℕ, ‖v (g,k)‖ ^ 2) :=
    ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp hs).2
  exact houter.congr fun g => (lp_norm_sq_eq_tsum (gradeSlice g v)).symm

private theorem finiteGrades_error (m : ℕ → ℝ) (N : ℕ) (hN : 0 < N)
    (c : ℝ) (hc : 0 < c) (hb : ‖primeJacobiB m‖ ≤ (N : ℝ) * c^2) :
    ‖factor m - finiteGrades m N‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc.le fun x => ?_
  let y := factor m x - finiteGrades m N x
  have hg (g : ℕ) : ‖gradeSlice g y‖^2 ≤ c^2 * ‖gradeSlice g x.1‖^2 := by
    unfold y
    rw [map_sub,finiteGrades_slice]
    by_cases h : g < N
    · rw [if_pos h, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      positivity
    rw [if_neg h, sub_zero, factor_slice]
    have hj : 1 < g+1 := by omega
    let a : ℝ := ((g+1 : ℕ) : ℝ) - 1/2
    have ht : (N : ℝ) ≤ a := by
      have hu : (N : ℝ) ≤ (g : ℝ) := Nat.cast_le.mpr (Nat.le_of_not_gt h)
      unfold a
      push_cast
      linarith
    have ha : 0 < a := lt_of_lt_of_le (Nat.cast_pos.mpr hN) ht
    have hh : ‖primeJacobiB m‖ ≤ a * c^2 :=
      hb.trans (mul_le_mul_of_nonneg_right ht (sq_nonneg c))
    apply (mul_le_mul_iff_right₀ ha).mp
    refine (raw_tail m hj (gradeSlice g x.1) (x.2 g)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  have hs : ‖y‖^2 ≤ (c * ‖x.1‖)^2 := by
    rw [mul_pow,norm_sq_gradedAmbient_eq_tsum_slice y,
      norm_sq_gradedAmbient_eq_tsum_slice x.1,← tsum_mul_left]
    exact Summable.tsum_le_tsum hg (slice_summable y) ((slice_summable x.1).mul_left _)
  change ‖y‖ ≤ c * ‖x.1‖
  nlinarith [norm_nonneg y, mul_nonneg hc.le (norm_nonneg x.1)]

theorem factor_compact (m : ℕ → ℝ) : IsCompactOperator (factor m) := by
  have heps : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      dist (finiteGrades m n) (factor m) < ε := by
    intro ε hε
    let c := ε / 2
    have hc : 0 < c := half_pos hε
    obtain ⟨N,hN⟩ := exists_nat_gt (‖primeJacobiB m‖ / c^2)
    refine ⟨N + 1, fun n hn => ?_⟩
    have hh : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    have hb : ‖primeJacobiB m‖ ≤ (n : ℝ) * c^2 :=
      ((div_lt_iff₀ (by positivity : 0 < c^2)).mp hN).le.trans
        (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
    calc
      dist (finiteGrades m n) (factor m) = ‖factor m - finiteGrades m n‖ :=
        dist_eq_norm' (finiteGrades m n) (factor m)
      _ ≤ c := finiteGrades_error m n (by omega) c hc hb
      _ < ε := half_lt_self hε
  have ht := (Metric.tendsto_atTop (u := finiteGrades m) (a := factor m)).mpr heps
  exact isCompactOperator_of_tendsto (F := finiteGrades m) (f := factor m) ht
    (Eventually.of_forall (finiteGrades_compact m))

theorem graded_compact (m : ℕ → ℝ) : IsCompactOperator (gradedX (primeJacobiJ m) (primeJacobiB m)) := by
  rw [factorization]
  exact (factor_compact m).clm_comp (adjoint (factor m))

theorem graded_properties (m : ℕ → ℝ) :
    IsCompactOperator (gradedX (primeJacobiJ m) (primeJacobiB m)) ∧
    (gradedX (primeJacobiJ m) (primeJacobiB m)).IsPositive ∧
    Function.Injective (gradedX (primeJacobiJ m) (primeJacobiB m)) ∧
    ‖gradedX (primeJacobiJ m) (primeJacobiB m)‖ < 1 :=
  ⟨graded_compact m, graded_pos m, graded_kernel m,
    lt_of_le_of_lt (norm_gradedX_le _ _) (norm_primeJacobiJ_lt_one m)⟩

#hp_natural HilbertPolya.DirectSpectrum.Raw.factor
#hp_natural HilbertPolya.DirectSpectrum.Raw.factorization
#hp_natural HilbertPolya.DirectSpectrum.Raw.graded_properties
#print axioms HilbertPolya.DirectSpectrum.Raw.factorization
#print axioms HilbertPolya.DirectSpectrum.Raw.graded_properties

end HilbertPolya.DirectSpectrum.Raw
