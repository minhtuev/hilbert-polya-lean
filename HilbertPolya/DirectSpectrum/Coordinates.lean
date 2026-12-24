import HilbertPolya.PrimeJacobi.GradeUnitary

/-!
# `HilbertPolya.DirectSpectrum.Coordinates`

Direct coordinate spectral lemmas (compactness, self-adjointness, injectivity, and eigenspace dimension counting).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology
open scoped ENNReal InnerProductSpace

namespace HilbertPolya.DirectSpectrum.Coordinates

private theorem summable_norm_sq_l2 {ι : Type} (x : lp (fun _ : ι => ℂ) 2) :
    Summable (fun i : ι => ‖x i‖ ^ 2) := by
  have h := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  simpa using h

private theorem norm_sq_eq_tsum_l2 {ι : Type} (x : lp (fun _ : ι => ℂ) 2) :
    ‖x‖ ^ 2 = ∑' i : ι, ‖x i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
  simpa using h

private theorem norm_le_mul_of_pointwise_l2 {ι : Type} {x y : lp (fun _ : ι => ℂ) 2} {C : ℝ}
    (hC : 0 ≤ C) (hpt : ∀ i : ι, ‖y i‖ ≤ C * ‖x i‖) :
    ‖y‖ ≤ C * ‖x‖ := by
  have hsq : ‖y‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [norm_sq_eq_tsum_l2 y, mul_pow, norm_sq_eq_tsum_l2 x, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun i => ?_) (summable_norm_sq_l2 y)
      ((summable_norm_sq_l2 x).mul_left (C ^ 2))
    have hi : ‖y i‖ ^ 2 ≤ (C * ‖x i‖) ^ 2 := by
      nlinarith [hpt i, norm_nonneg (y i), norm_nonneg (x i)]
    linarith [mul_pow C ‖x i‖ 2]
  nlinarith [norm_nonneg y, norm_nonneg x, mul_nonneg hC (norm_nonneg x)]

private noncomputable def coordCLM {ι : Type} (i : ι) : lp (fun _ : ι => ℂ) 2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => x i
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
    1
    (fun x => by
      have hlip := lp.lipschitzWith_one_eval (E := fun _ : ι => ℂ) 2 i
      have hdist := hlip.dist_le_mul x 0
      change ‖x i‖ ≤ 1 * ‖x‖
      simpa [dist_eq_norm] using hdist)

private theorem coordCLM_apply {ι : Type} (i : ι) (x : lp (fun _ : ι => ℂ) 2) :
    coordCLM i x = x i :=
  rfl

private noncomputable def diagOpFin {ι : Type} [DecidableEq ι] (w : ι → ℂ) (F : Finset ι) :
    lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2 :=
  ∑ i ∈ F,
    w i • ((lp.singleContinuousLinearMap ℂ (fun _ : ι => ℂ) 2 i).comp (coordCLM i))

private theorem sum_lp_apply {ι α : Type} (s : Finset α) (f : α → lp (fun _ : ι => ℂ) 2) (j : ι) :
    (∑ a ∈ s, f a) j = ∑ a ∈ s, f a j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]

private theorem diagOpFin_apply {ι : Type} [DecidableEq ι] (w : ι → ℂ) (F : Finset ι)
    (x : lp (fun _ : ι => ℂ) 2) (j : ι) :
    diagOpFin w F x j = if j ∈ F then w j * x j else 0 := by
  have hsum : diagOpFin w F x =
      ∑ i ∈ F, lp.single (E := fun _ : ι => ℂ) 2 i (w i * x i) := by
    simp [diagOpFin, coordCLM_apply, lp.singleContinuousLinearMap_apply, ← lp.single_smul,
      smul_eq_mul]
  rw [hsum, sum_lp_apply]
  by_cases hj : j ∈ F
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      exact lp.single_apply_ne (E := fun _ : ι => ℂ) 2 i _ hij.symm
    · intro hnot
      exact absurd hj hnot
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    exact lp.single_apply_ne (E := fun _ : ι => ℂ) 2 i _ (fun hEq => hj (hEq ▸ hi))

private theorem diagOpFin_isCompactOperator {ι : Type} [DecidableEq ι] (w : ι → ℂ) (F : Finset ι) :
    IsCompactOperator (diagOpFin w F) := by
  unfold diagOpFin
  induction F using Finset.cons_induction with
  | empty =>
    simpa using (isCompactOperator_zero (M₁ := lp (fun _ : ι => ℂ) 2)
      (M₂ := lp (fun _ : ι => ℂ) 2))
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    have hrank1 :
        IsCompactOperator
          (w a • ((lp.singleContinuousLinearMap ℂ (fun _ : ι => ℂ) 2 a).comp (coordCLM a))) := by
      have hcoord : IsCompactOperator (coordCLM a) :=
        isCompactOperator_of_locallyCompactSpace_dom (coordCLM a)
      have hcomp :
          IsCompactOperator
            ((lp.singleContinuousLinearMap ℂ (fun _ : ι => ℂ) 2 a).comp (coordCLM a)) :=
        hcoord.clm_comp (lp.singleContinuousLinearMap ℂ (fun _ : ι => ℂ) 2 a)
      exact hcomp.smul (w a)
    exact hrank1.add ih

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (U : E ≃ₗᵢ[ℂ] lp (fun _ : ι => ℂ) 2)
variable (T : E →L[ℂ] E) (w : ι → ℂ)
variable (h : ∀ (x : E) (i : ι), U (T x) i = w i * U x i)

include h in
theorem compact [CompleteSpace E]
    (hfin : ∀ ε : ℝ, 0 < ε → {i : ι | ε ≤ ‖w i‖}.Finite) :
    IsCompactOperator T := by
  classical
  let F : ℕ → Finset ι := fun n => (hfin (1 / ((n : ℝ) + 1)) (by positivity)).toFinset
  let A : ℕ → E →L[ℂ] E := fun n =>
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((diagOpFin w (F n)).comp U.toContinuousLinearEquiv.toContinuousLinearMap)
  have hA (n : ℕ) : IsCompactOperator (A n) :=
    ((diagOpFin_isCompactOperator w (F n)).comp_clm
      U.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hn (n : ℕ) : ‖T - A n‖ ≤ 1 / ((n : ℝ) + 1) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [← U.norm_map ((T - A n) x), ← U.norm_map x]
    refine norm_le_mul_of_pointwise_l2 (by positivity) fun i => ?_
    change ‖U (T x - U.symm (diagOpFin w (F n) (U x))) i‖ ≤ _
    rw [map_sub, U.apply_symm_apply, lp.coeFn_sub, Pi.sub_apply, h, diagOpFin_apply]
    by_cases hi : i ∈ F n
    · simp only [hi, ↓reduceIte, sub_self, norm_zero]
      positivity
    · have hi' : ¬(1 / ((n : ℝ) + 1) ≤ ‖w i‖) := by
        simpa [F, Set.Finite.mem_toFinset] using hi
      simp only [hi, ↓reduceIte, sub_zero, norm_mul]
      exact mul_le_mul_of_nonneg_right (lt_of_not_ge hi').le (norm_nonneg _)
  have ht : Tendsto A atTop (𝓝 T) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hnn => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    refine lt_of_le_of_lt (hn n) ?_
    have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnn
    rw [div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
    have h1 : 1 / ε < (n : ℝ) + 1 := by linarith
    have := (div_lt_iff₀ hε).mp h1
    linarith
  exact isCompactOperator_of_tendsto ht (Eventually.of_forall hA)

include h in
theorem selfAdjoint [CompleteSpace E] (hr : ∀ i, starRingEnd ℂ (w i) = w i) :
    IsSelfAdjoint T := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change inner ℂ (T x) y = inner ℂ x (T y)
  rw [← U.inner_map_map (T x) y, ← U.inner_map_map x (T y),
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  rw [h, h, RCLike.inner_apply, RCLike.inner_apply]
  change U y i * starRingEnd ℂ (w i * U x i) =
    (w i * U y i) * starRingEnd ℂ (U x i)
  rw [map_mul, hr i]
  ring

include h in
theorem kernel (hne : ∀ i, w i ≠ 0) :
    LinearMap.ker (T : E →ₗ[ℂ] E) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro x hx
  change T x = 0 at hx
  apply U.injective
  rw [map_zero]
  apply lp.ext
  funext i
  have he := h x i
  rw [hx, map_zero, lp.coeFn_zero, Pi.zero_apply] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (hne i)

include h in
theorem mem (μ : ℂ) (x : E) :
    x ∈ Module.End.eigenspace (T : E →ₗ[ℂ] E) μ ↔
      ∀ i, w i ≠ μ → U x i = 0 := by
  rw [Module.End.mem_eigenspace_iff]
  change T x = μ • x ↔ _
  constructor
  · intro hx i hi
    have hc := h x i
    rw [hx, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hc
    have hs : (w i - μ) * U x i = 0 := by rw [sub_mul, hc, sub_self]
    exact (mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr hi)
  · intro hs
    apply U.injective
    rw [map_smul]
    apply lp.ext
    funext i
    change U (T x) i = μ * U x i
    rw [h]
    by_cases hi : w i = μ
    · rw [hi]
    · rw [hs i hi, mul_zero, mul_zero]

include h in
theorem eigen (μ : ℂ) :
    Module.End.HasEigenvalue (T : E →ₗ[ℂ] E) μ ↔ ∃ i, w i = μ := by
  classical
  rw [Module.End.hasEigenvalue_iff]
  constructor
  · intro hne
    rw [ne_eq, Submodule.eq_bot_iff] at hne
    push Not at hne
    obtain ⟨x, hV, hx⟩ := hne
    by_contra hno
    push Not at hno
    apply hx
    apply U.injective
    rw [map_zero]
    apply lp.ext
    funext i
    exact (mem U T w h μ x).mp hV i (hno i)
  · rintro ⟨i, hi⟩
    rw [ne_eq, Submodule.eq_bot_iff]
    push Not
    let e := lp.single (E := fun _ : ι => ℂ) 2 i (1 : ℂ)
    refine ⟨U.symm e, ?_, ?_⟩
    · rw [mem U T w h]
      intro j hj
      rw [U.apply_symm_apply]
      have hji : j ≠ i := fun he => hj (he ▸ hi)
      exact lp.single_apply_ne (E := fun _ : ι => ℂ) 2 i 1 hji
    · intro he
      have hz := congrArg U he
      rw [U.apply_symm_apply, map_zero] at hz
      have hv := congrArg (fun v : lp (fun _ : ι => ℂ) 2 => v i) hz
      simp [e] at hv

include h in
theorem dimension (μ : ℂ) [Fintype {i : ι // w i = μ}] :
    Module.finrank ℂ (Module.End.eigenspace (T : E →ₗ[ℂ] E) μ) =
      Fintype.card {i : ι // w i = μ} := by
  classical
  let S := {i : ι // w i = μ}
  let V := Module.End.eigenspace (T : E →ₗ[ℂ] E) μ
  let insert : (S → ℂ) → lp (fun _ : ι => ℂ) 2 := fun f =>
    ∑ i : S, lp.single (E := fun _ : ι => ℂ) 2 i.1 (f i)
  have outside (f : S → ℂ) (j : ι) (hj : w j ≠ μ) : insert f j = 0 := by
    unfold insert
    rw [sum_lp_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hji : j ≠ i.1 := fun he => hj (he ▸ i.2)
    exact lp.single_apply_ne (E := fun _ : ι => ℂ) 2 i.1 _ hji
  have inside (f : S → ℂ) (j : S) : insert f j.1 = f j := by
    unfold insert
    rw [sum_lp_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hji : j.1 ≠ i.1 := fun he => hij (Subtype.ext he.symm)
      exact lp.single_apply_ne (E := fun _ : ι => ℂ) 2 i.1 (f i) hji
    · intro hn
      exact absurd (Finset.mem_univ j) hn
  let e : V ≃ₗ[ℂ] (S → ℂ) :=
    { toFun := fun x i => U x.1 i.1
      map_add' := fun x y => by
        funext i
        change U (x.1 + y.1) i.1 = U x.1 i.1 + U y.1 i.1
        rw [map_add, lp.coeFn_add, Pi.add_apply]
      map_smul' := fun c x => by
        funext i
        change U (c • x.1) i.1 = c • U x.1 i.1
        rw [map_smul, lp.coeFn_smul, Pi.smul_apply]
      invFun := fun f => ⟨U.symm (insert f), by
        rw [mem U T w h]
        intro j hj
        rw [U.apply_symm_apply]
        exact outside f j hj⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply U.injective
        change U (U.symm (insert (fun i => U x.1 i.1))) = U x.1
        rw [U.apply_symm_apply]
        apply lp.ext
        funext i
        by_cases hi : w i = μ
        · exact inside (fun j => U x.1 j.1) ⟨i,hi⟩
        · exact (outside (fun j => U x.1 j.1) i hi).trans ((mem U T w h μ x.1).mp x.2 i hi).symm
      right_inv := fun f => by
        funext i
        change U (U.symm (insert f)) i.1 = f i
        rw [U.apply_symm_apply]
        exact inside f i }
  exact e.finrank_eq.trans (Module.finrank_pi ℂ (ι := S))

#hp_natural HilbertPolya.DirectSpectrum.Coordinates.compact
#hp_natural HilbertPolya.DirectSpectrum.Coordinates.selfAdjoint
#hp_natural HilbertPolya.DirectSpectrum.Coordinates.kernel
#hp_natural HilbertPolya.DirectSpectrum.Coordinates.eigen
#hp_natural HilbertPolya.DirectSpectrum.Coordinates.dimension
#print axioms HilbertPolya.DirectSpectrum.Coordinates.compact
#print axioms HilbertPolya.DirectSpectrum.Coordinates.selfAdjoint
#print axioms HilbertPolya.DirectSpectrum.Coordinates.kernel
#print axioms HilbertPolya.DirectSpectrum.Coordinates.eigen
#print axioms HilbertPolya.DirectSpectrum.Coordinates.dimension

end HilbertPolya.DirectSpectrum.Coordinates
