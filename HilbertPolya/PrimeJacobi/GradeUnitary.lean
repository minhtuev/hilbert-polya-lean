import HilbertPolya.PrimeJacobi.CompactOperator
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# `HilbertPolya.PrimeJacobi.GradeUnitary`

Grade-by-grade unitary diagonalization of the threshold-graded operator `X` and spectral multiplicity preservation.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace HilbertPolya.PrimeJacobi

/-! ### Section 1: Diagonal Multiplier Toolkit on `ℓ²(ι, ℂ)` -/

section DiagL2

/-- Pointwise norm bound implies `Memℓp (fun i => w i * x i) 2`. -/
theorem memℓp_diag_mul {ι : Type*} (w : ι → ℂ) {C : ℝ} (hw : ∀ i, ‖w i‖ ≤ C)
    (x : lp (fun _ : ι => ℂ) 2) :
    Memℓp (fun i : ι => w i * x i) 2 := by
  apply memℓp_two_of_summable_sq
  have hx : Summable (fun i : ι => ‖x i‖ ^ 2) := by
    simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp x)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) (hx.mul_left (C ^ 2))
  rw [norm_mul, mul_pow]
  have hsq : ‖w i‖ ^ 2 ≤ C ^ 2 := by
    have hC0 : 0 ≤ C := (norm_nonneg (w i)).trans (hw i)
    nlinarith [norm_nonneg (w i), hw i]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Bounded diagonal multiplier operator `x ↦ (w i * x i)` on `ℓ²(ι, ℂ)`. -/
noncomputable def diagL2 {ι : Type*} (w : ι → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ i, ‖w i‖ ≤ C) :
    lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => w i * x i, memℓp_diag_mul w hw x⟩
      map_add' := fun x y => by
        ext i
        change w i * (x i + y i) = w i * x i + w i * y i
        ring
      map_smul' := fun c x => by
        ext i
        simp [mul_left_comm] }
    C
    (fun x => by
      refine lp_norm_le_of_tsum_sq_le hC ?_
      change ∑' i : ι, ‖w i * x i‖ ^ 2 ≤ C ^ 2 * ∑' i : ι, ‖x i‖ ^ 2
      have hx : Summable (fun i : ι => ‖x i‖ ^ 2) := by
        simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp x)
      have hwx : Summable (fun i : ι => ‖w i * x i‖ ^ 2) := by
        refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) (hx.mul_left (C ^ 2))
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (w i), hw i]) (sq_nonneg _)
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun i => ?_) hwx (hx.mul_left (C ^ 2))
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (w i), hw i]) (sq_nonneg _))

@[simp]
theorem diagL2_apply {ι : Type*} (w : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ i, ‖w i‖ ≤ C)
    (x : lp (fun _ : ι => ℂ) 2) (i : ι) :
    diagL2 w C hC hw x i = w i * x i :=
  rfl

theorem norm_diagL2_le {ι : Type*} (w : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ i, ‖w i‖ ≤ C) :
    ‖diagL2 w C hC hw‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

end DiagL2

/-! ### Section 2: Generic Spectral Comparison Data -/

/-- Spectral diagonalization input (Proposition 4.3): a unitary equivalence `V : HalfLine ≃ₗᵢ[ℂ] ℓ²(I, ℂ)`
diagonalizing `J` with distinct eigenvalues `x t ∈ (0, 1)` and mapping `δ_0` to
`√(d_t x_t / c)`. -/
structure SpectralDiagData (I : Type) (J : HalfLine →L[ℂ] HalfLine) (c : ℝ) where
  x : I → ℝ
  d : I → ℕ
  V : HalfLine ≃ₗᵢ[ℂ] lp (fun _ : I => ℂ) 2
  hc_pos : 0 < c
  hc_lt : c < 1
  hx_pos : ∀ t, 0 < x t
  hx_lt : ∀ t, x t < 1
  hx_inj : Function.Injective x
  hd_pos : ∀ t, 0 < d t
  hsumm : Summable (fun t : I => (d t : ℝ) * x t)
  htsum : ∑' t : I, (d t : ℝ) * x t = c
  hVJ : ∀ (u : HalfLine) (t : I), V (J u) t = (x t : ℂ) * V u t
  hV0 : ∀ t : I, V (stdBasis 0) t = ((Real.sqrt ((d t : ℝ) * x t / c) : ℝ) : ℂ)

namespace SpectralDiagData

variable {I : Type} {J : HalfLine →L[ℂ] HalfLine} {c : ℝ} (D : SpectralDiagData I J c)
include D

/-- Helper continuous linear maps for `D.V` and `D.V.symm`. -/
noncomputable def VCLM : HalfLine →L[ℂ] lp (fun _ : I => ℂ) 2 :=
  D.V.toContinuousLinearEquiv.toContinuousLinearMap

noncomputable def VSymmCLM : lp (fun _ : I => ℂ) 2 →L[ℂ] HalfLine :=
  D.V.symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem VCLM_apply (u : HalfLine) : D.VCLM u = D.V u := rfl

@[simp]
theorem VSymmCLM_apply (f : lp (fun _ : I => ℂ) 2) : D.VSymmCLM f = D.V.symm f := rfl

/-- The seed rank-one operator `C = c |δ_0⟩⟨δ_0|` matching `primeJacobiSeedOp m` when `cfBudget m = c`. -/
noncomputable def seedOp (_D : SpectralDiagData I J c) : HalfLine →L[ℂ] HalfLine :=
  ((c : ℝ) : ℂ) •
    ((lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 0).comp (coordCLM 0))

theorem seedOp_apply (u : HalfLine) :
    D.seedOp u = (((c : ℝ) : ℂ) * u 0) • stdBasis 0 := by
  ext n
  change ((c : ℝ) : ℂ) * (lp.single (E := fun _ : ℕ => ℂ) 2 0 (u 0) n) =
    (((c : ℝ) : ℂ) * u 0) * (stdBasis 0 n)
  by_cases hn : n = 0
  · subst hn; simp [stdBasis]
  · simp [stdBasis, Pi.single_eq_of_ne hn]

/-- Each diagonal weight `d_t * x_t` is nonnegative and bounded by `c`. -/
theorem dx_nonneg (t : I) : 0 ≤ (D.d t : ℝ) * D.x t :=
  mul_nonneg (Nat.cast_nonneg _) (D.hx_pos t).le

theorem dx_le_c (t : I) : (D.d t : ℝ) * D.x t ≤ c :=
  (D.hsumm.le_tsum t fun _ _ => D.dx_nonneg _).trans_eq D.htsum

/-- The target diagonal operator `B' = diag(d_t x_t)` on `ℓ²(I, ℂ)`. -/
noncomputable def BDiagL2 : lp (fun _ : I => ℂ) 2 →L[ℂ] lp (fun _ : I => ℂ) 2 :=
  diagL2 (fun t => (((D.d t : ℝ) * D.x t : ℝ) : ℂ)) c D.hc_pos.le fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (D.dx_nonneg t)]
    exact D.dx_le_c t

/-- The pulled-back candidate `B = V⁻¹ B' V` on `HalfLine`. -/
noncomputable def BTarget : HalfLine →L[ℂ] HalfLine :=
  D.VSymmCLM.comp (D.BDiagL2.comp D.VCLM)

@[simp]
theorem V_BTarget_apply (u : HalfLine) (t : I) :
    D.V (D.BTarget u) t = (((D.d t : ℝ) * D.x t : ℝ) : ℂ) * D.V u t := by
  change D.V (D.V.symm (D.BDiagL2 (D.V u))) t = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem J_isSelfAdjoint : IsSelfAdjoint J := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u w
  change ⟪J u, w⟫_ℂ = ⟪u, J w⟫_ℂ
  rw [← D.V.inner_map_map (J u) w, ← D.V.inner_map_map u (J w),
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun t => ?_
  rw [D.hVJ u t, D.hVJ w t, RCLike.inner_apply, RCLike.inner_apply]
  change D.V w t * starRingEnd ℂ ((D.x t : ℂ) * D.V u t) =
    ((D.x t : ℂ) * D.V w t) * starRingEnd ℂ (D.V u t)
  rw [map_mul, Complex.conj_ofReal]
  ring

theorem norm_J_le_one : ‖J‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul, ← D.V.norm_map (J u), ← D.V.norm_map u]
  have hle := lp_norm_le_of_tsum_sq_le (x := D.V u) (y := D.V (J u)) zero_le_one (by
    rw [one_pow, one_mul]
    have h1 : Summable (fun t : I => ‖D.V u t‖ ^ 2) := by
      simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp (D.V u))
    have h2 : Summable (fun t : I => ‖D.V (J u) t‖ ^ 2) := by
      simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp (D.V (J u)))
    refine Summable.tsum_le_tsum (fun t => ?_) h2 h1
    rw [D.hVJ u t, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (D.hx_pos t)]
    have hsq : D.x t ^ 2 ≤ 1 := by nlinarith [D.hx_pos t, D.hx_lt t]
    nlinarith [sq_nonneg ‖D.V u t‖])
  rwa [one_mul] at hle

/-! ### Section 3: Commutator Characterization of `B` (PrimeJacobi §2.3) -/

/-- `J` and `BTarget` commute because both are diagonal in `V`. -/
theorem J_comp_BTarget : J.comp D.BTarget = D.BTarget.comp J := by
  apply ContinuousLinearMap.ext
  intro u
  apply D.V.injective
  ext t
  simp only [ContinuousLinearMap.comp_apply, D.hVJ, D.V_BTarget_apply]
  ring

/-- Helper: conjugation of any `T : ℓ²(I, ℂ) →L[ℂ] ℓ²(I, ℂ)` back to `HalfLine` is isometric. -/
private theorem norm_conj_V (T : lp (fun _ : I => ℂ) 2 →L[ℂ] lp (fun _ : I => ℂ) 2) :
    ‖D.VSymmCLM.comp (T.comp D.VCLM)‖ = ‖T‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun u => ?_
    change ‖D.V.symm (T (D.V u))‖ ≤ ‖T‖ * ‖u‖
    rw [D.V.symm.norm_map, ← D.V.norm_map u]
    exact T.le_opNorm (D.V u)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
    have h := (D.VSymmCLM.comp (T.comp D.VCLM)).le_opNorm (D.V.symm f)
    simpa [LinearIsometryEquiv.norm_map] using h

omit D in
/-- Coordinate evaluation `f ↦ f t` on `ℓ²(I, ℂ)`. -/
private noncomputable def coordI (t : I) : lp (fun _ : I => ℂ) 2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => f t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun f => by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) f t)

/-- Finite-square commutator solution `Y_F` on `ℓ²(I, ℂ)` solving
`J' Y_F - Y_F J' = P_F (C' - B') P_F` (PrimeJacobi §2.3). -/
private noncomputable def finiteCommSol [DecidableEq I] (F : Finset I) :
    lp (fun _ : I => ℂ) 2 →L[ℂ] lp (fun _ : I => ℂ) 2 :=
  let v := D.V (stdBasis 0)
  ∑ s ∈ F, ∑ t ∈ F,
    (if s = t then (0 : ℂ)
     else ((c : ℝ) : ℂ) * v s * starRingEnd ℂ (v t) / ((D.x s : ℂ) - (D.x t : ℂ))) •
      ((lp.singleContinuousLinearMap ℂ (fun _ : I => ℂ) 2 s).comp (coordI t))

omit D in
private theorem sum_lpI_apply {α : Type*} (s : Finset α) (f : α → lp (fun _ : I => ℂ) 2) (r : I) :
    (∑ a ∈ s, f a) r = ∑ a ∈ s, f a r := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]

private theorem finiteCommSol_apply [DecidableEq I] (F : Finset I)
    (f : lp (fun _ : I => ℂ) 2) (r : I) :
    D.finiteCommSol F f r =
      if r ∈ F then
        ∑ t ∈ F, (if r = t then (0 : ℂ)
          else ((c : ℝ) : ℂ) * D.V (stdBasis 0) r * starRingEnd ℂ (D.V (stdBasis 0) t) /
            ((D.x r : ℂ) - (D.x t : ℂ))) * f t
      else 0 := by
  unfold finiteCommSol
  rw [FunLike.coe_sum, Finset.sum_apply, sum_lpI_apply]
  have hinner : ∀ s ∈ F,
      (∑ t ∈ F,
        (if s = t then (0 : ℂ)
         else ((c : ℝ) : ℂ) * D.V (stdBasis 0) s * starRingEnd ℂ (D.V (stdBasis 0) t) /
           ((D.x s : ℂ) - (D.x t : ℂ))) •
          ((lp.singleContinuousLinearMap ℂ (fun _ : I => ℂ) 2 s).comp (coordI t))) f r =
      if s = r then
        ∑ t ∈ F, (if r = t then (0 : ℂ)
          else ((c : ℝ) : ℂ) * D.V (stdBasis 0) r * starRingEnd ℂ (D.V (stdBasis 0) t) /
            ((D.x r : ℂ) - (D.x t : ℂ))) * f t
      else 0 := by
    intro s _
    rw [FunLike.coe_sum, Finset.sum_apply, sum_lpI_apply]
    by_cases hsr : s = r
    · subst hsr
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hc : coordI t f = f t := rfl
      by_cases hst : s = t
      · simp only [hst, ↓reduceIte, smul_apply, ContinuousLinearMap.comp_apply, hc,
          lp.singleContinuousLinearMap_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          lp.single_apply_self, zero_mul]
      · simp only [hst, ↓reduceIte, smul_apply, ContinuousLinearMap.comp_apply, hc,
          lp.singleContinuousLinearMap_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          lp.single_apply_self]
    · simp only [hsr, ↓reduceIte]
      refine Finset.sum_eq_zero fun t _ => ?_
      have hrs : r ≠ s := Ne.symm hsr
      have hc : coordI t f = f t := rfl
      simp only [smul_apply, ContinuousLinearMap.comp_apply, hc,
        lp.singleContinuousLinearMap_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lp.single_apply_ne (E := fun _ : I => ℂ) 2 s _ hrs, mul_zero]
  rw [Finset.sum_congr rfl hinner]
  by_cases hr : r ∈ F
  · simp only [hr, ↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hsr; simp [hsr]
    · intro hnot; exact absurd hr hnot
  · simp only [hr, ↓reduceIte]
    refine Finset.sum_eq_zero fun s hs => ?_
    have hsr : s ≠ r := fun h => hr (h ▸ hs)
    simp [hsr]

/-- The diagonalized `J` on `ℓ²(I, ℂ)`. -/
private noncomputable def JDiagL2 : lp (fun _ : I => ℂ) 2 →L[ℂ] lp (fun _ : I => ℂ) 2 :=
  diagL2 (fun t => (D.x t : ℂ)) 1 zero_le_one fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (D.hx_pos t)]
    exact (D.hx_lt t).le

private theorem V_J_eq_JDiagL2 (u : HalfLine) :
    D.V (J u) = D.JDiagL2 (D.V u) := by
  ext t
  exact D.hVJ u t

/-- The diagonalized `seedOp` on `ℓ²(I, ℂ)`. -/
private noncomputable def CDiagL2 : lp (fun _ : I => ℂ) 2 →L[ℂ] lp (fun _ : I => ℂ) 2 :=
  D.VCLM.comp (D.seedOp.comp D.VSymmCLM)

private theorem CDiagL2_apply (f : lp (fun _ : I => ℂ) 2) (r : I) :
    D.CDiagL2 f r =
      ((c : ℝ) : ℂ) * ⟪D.V (stdBasis 0), f⟫_ℂ * D.V (stdBasis 0) r := by
  have h0 : D.V.symm f 0 = ⟪stdBasis 0, D.V.symm f⟫_ℂ := by
    simp [stdBasis, lp.inner_single_left]
  have hinner : ⟪stdBasis 0, D.V.symm f⟫_ℂ = ⟪D.V (stdBasis 0), f⟫_ℂ := by
    simpa using (D.V.inner_map_map (stdBasis 0) (D.V.symm f)).symm
  change D.V (D.seedOp (D.V.symm f)) r = _
  rw [D.seedOp_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, h0, hinner]

private theorem v0_mul_conj_eq_dx (r : I) :
    ((c : ℝ) : ℂ) * (D.V (stdBasis 0) r * starRingEnd ℂ (D.V (stdBasis 0) r)) =
      (((D.d r : ℝ) * D.x r : ℝ) : ℂ) := by
  rw [D.hV0 r, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (div_nonneg (D.dx_nonneg r) D.hc_pos.le),
    mul_div_cancel₀ _ D.hc_pos.ne']

/-- Exact finite-square commutator identity:
`(J' Y_F - Y_F J') f r = (if r ∈ F then ∑ t ∈ F, (c v_r v̄_t) f_t - (d_r x_r) f_r else 0)`. -/
private theorem finiteCommSol_comm [DecidableEq I] (F : Finset I)
    (f : lp (fun _ : I => ℂ) 2) (r : I) :
    (D.JDiagL2.comp (D.finiteCommSol F) - (D.finiteCommSol F).comp D.JDiagL2) f r =
      if r ∈ F then
        ((c : ℝ) : ℂ) * (∑ t ∈ F, starRingEnd ℂ (D.V (stdBasis 0) t) * f t) * D.V (stdBasis 0) r -
          (((D.d r : ℝ) * D.x r : ℝ) : ℂ) * f r
      else 0 := by
  rw [sub_apply, lp.coeFn_sub, Pi.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hJ : D.JDiagL2 (D.finiteCommSol F f) r = (D.x r : ℂ) * D.finiteCommSol F f r := rfl
  rw [hJ, D.finiteCommSol_apply F f r, D.finiteCommSol_apply F (D.JDiagL2 f) r]
  by_cases hr : r ∈ F
  · simp only [hr, ↓reduceIte]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ t ∈ F,
        (D.x r : ℂ) *
            ((if r = t then (0 : ℂ)
              else ((c : ℝ) : ℂ) * D.V (stdBasis 0) r * starRingEnd ℂ (D.V (stdBasis 0) t) /
                ((D.x r : ℂ) - (D.x t : ℂ))) * f t) -
          (if r = t then (0 : ℂ)
           else ((c : ℝ) : ℂ) * D.V (stdBasis 0) r * starRingEnd ℂ (D.V (stdBasis 0) t) /
             ((D.x r : ℂ) - (D.x t : ℂ))) * ((D.x t : ℂ) * f t) =
        if r = t then 0
        else ((c : ℝ) : ℂ) * (starRingEnd ℂ (D.V (stdBasis 0) t) * f t) * D.V (stdBasis 0) r := by
      intro t _
      by_cases hrt : r = t
      · simp [hrt]
      · simp only [hrt, ↓reduceIte]
        have hne : (D.x r : ℂ) - (D.x t : ℂ) ≠ 0 := by
          intro h0
          have hxr : D.x r = D.x t := Complex.ofReal_injective (sub_eq_zero.mp h0)
          exact hrt (D.hx_inj hxr)
        field_simp [hne]
    have hdiag : ∀ t ∈ F, D.JDiagL2 f t = (D.x t : ℂ) * f t := fun t _ => rfl
    have hrewrite :
        ∑ t ∈ F,
          ((D.x r : ℂ) *
              ((if r = t then (0 : ℂ)
                else ((c : ℝ) : ℂ) * D.V (stdBasis 0) r * starRingEnd ℂ (D.V (stdBasis 0) t) /
                  ((D.x r : ℂ) - (D.x t : ℂ))) * f t) -
            (if r = t then (0 : ℂ)
             else ((c : ℝ) : ℂ) * D.V (stdBasis 0) r * starRingEnd ℂ (D.V (stdBasis 0) t) /
               ((D.x r : ℂ) - (D.x t : ℂ))) * D.JDiagL2 f t) =
        ∑ t ∈ F,
          if r = t then (0 : ℂ)
          else ((c : ℝ) : ℂ) * (starRingEnd ℂ (D.V (stdBasis 0) t) * f t) * D.V (stdBasis 0) r :=
      Finset.sum_congr rfl fun t ht => by rw [hdiag t ht]; exact hterm t ht
    rw [hrewrite]
    have hsplit :
        (∑ t ∈ F, ((c : ℝ) : ℂ) * (starRingEnd ℂ (D.V (stdBasis 0) t) * f t) * D.V (stdBasis 0) r) =
        (∑ t ∈ F,
          if r = t then (0 : ℂ)
          else ((c : ℝ) : ℂ) * (starRingEnd ℂ (D.V (stdBasis 0) t) * f t) * D.V (stdBasis 0) r) +
        (((D.d r : ℝ) * D.x r : ℝ) : ℂ) * f r := by
      rw [← Finset.sum_erase_add _ _ hr]
      have h1 :
          (∑ t ∈ F,
            if r = t then (0 : ℂ)
            else ((c : ℝ) : ℂ) * (starRingEnd ℂ (D.V (stdBasis 0) t) * f t) * D.V (stdBasis 0) r) =
          ∑ t ∈ F.erase r,
            ((c : ℝ) : ℂ) * (starRingEnd ℂ (D.V (stdBasis 0) t) * f t) * D.V (stdBasis 0) r := by
        rw [← Finset.sum_erase_add _ _ hr]
        simp only [↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hne : r ≠ t := (Finset.mem_erase.mp ht).1.symm
        simp only [hne, ↓reduceIte]
      rw [h1]
      congr 1
      calc
        ((c : ℝ) : ℂ) * (starRingEnd ℂ (D.V (stdBasis 0) r) * f r) * D.V (stdBasis 0) r
          = ((c : ℝ) : ℂ) * (D.V (stdBasis 0) r * starRingEnd ℂ (D.V (stdBasis 0) r)) * f r := by ring
        _ = (((D.d r : ℝ) * D.x r : ℝ) : ℂ) * f r := by rw [D.v0_mul_conj_eq_dx r]
    rw [Finset.mul_sum, Finset.sum_mul]
    linear_combination -hsplit
  · simp [hr]

/-- **Existence in `DirectSpectrum (8)`:** `IsCommutatorLimit J D.seedOp D.BTarget`. -/
theorem isCommutatorLimit_BTarget : IsCommutatorLimit J D.seedOp D.BTarget := by
  classical
  refine ⟨D.J_comp_BTarget, ?_⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  let v : lp (fun _ : I => ℂ) 2 := D.V (stdBasis 0)
  have hv_norm : ‖v‖ = 1 := by
    rw [D.V.norm_map]
    simp [stdBasis]
  have hv_sq : Summable (fun t : I => ‖v t‖ ^ 2) := by
    simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp v)
  have hδ_pos : 0 < min (ε / (6 * c)) 1 :=
    lt_min (div_pos hε (by linarith [D.hc_pos])) zero_lt_one
  set δ : ℝ := min (ε / (6 * c)) 1
  have hδ_sq_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
  have hhasSum : Tendsto (fun s : Finset I => ∑ b ∈ s, ‖v b‖ ^ 2) atTop
      (𝓝 (∑' b : I, ‖v b‖ ^ 2)) := hv_sq.hasSum
  obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp hhasSum (δ ^ 2) hδ_sq_pos
  have htail_sq : (∑' t : I, if t ∈ F then (0 : ℝ) else ‖v t‖ ^ 2) < δ ^ 2 := by
    have hsplit : (∑ t ∈ F, ‖v t‖ ^ 2) + (∑' t : I, if t ∈ F then (0 : ℝ) else ‖v t‖ ^ 2) =
        ∑' t : I, ‖v t‖ ^ 2 := by
      have h1 : Summable (fun t : I => if t ∈ F then ‖v t‖ ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := F) fun t ht => by simp [ht]
      have h2 : Summable (fun t : I => if t ∈ F then (0 : ℝ) else ‖v t‖ ^ 2) :=
        Summable.of_nonneg_of_le (fun t => by split_ifs; exact le_rfl; exact sq_nonneg _)
          (fun t => by split_ifs; exact sq_nonneg _; exact le_rfl) hv_sq
      have hadd := h1.tsum_add h2
      have hFsum : (∑' t : I, if t ∈ F then ‖v t‖ ^ 2 else 0) = ∑ t ∈ F, ‖v t‖ ^ 2 := by
        rw [tsum_eq_sum (s := F) fun t ht => by simp [ht]]
        exact Finset.sum_congr rfl fun t ht => by simp [ht]
      rw [hFsum] at hadd
      rw [← hadd]
      refine tsum_congr fun t => ?_
      by_cases ht : t ∈ F <;> simp [ht]
    have hdist := hF F Finset.Subset.rfl
    rw [Real.dist_eq, abs_of_nonpos] at hdist
    · linarith
    · linarith [hv_sq.sum_le_tsum F (fun _ _ => sq_nonneg _)]
  -- Define the tail vector `vTail = (1 - P_F) v` and head vector `vHead = P_F v`.
  let vTail : lp (fun _ : I => ℂ) 2 :=
    ⟨fun t => if t ∈ F then 0 else v t, by
      apply memℓp_two_of_summable_sq
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun t => ?_) hv_sq
      by_cases ht : t ∈ F <;> simp [ht]⟩
  let vHead : lp (fun _ : I => ℂ) 2 :=
    ⟨fun t => if t ∈ F then v t else 0, by
      apply memℓp_two_of_summable_sq
      exact summable_of_ne_finset_zero (s := F) fun t ht => by simp [ht]⟩
  have hvTail_norm_le : ‖vTail‖ ≤ δ := by
    have hsq : ‖vTail‖ ^ 2 ≤ δ ^ 2 := by
      rw [lp_norm_sq_eq_tsum vTail]
      have heq : (∑' t : I, ‖vTail t‖ ^ 2) = ∑' t : I, if t ∈ F then (0 : ℝ) else ‖v t‖ ^ 2 := by
        refine tsum_congr fun t => ?_
        change ‖if t ∈ F then (0 : ℂ) else v t‖ ^ 2 = _
        by_cases ht : t ∈ F <;> simp [ht]
      rw [heq]
      exact htail_sq.le
    nlinarith [norm_nonneg vTail, hδ_pos]
  have hvHead_norm_le : ‖vHead‖ ≤ 1 := by
    have hsq : ‖vHead‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [lp_norm_sq_eq_tsum vHead, lp_norm_sq_eq_tsum v]
      have hs1 : Summable (fun t : I => ‖vHead t‖ ^ 2) := by
        simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp vHead)
      refine Summable.tsum_le_tsum (fun t => ?_) hs1 hv_sq
      change ‖if t ∈ F then v t else 0‖ ^ 2 ≤ ‖v t‖ ^ 2
      by_cases ht : t ∈ F <;> simp [ht]
    rw [hv_norm, one_pow] at hsq
    nlinarith [norm_nonneg vHead]
  let Y : HalfLine →L[ℂ] HalfLine :=
    D.VSymmCLM.comp ((D.finiteCommSol F).comp D.VCLM)
  refine ⟨J.comp Y - Y.comp J, ⟨Y, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  -- Conjugate `(seedOp - BTarget) - (J Y - Y J)` to `ℓ²(I, ℂ)` via `V`.
  have hconj :
      (D.seedOp - D.BTarget) - (J.comp Y - Y.comp J) =
        D.VSymmCLM.comp
          (((D.CDiagL2 - D.BDiagL2) -
            (D.JDiagL2.comp (D.finiteCommSol F) - (D.finiteCommSol F).comp D.JDiagL2)).comp
            D.VCLM) := by
    apply ContinuousLinearMap.ext
    intro u
    apply D.V.injective
    have hLHS :
        D.V (((D.seedOp - D.BTarget) - (J.comp Y - Y.comp J)) u) =
        D.V (D.seedOp u) - D.V (D.BTarget u) -
          (D.V (J (Y u)) - D.V (Y (J u))) := by
      simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
    have hRHS :
        D.V ((D.VSymmCLM.comp
          (((D.CDiagL2 - D.BDiagL2) -
            (D.JDiagL2.comp (D.finiteCommSol F) - (D.finiteCommSol F).comp D.JDiagL2)).comp
            D.VCLM)) u) =
        D.CDiagL2 (D.V u) - D.BDiagL2 (D.V u) -
          (D.JDiagL2 (D.finiteCommSol F (D.V u)) - D.finiteCommSol F (D.JDiagL2 (D.V u))) := by
      simp only [ContinuousLinearMap.comp_apply, VCLM_apply, VSymmCLM_apply,
        LinearIsometryEquiv.apply_symm_apply, sub_apply]
    rw [hLHS, hRHS, D.V_J_eq_JDiagL2 (Y u)]
    have h1 : D.CDiagL2 (D.V u) = D.V (D.seedOp u) := by
      simp [CDiagL2]
    have h2 : D.BDiagL2 (D.V u) = D.V (D.BTarget u) := by
      simp [BTarget]
    have h3 : D.V (Y u) = D.finiteCommSol F (D.V u) := by
      simp [Y]
    have h4 : D.V (Y (J u)) = D.finiteCommSol F (D.JDiagL2 (D.V u)) := by
      simp [Y, D.V_J_eq_JDiagL2 u]
    rw [h1, h2, h3, h4]
  rw [hconj, D.norm_conj_V]
  -- Bound the operator norm on `ℓ²(I, ℂ)` directly by splitting `C' - P_F C' P_F` and `B' - P_F B' P_F`.
  set E_op := (D.CDiagL2 - D.BDiagL2) -
    (D.JDiagL2.comp (D.finiteCommSol F) - (D.finiteCommSol F).comp D.JDiagL2)
  have h3cδ : 0 ≤ 3 * c * δ := by nlinarith [D.hc_pos, hδ_pos]
  have hcδ : 0 ≤ c * δ := (mul_pos D.hc_pos hδ_pos).le
  have hE_bound : ‖E_op‖ ≤ 3 * c * δ := by
    refine ContinuousLinearMap.opNorm_le_bound _ h3cδ fun f => ?_
    -- Split `E_op f = w1 + w2 + w3` where:
    -- `w1 = c ⟪vTail, f⟫ • v`, `w2 = c ⟪vHead, f⟫ • vTail`, `w3 = -(1 - P_F) B' f`.
    let w1 : lp (fun _ : I => ℂ) 2 := (((c : ℝ) : ℂ) * ⟪vTail, f⟫_ℂ) • v
    let w2 : lp (fun _ : I => ℂ) 2 := (((c : ℝ) : ℂ) * ⟪vHead, f⟫_ℂ) • vTail
    let w3 : lp (fun _ : I => ℂ) 2 :=
      ⟨fun r => if r ∈ F then 0 else -(((D.d r : ℝ) * D.x r : ℝ) : ℂ) * f r, by
        apply memℓp_two_of_summable_sq
        have hf : Summable (fun r : I => ‖f r‖ ^ 2) := by
          simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp f)
        refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun r => ?_) (hf.mul_left (c ^ 2))
        by_cases hr : r ∈ F
        · simp [hr, mul_nonneg (sq_nonneg c) (sq_nonneg ‖f r‖)]
        · simp only [hr, ↓reduceIte, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            mul_pow, abs_of_nonneg (Nat.cast_nonneg (D.d r) : (0 : ℝ) ≤ (D.d r : ℝ)),
            abs_of_pos (D.hx_pos r)]
          have hsq : (D.d r : ℝ) ^ 2 * D.x r ^ 2 ≤ c ^ 2 := by
            have h1 := D.dx_nonneg r
            have h2 := D.dx_le_c r
            nlinarith
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)⟩
    have hsplit_f : E_op f = w1 + w2 + w3 := by
      ext r
      have hinner_split : ⟪v, f⟫_ℂ = ⟪vHead, f⟫_ℂ + ⟪vTail, f⟫_ℂ := by
        have hv_eq : v = vHead + vTail := by
          ext t
          change v t = (if t ∈ F then v t else 0) + (if t ∈ F then 0 else v t)
          by_cases ht : t ∈ F <;> simp [ht]
        rw [hv_eq, inner_add_left]
      have hhead_inner : ⟪vHead, f⟫_ℂ = ∑ t ∈ F, starRingEnd ℂ (v t) * f t := by
        rw [lp.inner_eq_tsum]
        rw [tsum_eq_sum (s := F)]
        · refine Finset.sum_congr rfl fun t ht => ?_
          change f t * starRingEnd ℂ (if t ∈ F then v t else 0) = _
          simp [ht, mul_comm]
        · intro t ht
          change f t * starRingEnd ℂ (if t ∈ F then v t else 0) = 0
          simp [ht]
      have hcomm := D.finiteCommSol_comm F f r
      have hE_r : E_op f r =
          (D.CDiagL2 f r - D.BDiagL2 f r) -
            (D.JDiagL2.comp (D.finiteCommSol F) - (D.finiteCommSol F).comp D.JDiagL2) f r := rfl
      rw [hE_r, hcomm, D.CDiagL2_apply, BDiagL2, diagL2_apply]
      change (((c : ℝ) : ℂ) * ⟪v, f⟫_ℂ * v r - (((D.d r : ℝ) * D.x r : ℝ) : ℂ) * f r) -
          (if r ∈ F then
            ((c : ℝ) : ℂ) * (∑ t ∈ F, starRingEnd ℂ (v t) * f t) * v r -
              (((D.d r : ℝ) * D.x r : ℝ) : ℂ) * f r
          else 0) =
        (((c : ℝ) : ℂ) * ⟪vTail, f⟫_ℂ) * v r +
          (((c : ℝ) : ℂ) * ⟪vHead, f⟫_ℂ) * (if r ∈ F then 0 else v r) +
          (if r ∈ F then 0 else -(((D.d r : ℝ) * D.x r : ℝ) : ℂ) * f r)
      rw [hinner_split, hhead_inner]
      by_cases hr : r ∈ F <;> simp [hr] <;> ring
    have hw1 : ‖w1‖ ≤ c * δ * ‖f‖ := by
      dsimp only [w1]
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos D.hc_pos,
        hv_norm, mul_one]
      calc
        c * ‖⟪vTail, f⟫_ℂ‖ ≤ c * (‖vTail‖ * ‖f‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) D.hc_pos.le
        _ ≤ c * (δ * ‖f‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvTail_norm_le (norm_nonneg f)) D.hc_pos.le
        _ = c * δ * ‖f‖ := by ring
    have hw2 : ‖w2‖ ≤ c * δ * ‖f‖ := by
      dsimp only [w2]
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos D.hc_pos]
      have h1 : ‖⟪vHead, f⟫_ℂ‖ ≤ ‖f‖ := by
        calc
          ‖⟪vHead, f⟫_ℂ‖ ≤ ‖vHead‖ * ‖f‖ := norm_inner_le_norm _ _
          _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hvHead_norm_le (norm_nonneg f)
          _ = ‖f‖ := one_mul _
      calc
        c * ‖⟪vHead, f⟫_ℂ‖ * ‖vTail‖ ≤ c * ‖f‖ * δ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 D.hc_pos.le) hvTail_norm_le
            (norm_nonneg _) (mul_nonneg D.hc_pos.le (norm_nonneg f))
        _ = c * δ * ‖f‖ := by ring
    have hw3 : ‖w3‖ ≤ c * δ * ‖f‖ := by
      refine lp_norm_le_of_tsum_sq_le hcδ ?_
      have hf : Summable (fun r : I => ‖f r‖ ^ 2) := by
        simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp f)
      have hw3s : Summable (fun r : I => ‖w3 r‖ ^ 2) := by
        simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp w3)
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun r => ?_) hw3s (hf.mul_left ((c * δ) ^ 2))
      by_cases hr : r ∈ F
      · change ‖if r ∈ F then (0 : ℂ) else _‖ ^ 2 ≤ _
        simp [hr, mul_nonneg (sq_nonneg (c * δ)) (sq_nonneg ‖f r‖)]
      · change ‖if r ∈ F then (0 : ℂ) else -(((D.d r : ℝ) * D.x r : ℝ) : ℂ) * f r‖ ^ 2 ≤ _
        simp only [hr, ↓reduceIte, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, abs_of_nonneg (Nat.cast_nonneg (D.d r) : (0 : ℝ) ≤ (D.d r : ℝ)),
          abs_of_pos (D.hx_pos r)]
        -- Since `r ∉ F`, `(d r * x r) / c = ‖v r‖^2 ≤ ‖vTail‖^2 ≤ δ^2 ≤ δ`!
        have hvr : (D.d r : ℝ) * D.x r / c = ‖vTail r‖ ^ 2 := by
          have h1 : ‖vTail r‖ = ‖v r‖ := by
            change ‖if r ∈ F then (0 : ℂ) else v r‖ = ‖v r‖
            simp [hr]
          rw [h1, D.hV0 r, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg (D.dx_nonneg r) D.hc_pos.le)]
        have hvTail_r : ‖vTail r‖ ^ 2 ≤ δ ^ 2 := by
          have h1 : ‖vTail r‖ ≤ ‖vTail‖ := lp.norm_apply_le_norm (by norm_num) vTail r
          have h2 : ‖vTail r‖ ≤ δ := h1.trans hvTail_norm_le
          nlinarith [norm_nonneg (vTail r), hδ_pos]
        have hδ_le1 : δ ≤ 1 := min_le_right _ _
        have hdx_le : (D.d r : ℝ) * D.x r ≤ c * δ := by
          have h1 : (D.d r : ℝ) * D.x r ≤ c * δ ^ 2 := by
            rw [← div_le_iff₀' D.hc_pos, hvr]
            exact hvTail_r
          have h2 : δ ^ 2 ≤ δ := by nlinarith [hδ_pos, hδ_le1]
          nlinarith [D.hc_pos]
        have hsq : (D.d r : ℝ) ^ 2 * D.x r ^ 2 ≤ c ^ 2 * δ ^ 2 := by
          have h1 := D.dx_nonneg r
          nlinarith
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have htri1 : ‖w1 + w2 + w3‖ ≤ ‖w1 + w2‖ + ‖w3‖ := norm_add_le (w1 + w2) w3
    have htri2 : ‖w1 + w2‖ ≤ ‖w1‖ + ‖w2‖ := norm_add_le w1 w2
    rw [hsplit_f]
    linarith [htri1, htri2, hw1, hw2, hw3]
  have hδ_bound : 3 * c * δ ≤ ε / 2 := by
    have h1 : δ ≤ ε / (6 * c) := min_le_left _ _
    have h2 : 3 * c * δ ≤ 3 * c * (ε / (6 * c)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith [D.hc_pos])
    have h3 : 3 * c * (ε / (6 * c)) = ε / 2 := by
      field_simp [D.hc_pos.ne']
      ring
    linarith
  exact (hE_bound.trans hδ_bound).trans_lt (half_lt_self hε)

/-- **Uniqueness in `DirectSpectrum (8)`:** every solution of `IsCommutatorLimit J D.seedOp B'` equals `D.BTarget`. -/
theorem isCommutatorLimit_unique {B' : HalfLine →L[ℂ] HalfLine}
    (hB' : IsCommutatorLimit J D.seedOp B') : B' = D.BTarget := by
  classical
  -- Show `⟪δ_s, V (B' (V⁻¹ δ_t))⟫ = ⟪δ_s, BDiagL2 δ_t⟫` for all `s, t : I`.
  let e : I → HalfLine := fun t => D.V.symm (lp.single (E := fun _ : I => ℂ) 2 t 1)
  have hJe : ∀ t : I, J (e t) = (D.x t : ℂ) • e t := fun t => by
    apply D.V.injective
    ext s
    rw [D.hVJ, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    simp only [e, LinearIsometryEquiv.apply_symm_apply]
    by_cases hts : t = s
    · subst hts; simp
    · simp [Pi.single_eq_of_ne (Ne.symm hts)]
  have hmatrix : ∀ s t : I, ⟪e s, B' (e t)⟫_ℂ = ⟪e s, D.BTarget (e t)⟫_ℂ := by
    intro s t
    by_cases hst : s = t
    · subst hst
      -- Diagonal entry: `⟪e s, (J Y - Y J) (e s)⟫ = 0` for all `Y`, hence by continuity
      -- `⟪e s, (C - B') (e s)⟫ = 0`.
      let φ : (HalfLine →L[ℂ] HalfLine) → ℂ := fun T => ⟪e s, T (e s)⟫_ℂ
      have hφ_cont : Continuous φ :=
        (continuous_const.inner (ContinuousLinearMap.apply ℂ HalfLine (e s)).continuous)
      have hφ_zero_on : ∀ T ∈ {T : HalfLine →L[ℂ] HalfLine |
          ∃ Y : HalfLine →L[ℂ] HalfLine, T = J.comp Y - Y.comp J}, φ T = 0 := by
        rintro T ⟨Y, rfl⟩
        change ⟪e s, J (Y (e s)) - Y (J (e s))⟫_ℂ = 0
        rw [inner_sub_right, hJe s, map_smul, inner_smul_right]
        have hsym : ⟪e s, J (Y (e s))⟫_ℂ = ⟪J (e s), Y (e s)⟫_ℂ :=
          ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp D.J_isSelfAdjoint) (e s) (Y (e s))).symm
        rw [hsym, hJe s, inner_smul_left, Complex.conj_ofReal]
        ring
      have hclosed : IsClosed {T : HalfLine →L[ℂ] HalfLine | φ T = 0} :=
        isClosed_eq hφ_cont continuous_const
      have hsub : closure {T : HalfLine →L[ℂ] HalfLine |
          ∃ Y : HalfLine →L[ℂ] HalfLine, T = J.comp Y - Y.comp J} ⊆
          {T : HalfLine →L[ℂ] HalfLine | φ T = 0} :=
        closure_minimal hφ_zero_on hclosed
      have hCB' : φ (D.seedOp - B') = 0 := hsub hB'.2
      have hCBt : φ (D.seedOp - D.BTarget) = 0 := hsub D.isCommutatorLimit_BTarget.2
      change ⟪e s, (D.seedOp - B') (e s)⟫_ℂ = 0 at hCB'
      change ⟪e s, (D.seedOp - D.BTarget) (e s)⟫_ℂ = 0 at hCBt
      rw [sub_apply, inner_sub_right, sub_eq_zero] at hCB' hCBt
      exact hCB'.symm.trans hCBt
    · -- Off-diagonal entry (`s ≠ t`): `J B' = B' J` forces `(x_s - x_t) ⟪e s, B' (e t)⟫ = 0`.
      have hcomm := congrArg (fun T : HalfLine →L[ℂ] HalfLine => ⟪e s, T (e t)⟫_ℂ) hB'.1
      change ⟪e s, J (B' (e t))⟫_ℂ = ⟪e s, B' (J (e t))⟫_ℂ at hcomm
      have hsym : ⟪e s, J (B' (e t))⟫_ℂ = ⟪J (e s), B' (e t)⟫_ℂ :=
        ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp D.J_isSelfAdjoint) (e s) (B' (e t))).symm
      rw [hsym, hJe s, hJe t, inner_smul_left, map_smul, inner_smul_right,
        Complex.conj_ofReal] at hcomm
      have hfac : ((D.x s : ℂ) - (D.x t : ℂ)) * ⟪e s, B' (e t)⟫_ℂ = 0 := by
        linear_combination hcomm
      have hne : (D.x s : ℂ) - (D.x t : ℂ) ≠ 0 := by
        intro h0
        exact hst (D.hx_inj (Complex.ofReal_injective (sub_eq_zero.mp h0)))
      have h0 : ⟪e s, B' (e t)⟫_ℂ = 0 := (mul_eq_zero.mp hfac).resolve_left hne
      have h0' : ⟪e s, D.BTarget (e t)⟫_ℂ = 0 := by
        rw [← D.V.inner_map_map]
        simp only [e, LinearIsometryEquiv.apply_symm_apply, lp.inner_single_left,
          D.V_BTarget_apply]
        simp [Pi.single_eq_of_ne hst]
      rw [h0, h0']
  -- Reconstruct `B' = D.BTarget` from equality of all matrix entries in the orthonormal basis `e`.
  apply ContinuousLinearMap.ext
  intro u
  apply D.V.injective
  ext s
  have hcoord : ∀ (T : HalfLine →L[ℂ] HalfLine) (w : HalfLine),
      D.V (T w) s = ⟪e s, T w⟫_ℂ := fun T w => by
    rw [← D.V.inner_map_map]
    simp [e, lp.inner_single_left]
  rw [hcoord B' u, hcoord D.BTarget u]
  -- Expand `u` via `V u = ∑' t, (V u t) • δ_t` using inner product continuity.
  have hadj : ⟪e s, B' u⟫_ℂ = ⟪ContinuousLinearMap.adjoint B' (e s), u⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_left B' u (e s)).symm
  have hadj' : ⟪e s, D.BTarget u⟫_ℂ = ⟪ContinuousLinearMap.adjoint D.BTarget (e s), u⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_left D.BTarget u (e s)).symm
  rw [hadj, hadj']
  congr 1
  apply D.V.injective
  ext t
  have h1 : D.V (ContinuousLinearMap.adjoint B' (e s)) t =
      starRingEnd ℂ ⟪e s, B' (e t)⟫_ℂ := by
    have hc : D.V (ContinuousLinearMap.adjoint B' (e s)) t =
        ⟪e t, ContinuousLinearMap.adjoint B' (e s)⟫_ℂ := by
      rw [← D.V.inner_map_map]; simp [e, lp.inner_single_left]
    rw [hc, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
  have h2 : D.V (ContinuousLinearMap.adjoint D.BTarget (e s)) t =
      starRingEnd ℂ ⟪e s, D.BTarget (e t)⟫_ℂ := by
    have hc : D.V (ContinuousLinearMap.adjoint D.BTarget (e s)) t =
        ⟪e t, ContinuousLinearMap.adjoint D.BTarget (e s)⟫_ℂ := by
      rw [← D.V.inner_map_map]; simp [e, lp.inner_single_left]
    rw [hc, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
  rw [h1, h2, hmatrix s t]

/-- **Main Commutator Theorem:** `commutatorAvg J D.seedOp = D.BTarget`. -/
theorem commutatorAvg_eq_BTarget : commutatorAvg J D.seedOp = D.BTarget :=
  commutatorAvg_eq_of_unique D.isCommutatorLimit_BTarget fun _ h => D.isCommutatorLimit_unique h

theorem V_commutatorAvg_apply (u : HalfLine) (t : I) :
    D.V (commutatorAvg J D.seedOp u) t = (((D.d t : ℝ) * D.x t : ℝ) : ℂ) * D.V u t := by
  rw [D.commutatorAvg_eq_BTarget, D.V_BTarget_apply]

/-! ### Section 4: Square-Root-Free Closed Grade Spaces (PrimeJacobi §2.4) -/

theorem ker_J_eq_bot : LinearMap.ker (J : HalfLine →ₗ[ℂ] HalfLine) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro u hu
  apply D.V.injective
  rw [map_zero]
  ext t
  have h0 : D.V (J u) t = 0 := by
    have : J u = 0 := hu
    rw [this, map_zero]; rfl
  rw [D.hVJ u t] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr (D.hx_pos t).ne')

theorem gradeSpaceOne_eq_top : gradeSpaceOne J = ⊤ := by
  rw [gradeSpaceOne, D.ker_J_eq_bot, Submodule.bot_orthogonal_eq_top]

/-- Exact diagonal action of `D_j = (j - 1/2) J - B`. -/
theorem V_gradeDiffOp_apply (j : ℕ) (u : HalfLine) (t : I) :
    D.V (gradeDiffOp J (commutatorAvg J D.seedOp) j u) t =
      (((((j : ℝ) - 1 / 2 - (D.d t : ℝ)) * D.x t : ℝ) : ℂ)) * D.V u t := by
  rw [gradeDiffOp, sub_apply, smul_apply,
    map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, D.hVJ u t, D.V_commutatorAvg_apply u t]
  push_cast
  ring

/-- **Main Closed Grade Space Theorem (PrimeJacobi §2.4, no square roots):**
For every `j ≥ 1`, `u ∈ gradeSpace J B j` if and only if `(V u) t = 0` for all `t` with `d t < j`. -/
theorem mem_gradeSpace_iff (j : ℕ) (hj : 1 ≤ j) (u : HalfLine) :
    u ∈ gradeSpace J (commutatorAvg J D.seedOp) j ↔ ∀ t : I, D.d t < j → D.V u t = 0 := by
  classical
  unfold gradeSpace
  by_cases hj1 : j ≤ 1
  · have hjeq : j = 1 := by omega
    subst hjeq
    simp only [le_rfl, ↓reduceIte, D.gradeSpaceOne_eq_top, Submodule.mem_top, true_iff]
    intro t ht
    exact absurd ht (by have := D.hd_pos t; omega)
  · simp only [hj1, ↓reduceIte, D.gradeSpaceOne_eq_top, top_inf_eq]
    constructor
    · intro hu t ht
      let μ : ℝ := ((j : ℝ) - 1 / 2 - (D.d t : ℝ)) * D.x t
      have hμ_pos : 0 < μ := by
        have hdt : (D.d t : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast ht
        have hdiff : (1 / 2 : ℝ) ≤ (j : ℝ) - 1 / 2 - (D.d t : ℝ) := by linarith
        exact mul_pos (by linarith) (D.hx_pos t)
      let et : HalfLine := D.V.symm (lp.single (E := fun _ : I => ℂ) 2 t 1)
      have het_ker : et ∈ LinearMap.ker
          (((gradeDiffOp J (commutatorAvg J D.seedOp) j -
            ((μ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ HalfLine) : HalfLine →L[ℂ] HalfLine) :
            HalfLine →ₗ[ℂ] HalfLine) := by
        rw [LinearMap.mem_ker]
        apply D.V.injective
        rw [map_zero]
        ext s
        change D.V (gradeDiffOp J (commutatorAvg J D.seedOp) j et - ((μ : ℝ) : ℂ) • et) s = 0
        rw [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, D.V_gradeDiffOp_apply j et s]
        by_cases hts : t = s
        · subst hts
          simp only [et, LinearIsometryEquiv.apply_symm_apply, lp.single_apply_self, mul_one, μ]
          ring
        · simp [et, LinearIsometryEquiv.apply_symm_apply, Pi.single_eq_of_ne (Ne.symm hts)]
      have het_span : et ∈ Submodule.span ℂ
          (⋃ (μ' : ℝ) (_ : 0 < μ'),
            (LinearMap.ker (((gradeDiffOp J (commutatorAvg J D.seedOp) j -
              ((μ' : ℝ) : ℂ) • ContinuousLinearMap.id ℂ HalfLine) : HalfLine →L[ℂ] HalfLine) :
              HalfLine →ₗ[ℂ] HalfLine) : Set HalfLine)) := by
        apply Submodule.subset_span
        rw [Set.mem_iUnion₂]
        exact ⟨μ, hμ_pos, het_ker⟩
      have horth : ⟪et, u⟫_ℂ = 0 := (Submodule.mem_orthogonal _ u).mp hu et het_span
      rw [← D.V.inner_map_map] at horth
      simpa [et, lp.inner_single_left] using horth
    · intro hu
      rw [Submodule.mem_orthogonal]
      intro w hw
      refine Submodule.span_induction (p := fun x _ => ⟪x, u⟫_ℂ = 0)
        (fun x hx => ?_) (by simp) (fun x y _ _ hx hy => by rw [inner_add_left, hx, hy, add_zero])
        (fun a x _ hx => by rw [inner_smul_left, hx, mul_zero]) hw
      rw [Set.mem_iUnion₂] at hx
      rcases hx with ⟨μ, hμ_pos, hx_ker⟩
      rw [← D.V.inner_map_map, lp.inner_eq_tsum]
      have hterm0 : ∀ t : I, ⟪D.V x t, D.V u t⟫_ℂ = 0 := by
        intro t
        by_cases hdt : D.d t < j
        · rw [hu t hdt, inner_zero_right]
        · have hge : j ≤ D.d t := Nat.le_of_not_lt hdt
          have hdt_real : (j : ℝ) ≤ (D.d t : ℝ) := by exact_mod_cast hge
          have hcoef_neg : ((j : ℝ) - 1 / 2 - (D.d t : ℝ)) * D.x t - μ < 0 := by
            have h1 : (j : ℝ) - 1 / 2 - (D.d t : ℝ) ≤ -(1 / 2 : ℝ) := by linarith
            nlinarith [D.hx_pos t, hμ_pos]
          have h0 : D.V (gradeDiffOp J (commutatorAvg J D.seedOp) j x - ((μ : ℝ) : ℂ) • x) t = 0 := by
            have hker : gradeDiffOp J (commutatorAvg J D.seedOp) j x - ((μ : ℝ) : ℂ) • x = 0 := hx_ker
            rw [hker, map_zero]; rfl
          rw [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, D.V_gradeDiffOp_apply j x t] at h0
          have hfac : (((((j : ℝ) - 1 / 2 - (D.d t : ℝ)) * D.x t - μ : ℝ) : ℂ)) * D.V x t = 0 := by
            push_cast at h0 ⊢
            linear_combination h0
          have hxt0 : D.V x t = 0 :=
            (mul_eq_zero.mp hfac).resolve_left (Complex.ofReal_ne_zero.mpr hcoef_neg.ne)
          rw [hxt0, inner_zero_left]
      rw [tsum_congr hterm0, tsum_zero]

/-- Every grade space `E_{g+1}` is invariant under `J`. -/
theorem J_mem_gradeSpace (g : ℕ) (u : HalfLine)
    (hu : u ∈ gradeSpace J (commutatorAvg J D.seedOp) (g + 1)) :
    J u ∈ gradeSpace J (commutatorAvg J D.seedOp) (g + 1) := by
  rw [D.mem_gradeSpace_iff (g + 1) (Nat.succ_pos g)] at hu ⊢
  intro t ht
  rw [D.hVJ u t, hu t ht, mul_zero]

/-- **Multiplicity Fixture (PrimeJacobi §2.4):**
A basis vector at site `t` with multiplicity `d t` lies in `gradeSpace J B j` (`j ≥ 1`)
if and only if `j ≤ d t`. In particular `d t = 1, 2, 3` survive in exactly grades
`1`, `{1, 2}`, and `{1, 2, 3}` respectively. -/
theorem basis_mem_gradeSpace_iff [DecidableEq I] (t : I) (j : ℕ) (hj : 1 ≤ j) :
    D.V.symm (lp.single (E := fun _ : I => ℂ) 2 t 1) ∈
      gradeSpace J (commutatorAvg J D.seedOp) j ↔ j ≤ D.d t := by
  rw [D.mem_gradeSpace_iff j hj]
  constructor
  · intro h
    by_contra hlt
    have h1 := h t (Nat.lt_of_not_ge hlt)
    simp at h1
  · intro hle s hs
    have hst : s ≠ t := fun h => by subst h; omega
    simp [Pi.single_eq_of_ne hst]

/-! ### Section 5: Grade Unitary and Doubled Unitary (PrimeJacobi §2.4) -/

/-- Multiplicity-lifted index type `Σ t : I, Fin (d t)`. -/
abbrev LiftedIndex : Type :=
  Σ t : I, Fin (D.d t)

omit D in
/-- Purely real Tonelli/sigma reindexing helper: opaque `f : ℕ → I → ℝ` avoids kernel `whnf` on `lp`. -/
private theorem summable_and_tsum_sigma_fin (d : I → ℕ) (f : ℕ → I → ℝ)
    (hf0 : ∀ g t, 0 ≤ f g t)
    (hf_inner : ∀ g, Summable (fun t => f g t))
    (hf_outer : Summable (fun g => ∑' t, f g t))
    (hzero : ∀ t g, d t ≤ g → f g t = 0) :
    Summable (fun idx : (Σ t : I, Fin (d t)) => f idx.2.1 idx.1) ∧
    (∑' idx : (Σ t : I, Fin (d t)), f idx.2.1 idx.1) = ∑' g : ℕ, ∑' t : I, f g t := by
  have hF_summ : Summable (fun p : ℕ × I => f p.1 p.2) :=
    (summable_prod_of_nonneg (fun p => hf0 p.1 p.2)).mpr ⟨hf_inner, hf_outer⟩
  have hF_swap : Summable (fun p : I × ℕ => f p.2 p.1) :=
    hF_summ.comp_injective Prod.swap_injective
  have hfiber : ∀ t : I, (∑' k : Fin (d t), f k.1 t) = ∑' g : ℕ, f g t := by
    intro t
    rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun g => f g t) (d t)]
    symm
    refine tsum_eq_sum (s := Finset.range (d t)) fun g hg => ?_
    exact hzero t g (Nat.le_of_not_lt (Finset.mem_range.not.mp hg))
  have hL_summ : Summable (fun idx : (Σ t : I, Fin (d t)) => f idx.2.1 idx.1) :=
    hF_summ.comp_injective (i := fun idx : (Σ t : I, Fin (d t)) => (idx.2.1, idx.1))
      fun a b hab => by
        rcases a with ⟨t₁, k₁⟩
        rcases b with ⟨t₂, k₂⟩
        have h1 : k₁.1 = k₂.1 := (Prod.mk.inj hab).1
        have h2 : t₁ = t₂ := (Prod.mk.inj hab).2
        subst h2
        exact Sigma.ext rfl (heq_of_eq (Fin.ext h1))
  have hF_swap_inner : ∀ t : I, Summable (fun g : ℕ => f g t) :=
    ((summable_prod_of_nonneg (fun p => hf0 p.2 p.1)).mp hF_swap).1
  have s1 : (∑' idx : (Σ t : I, Fin (d t)), f idx.2.1 idx.1) = ∑' t : I, ∑' k : Fin (d t), f k.1 t :=
    hL_summ.tsum_sigma' (fun _ => (hasSum_fintype _).summable)
  have s2 : (∑' t : I, ∑' k : Fin (d t), f k.1 t) = ∑' t : I, ∑' g : ℕ, f g t :=
    tsum_congr hfiber
  have s3 : (∑' t : I, ∑' g : ℕ, f g t) = ∑' p : I × ℕ, f p.2 p.1 :=
    (hF_swap.tsum_prod' hF_swap_inner).symm
  have s4 : (∑' p : I × ℕ, f p.2 p.1) = ∑' p : ℕ × I, f p.1 p.2 :=
    (Equiv.prodComm I ℕ).tsum_eq (fun p : ℕ × I => f p.1 p.2)
  have s5 : (∑' p : ℕ × I, f p.1 p.2) = ∑' g : ℕ, ∑' t : I, f g t :=
    hF_summ.tsum_prod' hf_inner
  exact ⟨hL_summ, s1.trans (s2.trans (s3.trans (s4.trans s5)))⟩

/-- Forward map of the grade unitary: `(h : GradedSpace) ↦ (⟨t, k⟩ ↦ V (gradeSlice k.1 h.1) t)`. -/
private theorem memℓp_gradeUnitaryFwd (h : GradedSpace J (commutatorAvg J D.seedOp)) :
    Memℓp (fun idx : D.LiftedIndex => D.V (gradeSlice idx.2.1 h.1) idx.1) 2 ∧
    ∑' idx : D.LiftedIndex, ‖D.V (gradeSlice idx.2.1 h.1) idx.1‖ ^ 2 = ‖h‖ ^ 2 := by
  have hF_inner : ∀ g : ℕ, Summable (fun t : I => ‖D.V (gradeSlice g h.1) t‖ ^ 2) := fun g => by
    simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
      (lp.memℓp (D.V (gradeSlice g h.1)))
  have hF_outer_eq : ∀ g : ℕ,
      (∑' t : I, ‖D.V (gradeSlice g h.1) t‖ ^ 2) = ‖gradeSlice g h.1‖ ^ 2 := fun g => by
    rw [← lp_norm_sq_eq_tsum (D.V (gradeSlice g h.1)), D.V.norm_map]
  have hslice_summ : Summable (fun g : ℕ => ‖gradeSlice g h.1‖ ^ 2) := by
    have hs : Summable (fun p : ℕ × ℕ => ‖h.1 p‖ ^ 2) := by
      simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp h.1)
    have houter : Summable (fun g : ℕ => ∑' k : ℕ, ‖h.1 (g, k)‖ ^ 2) :=
      ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp hs).2
    exact houter.congr fun g => (lp_norm_sq_eq_tsum (gradeSlice g h.1)).symm
  have hres := summable_and_tsum_sigma_fin D.d (fun g t => ‖D.V (gradeSlice g h.1) t‖ ^ 2)
    (fun _ _ => sq_nonneg _) hF_inner (hslice_summ.congr fun g => (hF_outer_eq g).symm)
    (fun t g hg => by
      have h0 := (D.mem_gradeSpace_iff (g + 1) (Nat.succ_pos g) (gradeSlice g h.1)).mp (h.2 g) t
        (Nat.lt_succ_of_le hg)
      simp [h0])
  refine ⟨memℓp_two_of_summable_sq hres.1, ?_⟩
  rw [hres.2]
  have h2 : (∑' g : ℕ, ∑' t : I, ‖D.V (gradeSlice g h.1) t‖ ^ 2) =
      ∑' g : ℕ, ‖gradeSlice g h.1‖ ^ 2 := tsum_congr hF_outer_eq
  rw [h2, ← norm_sq_gradedAmbient_eq_tsum_slice h.1]
  rfl

/-- Helper: extending `‖f idx‖ ^ 2` by zero from `LiftedIndex` to `ℕ × I` is summable. -/
private theorem summable_lifted_to_prod (f : lp (fun _ : D.LiftedIndex => ℂ) 2) :
    Summable (fun p : ℕ × I =>
      ‖if hg : p.1 < D.d p.2 then f ⟨p.2, ⟨p.1, hg⟩⟩ else (0 : ℂ)‖ ^ 2) := by
  classical
  have hf : Summable (fun idx : D.LiftedIndex => ‖f idx‖ ^ 2) := by
    simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp f)
  let G : ℕ × I → ℝ := fun p =>
    ‖if hg : p.1 < D.d p.2 then f ⟨p.2, ⟨p.1, hg⟩⟩ else (0 : ℂ)‖ ^ 2
  refine summable_of_sum_le (fun _ => sq_nonneg _) (c := ∑' idx : D.LiftedIndex, ‖f idx‖ ^ 2) fun u => ?_
  let u' : Finset (ℕ × I) := u.filter (fun p => p.1 < D.d p.2)
  have hsum_eq : ∑ p ∈ u, G p = ∑ p ∈ u', G p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 < D.d p.2
    · simp [G, hp]
    · simp [G, hp]
  rw [hsum_eq]
  let φ : (p : ℕ × I) → p ∈ u' → D.LiftedIndex :=
    fun p hp => ⟨p.2, ⟨p.1, (Finset.mem_filter.mp hp).2⟩⟩
  let S : Finset D.LiftedIndex := u'.attach.image (fun p => φ p.1 p.2)
  have hS_eq : ∑ p ∈ u', G p = ∑ idx ∈ S, ‖f idx‖ ^ 2 := by
    rw [← Finset.sum_attach u' G]
    refine Finset.sum_bij (fun p _ => φ p.1 p.2) (fun p _ => Finset.mem_image_of_mem _ (Finset.mem_attach _ _))
      (fun p₁ _ p₂ _ heq => ?_)
      (fun idx hidx => by
        rcases Finset.mem_image.mp hidx with ⟨p, _, rfl⟩
        exact ⟨p, Finset.mem_attach _ _, rfl⟩)
      (fun p _ => by
        have hp : p.1.1 < D.d p.1.2 := (Finset.mem_filter.mp p.2).2
        simp [G, φ, hp])
    apply Subtype.ext
    have h2 : p₁.1.2 = p₂.1.2 := congrArg Sigma.fst heq
    rcases p₁ with ⟨⟨g₁, t₁⟩, h₁⟩
    rcases p₂ with ⟨⟨g₂, t₂⟩, h₂⟩
    dsimp [φ] at h2 heq
    subst h2
    have hfin : (⟨g₁, (Finset.mem_filter.mp h₁).2⟩ : Fin (D.d t₁)) =
        ⟨g₂, (Finset.mem_filter.mp h₂).2⟩ := eq_of_heq (Sigma.mk.inj heq).2
    have hg : g₁ = g₂ := congrArg Fin.val hfin
    subst hg
    rfl
  rw [hS_eq]
  exact hf.sum_le_tsum S (fun _ _ => sq_nonneg _)

/-- Inverse slice `f_g ∈ ℓ²(I, ℂ)` for `f ∈ ℓ²(Σ t, Fin (d t))`. -/
private noncomputable def gradeUnitarySlice
    (f : lp (fun _ : D.LiftedIndex => ℂ) 2) (g : ℕ) : lp (fun _ : I => ℂ) 2 :=
  ⟨fun t => if hg : g < D.d t then f ⟨t, ⟨g, hg⟩⟩ else 0, by
    apply memℓp_two_of_summable_sq
    exact ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp
      (D.summable_lifted_to_prod f)).1 g⟩

/-- Raw ambient inverse vector for `gradeUnitary`. -/
private noncomputable def gradeUnitaryInvRaw
    (f : lp (fun _ : D.LiftedIndex => ℂ) 2) : GradedAmbient :=
  ⟨fun p => D.V.symm (D.gradeUnitarySlice f p.1) p.2, by
    apply memℓp_two_of_summable_sq
    have hG := (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp (D.summable_lifted_to_prod f)
    have hinner : ∀ g : ℕ, Summable (fun k : ℕ => ‖D.V.symm (D.gradeUnitarySlice f g) k‖ ^ 2) :=
      fun g => by
        simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
          (lp.memℓp (D.V.symm (D.gradeUnitarySlice f g)))
    have houter : Summable (fun g : ℕ => ∑' k : ℕ, ‖D.V.symm (D.gradeUnitarySlice f g) k‖ ^ 2) := by
      refine hG.2.congr fun g => ?_
      rw [← lp_norm_sq_eq_tsum (D.V.symm (D.gradeUnitarySlice f g)), D.V.symm.norm_map,
        lp_norm_sq_eq_tsum (D.gradeUnitarySlice f g)]
      rfl
    exact (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨hinner, houter⟩⟩

/-- Inverse map of the grade unitary into `GradedSpace J B`. -/
private noncomputable def gradeUnitaryInv
    (f : lp (fun _ : D.LiftedIndex => ℂ) 2) : GradedSpace J (commutatorAvg J D.seedOp) :=
  ⟨D.gradeUnitaryInvRaw f, fun g => by
    rw [D.mem_gradeSpace_iff (g + 1) (Nat.succ_pos g)]
    intro t ht
    have hslice : gradeSlice g (D.gradeUnitaryInvRaw f) = D.V.symm (D.gradeUnitarySlice f g) := by
      ext k; rfl
    rw [hslice, LinearIsometryEquiv.apply_symm_apply]
    change (if hg : g < D.d t then f ⟨t, ⟨g, hg⟩⟩ else 0) = 0
    have hnot : ¬ (g < D.d t) := by omega
    simp [hnot]⟩

/-- Forward map of the grade unitary. -/
private noncomputable def gradeUnitaryFwd
    (h : GradedSpace J (commutatorAvg J D.seedOp)) : lp (fun _ : D.LiftedIndex => ℂ) 2 :=
  ⟨fun idx => D.V (gradeSlice idx.2.1 h.1) idx.1, (D.memℓp_gradeUnitaryFwd h).1⟩

/-- **Main Grade Unitary (PrimeJacobi §2.4):**
Explicit unitary equivalence `GradedSpace J B ≃ₗᵢ[ℂ] ℓ²(Σ t : I, Fin (d t), ℂ)`. -/
noncomputable def gradeUnitary :
    GradedSpace J (commutatorAvg J D.seedOp) ≃ₗᵢ[ℂ] lp (fun _ : D.LiftedIndex => ℂ) 2 :=
  LinearIsometryEquiv.mk
    { toFun := D.gradeUnitaryFwd
      invFun := D.gradeUnitaryInv
      map_add' := fun h₁ h₂ => by
        ext idx
        change D.V (gradeSlice idx.2.1 (h₁.1 + h₂.1)) idx.1 =
          D.V (gradeSlice idx.2.1 h₁.1) idx.1 + D.V (gradeSlice idx.2.1 h₂.1) idx.1
        rw [map_add, map_add, lp.coeFn_add, Pi.add_apply]
      map_smul' := fun c h => by
        ext idx
        change D.V (gradeSlice idx.2.1 (c • h.1)) idx.1 = c * D.V (gradeSlice idx.2.1 h.1) idx.1
        rw [map_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      left_inv := fun h => by
        apply Subtype.ext
        ext ⟨g, k⟩
        have hslice_eq : D.gradeUnitarySlice (D.gradeUnitaryFwd h) g =
            D.V (gradeSlice g h.1) := by
          ext t
          change (if hg : g < D.d t then D.V (gradeSlice g h.1) t else 0) = D.V (gradeSlice g h.1) t
          by_cases hg : g < D.d t
          · simp [hg]
          · simp only [hg, ↓reduceDIte]
            exact ((D.mem_gradeSpace_iff (g + 1) (Nat.succ_pos g) (gradeSlice g h.1)).mp (h.2 g) t
              (by omega)).symm
        change D.V.symm (D.gradeUnitarySlice (D.gradeUnitaryFwd h) g) k = h.1 (g, k)
        rw [hslice_eq, LinearIsometryEquiv.symm_apply_apply]
        rfl
      right_inv := fun f => by
        ext ⟨t, k⟩
        have hslice : gradeSlice k.1 (D.gradeUnitaryInv f).1 = D.V.symm (D.gradeUnitarySlice f k.1) := by
          ext n; rfl
        change D.V (gradeSlice k.1 (D.gradeUnitaryInv f).1) t = f ⟨t, k⟩
        rw [hslice, LinearIsometryEquiv.apply_symm_apply]
        change (if hg : k.1 < D.d t then f ⟨t, ⟨k.1, hg⟩⟩ else 0) = f ⟨t, k⟩
        simp [k.2] }
    (fun h => by
      change ‖D.gradeUnitaryFwd h‖ = ‖h‖
      have hsq : ‖D.gradeUnitaryFwd h‖ ^ 2 = ‖h‖ ^ 2 := by
        rw [lp_norm_sq_eq_tsum (D.gradeUnitaryFwd h)]
        exact (D.memℓp_gradeUnitaryFwd h).2
      nlinarith [norm_nonneg (D.gradeUnitaryFwd h), norm_nonneg h])

@[simp]
theorem gradeUnitary_apply (h : GradedSpace J (commutatorAvg J D.seedOp)) (idx : D.LiftedIndex) :
    D.gradeUnitary h idx = D.V (gradeSlice idx.2.1 h.1) idx.1 :=
  rfl

/-- `gradeUnitary` intertwines `gradedX J B` with diagonal multiplication by `x t`. -/
theorem gradeUnitary_gradedX (h : GradedSpace J (commutatorAvg J D.seedOp)) (idx : D.LiftedIndex) :
    D.gradeUnitary (gradedX J (commutatorAvg J D.seedOp) h) idx =
      (D.x idx.1 : ℂ) * D.gradeUnitary h idx := by
  rw [D.gradeUnitary_apply, gradedX_coe_of_invariant D.J_mem_gradeSpace h,
    gradeSlice_gradedApply, D.hVJ, D.gradeUnitary_apply]

/-- `gradeUnitary` intertwines `gradedK0 J B` with diagonal multiplication by
`x t / (1 - 3 * x t / 4)` (whenever `‖J‖ < 1`). -/
theorem gradeUnitary_gradedK0 (hJ_lt : ‖J‖ < 1)
    (h : GradedSpace J (commutatorAvg J D.seedOp)) (idx : D.LiftedIndex) :
    D.gradeUnitary (gradedK0 J (commutatorAvg J D.seedOp) h) idx =
      ((D.x idx.1 / (1 - 3 * D.x idx.1 / 4) : ℝ) : ℂ) * D.gradeUnitary h idx := by
  have hrel := congrArg (fun T => D.gradeUnitary (T h) idx)
    (denom_mul_gradedK0 (B := commutatorAvg J D.seedOp) hJ_lt)
  change D.gradeUnitary ((1 - ((3 / 4 : ℝ) : ℂ) • gradedX J (commutatorAvg J D.seedOp))
      (gradedK0 J (commutatorAvg J D.seedOp) h)) idx =
    D.gradeUnitary (gradedX J (commutatorAvg J D.seedOp) h) idx at hrel
  rw [sub_apply, one_apply_eq_self, smul_apply,
    map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    D.gradeUnitary_gradedX, D.gradeUnitary_gradedX] at hrel
  have hden_pos : (0 : ℝ) < 1 - 3 * D.x idx.1 / 4 := by linarith [D.hx_lt idx.1]
  have hden_ne : ((1 - 3 * D.x idx.1 / 4 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hfac : ((1 - 3 * D.x idx.1 / 4 : ℝ) : ℂ) *
      D.gradeUnitary (gradedK0 J (commutatorAvg J D.seedOp) h) idx =
      (D.x idx.1 : ℂ) * D.gradeUnitary h idx := by
    push_cast at hrel ⊢
    linear_combination hrel
  rw [Complex.ofReal_div]
  have hdiv : D.gradeUnitary (gradedK0 J (commutatorAvg J D.seedOp) h) idx =
      (D.x idx.1 : ℂ) * D.gradeUnitary h idx / ((1 - 3 * D.x idx.1 / 4 : ℝ) : ℂ) := by
    rw [eq_div_iff hden_ne, mul_comm]
    exact hfac
  rw [hdiv]
  ring

/-- Forward map of the doubled unitary. -/
private noncomputable def doubledUnitaryFwd
    (p : DoubledSpace J (commutatorAvg J D.seedOp)) :
    lp (fun _ : D.LiftedIndex × Bool => ℂ) 2 :=
  let u1 := D.gradeUnitary (WithLp.ofLp p).1
  let u2 := D.gradeUnitary (WithLp.ofLp p).2
  ⟨fun q => if q.2 then u2 q.1 else u1 q.1, by
    apply memℓp_two_of_summable_sq
    have h1 : Summable (fun idx : D.LiftedIndex => ‖u1 idx‖ ^ 2) := by
      simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp u1)
    have h2 : Summable (fun idx : D.LiftedIndex => ‖u2 idx‖ ^ 2) := by
      simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp u2)
    refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    refine (h1.add h2).congr fun idx => ?_
    rw [tsum_fintype, Fintype.sum_bool]
    change ‖u1 idx‖ ^ 2 + ‖u2 idx‖ ^ 2 = ‖u2 idx‖ ^ 2 + ‖u1 idx‖ ^ 2
    ring⟩

/-- **Main Doubled Unitary (PrimeJacobi §2.4):**
Explicit unitary equivalence `DoubledSpace J B ≃ₗᵢ[ℂ] ℓ²((Σ t : I, Fin (d t)) × Bool, ℂ)`. -/
noncomputable def doubledUnitary :
    DoubledSpace J (commutatorAvg J D.seedOp) ≃ₗᵢ[ℂ]
      lp (fun _ : D.LiftedIndex × Bool => ℂ) 2 :=
  LinearIsometryEquiv.mk
    { toFun := D.doubledUnitaryFwd
      invFun := fun f =>
        WithLp.toLp 2
          (D.gradeUnitary.symm ⟨fun idx => f (idx, false), by
              apply memℓp_two_of_summable_sq
              have hf : Summable (fun q : D.LiftedIndex × Bool => ‖f q‖ ^ 2) := by
                simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp f)
              exact hf.comp_injective fun a b h => (Prod.mk.inj h).1⟩,
           D.gradeUnitary.symm ⟨fun idx => f (idx, true), by
              apply memℓp_two_of_summable_sq
              have hf : Summable (fun q : D.LiftedIndex × Bool => ‖f q‖ ^ 2) := by
                simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp f)
              exact hf.comp_injective fun a b h => (Prod.mk.inj h).1⟩)
      map_add' := fun p q => by
        ext ⟨idx, b⟩
        rw [lp.coeFn_add, Pi.add_apply]
        cases b
        · change D.gradeUnitary ((WithLp.ofLp (p + q)).1) idx =
            D.gradeUnitary (WithLp.ofLp p).1 idx + D.gradeUnitary (WithLp.ofLp q).1 idx
          rw [WithLp.ofLp_add, Prod.fst_add, map_add, lp.coeFn_add, Pi.add_apply]
        · change D.gradeUnitary ((WithLp.ofLp (p + q)).2) idx =
            D.gradeUnitary (WithLp.ofLp p).2 idx + D.gradeUnitary (WithLp.ofLp q).2 idx
          rw [WithLp.ofLp_add, Prod.snd_add, map_add, lp.coeFn_add, Pi.add_apply]
      map_smul' := fun c p => by
        ext ⟨idx, b⟩
        rw [lp.coeFn_smul, Pi.smul_apply]
        cases b
        · change D.gradeUnitary ((WithLp.ofLp (c • p)).1) idx =
            c • D.gradeUnitary (WithLp.ofLp p).1 idx
          rw [WithLp.ofLp_smul, Prod.smul_fst, map_smul, lp.coeFn_smul, Pi.smul_apply]
        · change D.gradeUnitary ((WithLp.ofLp (c • p)).2) idx =
            c • D.gradeUnitary (WithLp.ofLp p).2 idx
          rw [WithLp.ofLp_smul, Prod.smul_snd, map_smul, lp.coeFn_smul, Pi.smul_apply]
      left_inv := fun p => by
        apply WithLp.ofLp_injective 2
        ext1
        · apply D.gradeUnitary.injective
          change D.gradeUnitary (D.gradeUnitary.symm _) = D.gradeUnitary (WithLp.ofLp p).1
          rw [LinearIsometryEquiv.apply_symm_apply]
          ext idx; rfl
        · apply D.gradeUnitary.injective
          change D.gradeUnitary (D.gradeUnitary.symm _) = D.gradeUnitary (WithLp.ofLp p).2
          rw [LinearIsometryEquiv.apply_symm_apply]
          ext idx; rfl
      right_inv := fun f => by
        ext ⟨idx, b⟩
        cases b
        · change D.gradeUnitary (D.gradeUnitary.symm _) idx = f (idx, false)
          rw [LinearIsometryEquiv.apply_symm_apply]
        · change D.gradeUnitary (D.gradeUnitary.symm _) idx = f (idx, true)
          rw [LinearIsometryEquiv.apply_symm_apply] }
    (fun p => by
      change ‖D.doubledUnitaryFwd p‖ = ‖p‖
      let u1 := D.gradeUnitary (WithLp.ofLp p).1
      let u2 := D.gradeUnitary (WithLp.ofLp p).2
      have hsq : ‖D.doubledUnitaryFwd p‖ ^ 2 = ‖p‖ ^ 2 := by
        rw [lp_norm_sq_eq_tsum (D.doubledUnitaryFwd p), WithLp.prod_norm_sq_eq_of_L2]
        have hs : Summable (fun q : D.LiftedIndex × Bool => ‖D.doubledUnitaryFwd p q‖ ^ 2) := by
          simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
            (lp.memℓp (D.doubledUnitaryFwd p))
        rw [hs.tsum_prod]
        have h1 : Summable (fun idx : D.LiftedIndex => ‖u1 idx‖ ^ 2) := by
          simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp u1)
        have h2 : Summable (fun idx : D.LiftedIndex => ‖u2 idx‖ ^ 2) := by
          simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp u2)
        have hrew : (∑' idx : D.LiftedIndex, ∑' b : Bool, ‖D.doubledUnitaryFwd p (idx, b)‖ ^ 2) =
            ∑' idx : D.LiftedIndex, (‖u1 idx‖ ^ 2 + ‖u2 idx‖ ^ 2) := by
          refine tsum_congr fun idx => ?_
          rw [tsum_fintype, Fintype.sum_bool]
          change ‖u2 idx‖ ^ 2 + ‖u1 idx‖ ^ 2 = ‖u1 idx‖ ^ 2 + ‖u2 idx‖ ^ 2
          ring
        rw [hrew, h1.tsum_add h2, ← lp_norm_sq_eq_tsum u1, ← lp_norm_sq_eq_tsum u2]
        have hn1 : ‖u1‖ = ‖p.fst‖ := D.gradeUnitary.norm_map (WithLp.ofLp p).1
        have hn2 : ‖u2‖ = ‖p.snd‖ := D.gradeUnitary.norm_map (WithLp.ofLp p).2
        rw [hn1, hn2]
      nlinarith [norm_nonneg (D.doubledUnitaryFwd p), norm_nonneg p])

/-- `doubledUnitary` intertwines `doubleOp (gradedK0 J B)` with diagonal multiplication by
`x t / (1 - 3 * x t / 4)` on `(Σ t : I, Fin (d t)) × Bool`. -/
theorem doubledUnitary_doubleOp_gradedK0 (hJ_lt : ‖J‖ < 1)
    (p : DoubledSpace J (commutatorAvg J D.seedOp)) (q : D.LiftedIndex × Bool) :
    D.doubledUnitary (doubleOp (gradedK0 J (commutatorAvg J D.seedOp)) p) q =
      ((D.x q.1.1 / (1 - 3 * D.x q.1.1 / 4) : ℝ) : ℂ) * D.doubledUnitary p q := by
  rcases q with ⟨idx, b⟩
  cases b
  · change D.gradeUnitary (gradedK0 J (commutatorAvg J D.seedOp) (WithLp.ofLp p).1) idx =
      ((D.x idx.1 / (1 - 3 * D.x idx.1 / 4) : ℝ) : ℂ) * D.gradeUnitary (WithLp.ofLp p).1 idx
    exact D.gradeUnitary_gradedK0 hJ_lt (WithLp.ofLp p).1 idx
  · change D.gradeUnitary (gradedK0 J (commutatorAvg J D.seedOp) (WithLp.ofLp p).2) idx =
      ((D.x idx.1 / (1 - 3 * D.x idx.1 / 4) : ℝ) : ℂ) * D.gradeUnitary (WithLp.ofLp p).2 idx
    exact D.gradeUnitary_gradedK0 hJ_lt (WithLp.ofLp p).2 idx

end SpectralDiagData

/-! ### Section 6: Generic Unitary Spectral Transport (for multiplicity grading) -/

section UnitaryTransport

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]

omit [CompleteSpace E₁] [CompleteSpace E₂] in
/-- Unitary equivalence of two bounded operators transports `IsCompactOperator`. -/
theorem isCompactOperator_of_unitary (U : E₁ ≃ₗᵢ[ℂ] E₂)
    {K₁ : E₁ →L[ℂ] E₁} {K₂ : E₂ →L[ℂ] E₂}
    (hint : ∀ v : E₁, U (K₁ v) = K₂ (U v)) (hK₂ : IsCompactOperator K₂) :
    IsCompactOperator K₁ := by
  have heq : K₁ =
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (K₂.comp U.toContinuousLinearEquiv.toContinuousLinearMap) := by
    ext v
    change K₁ v = U.symm (K₂ (U v))
    rw [← hint v, LinearIsometryEquiv.symm_apply_apply]
  rw [heq]
  exact (hK₂.comp_clm U.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Unitary equivalence of two bounded operators transports `IsSelfAdjoint`. -/
theorem isSelfAdjoint_of_unitary (U : E₁ ≃ₗᵢ[ℂ] E₂)
    {K₁ : E₁ →L[ℂ] E₁} {K₂ : E₂ →L[ℂ] E₂}
    (hint : ∀ v : E₁, U (K₁ v) = K₂ (U v)) (hK₂ : IsSelfAdjoint K₂) :
    IsSelfAdjoint K₁ := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hK₂ ⊢
  intro x y
  change ⟪K₁ x, y⟫_ℂ = ⟪x, K₁ y⟫_ℂ
  rw [← U.inner_map_map (K₁ x) y, ← U.inner_map_map x (K₁ y), hint x, hint y]
  exact hK₂ (U x) (U y)

omit [CompleteSpace E₁] [CompleteSpace E₂] in
/-- Unitary equivalence of two bounded operators transports injectivity (`ker = ⊥`). -/
theorem ker_eq_bot_of_unitary (U : E₁ ≃ₗᵢ[ℂ] E₂)
    {K₁ : E₁ →L[ℂ] E₁} {K₂ : E₂ →L[ℂ] E₂}
    (hint : ∀ v : E₁, U (K₁ v) = K₂ (U v))
    (hker₂ : LinearMap.ker (K₂ : E₂ →ₗ[ℂ] E₂) = ⊥) :
    LinearMap.ker (K₁ : E₁ →ₗ[ℂ] E₁) = ⊥ := by
  rw [LinearMap.ker_eq_bot'] at hker₂ ⊢
  intro v hv
  apply U.injective
  rw [map_zero]
  refine hker₂ (U v) ?_
  change K₂ (U v) = 0
  rw [← hint v, show K₁ v = 0 from hv, map_zero]

omit [CompleteSpace E₁] [CompleteSpace E₂] in
/-- Unitary equivalence induces a `ℂ`-linear equivalence between `μ`-eigenspaces for EVERY `μ : ℂ`
(including `μ = 0`). -/
noncomputable def eigenspaceEquiv_of_unitary (U : E₁ ≃ₗᵢ[ℂ] E₂)
    {K₁ : E₁ →L[ℂ] E₁} {K₂ : E₂ →L[ℂ] E₂}
    (hint : ∀ v : E₁, U (K₁ v) = K₂ (U v)) (μ : ℂ) :
    Module.End.eigenspace (K₁ : E₁ →ₗ[ℂ] E₁) μ ≃ₗ[ℂ]
      Module.End.eigenspace (K₂ : E₂ →ₗ[ℂ] E₂) μ where
  toFun v := ⟨U v.1, by
    rw [Module.End.mem_eigenspace_iff]
    change K₂ (U v.1) = μ • U v.1
    rw [← hint v.1, ← map_smul]
    exact congrArg U (Module.End.mem_eigenspace_iff.mp v.2)⟩
  invFun w := ⟨U.symm w.1, by
    rw [Module.End.mem_eigenspace_iff]
    apply U.injective
    change U (K₁ (U.symm w.1)) = U (μ • U.symm w.1)
    rw [hint, map_smul, LinearIsometryEquiv.apply_symm_apply]
    exact Module.End.mem_eigenspace_iff.mp w.2⟩
  map_add' _ _ := by apply Subtype.ext; exact map_add U _ _
  map_smul' _ _ := by apply Subtype.ext; exact map_smul U _ _
  left_inv v := by apply Subtype.ext; exact U.symm_apply_apply v.1
  right_inv w := by apply Subtype.ext; exact U.apply_symm_apply w.1

omit [CompleteSpace E₁] [CompleteSpace E₂] in
theorem hasEigenvalue_iff_of_unitary (U : E₁ ≃ₗᵢ[ℂ] E₂)
    {K₁ : E₁ →L[ℂ] E₁} {K₂ : E₂ →L[ℂ] E₂}
    (hint : ∀ v : E₁, U (K₁ v) = K₂ (U v)) (μ : ℂ) :
    Module.End.HasEigenvalue (K₁ : E₁ →ₗ[ℂ] E₁) μ ↔
      Module.End.HasEigenvalue (K₂ : E₂ →ₗ[ℂ] E₂) μ := by
  let e := eigenspaceEquiv_of_unitary U hint μ
  change Module.End.eigenspace (K₁ : E₁ →ₗ[ℂ] E₁) μ ≠ ⊥ ↔
    Module.End.eigenspace (K₂ : E₂ →ₗ[ℂ] E₂) μ ≠ ⊥
  rw [Submodule.ne_bot_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨v, hv, hne⟩
    refine ⟨U v, (e ⟨v, hv⟩).2, fun h0 => hne (U.injective (by simpa using h0))⟩
  · rintro ⟨w, hw, hne⟩
    refine ⟨U.symm w, (e.symm ⟨w, hw⟩).2, fun h0 => hne (U.symm.injective (by simpa using h0))⟩

omit [CompleteSpace E₁] [CompleteSpace E₂] in
theorem finrank_eigenspace_eq_of_unitary (U : E₁ ≃ₗᵢ[ℂ] E₂)
    {K₁ : E₁ →L[ℂ] E₁} {K₂ : E₂ →L[ℂ] E₂}
    (hint : ∀ v : E₁, U (K₁ v) = K₂ (U v)) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (K₁ : E₁ →ₗ[ℂ] E₁) μ) =
      Module.finrank ℂ (Module.End.eigenspace (K₂ : E₂ →ₗ[ℂ] E₂) μ) :=
  (eigenspaceEquiv_of_unitary U hint μ).finrank_eq

end UnitaryTransport

end HilbertPolya.PrimeJacobi

