import HilbertPolya.PrimeJacobi.CompactOperator
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# `HilbertPolya.PrimeJacobi.Hamiltonian`

Doubled off-diagonal inverse graph construction of the signed self-adjoint Hamiltonian `primeJacobiHamiltonian` on the prime Jacobi graded space.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology
open scoped ENNReal InnerProductSpace

namespace HilbertPolya.PrimeJacobi

/-! ### Section 1: Clean Unbounded PrimeJacobi Definitions (PrimeJacobi §2.4) -/

section CleanUnboundedDef

/-- Generic positive C*-algebra square root on bounded operators of any complex Hilbert space. -/
noncomputable def opSqrt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) : H →L[ℂ] H :=
  CFC.sqrt A

/-- Bounded positive square root `Y = √(X (I - X)⁻¹)` on `GradedSpace J B`.
Uses `Ring.inverse` and `CFC.sqrt`, so the definition is total. -/
noncomputable def gradedY (J B : HalfLine →L[ℂ] HalfLine) :
    GradedSpace J B →L[ℂ] GradedSpace J B :=
  opSqrt ((gradedX J B).comp (Ring.inverse (1 - gradedX J B)))

theorem isUnit_one_sub_gradedX {J B : HalfLine →L[ℂ] HalfLine} (hJ : ‖J‖ < 1) :
    IsUnit (1 - gradedX J B) := by
  have hlt : ‖gradedX J B‖ < 1 := lt_of_le_of_lt (norm_gradedX_le J B) hJ
  exact (Units.oneSub (R := GradedSpace J B →L[ℂ] GradedSpace J B) _ hlt).isUnit

/-- Off-diagonal block swap operator `[[0, Y], [Y, 0]]` on `WithLp 2 (E × E)`. -/
noncomputable def swapOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Y : E →L[ℂ] E) : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E) :=
  LinearMap.mkContinuous
    { toFun := fun p => WithLp.toLp 2 (Y (WithLp.ofLp p).2, Y (WithLp.ofLp p).1)
      map_add' := fun p q => by
        apply WithLp.ofLp_injective 2
        ext <;> simp [map_add]
      map_smul' := fun c p => by
        apply WithLp.ofLp_injective 2
        ext <;> simp [map_smul] }
    ‖Y‖
    (fun p => by
      change ‖WithLp.toLp 2 (Y (WithLp.ofLp p).2, Y (WithLp.ofLp p).1)‖ ≤ ‖Y‖ * ‖p‖
      have hsq : ‖WithLp.toLp 2 (Y (WithLp.ofLp p).2, Y (WithLp.ofLp p).1)‖ ^ 2 ≤
          (‖Y‖ * ‖p‖) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2, mul_add]
        have h1 : ‖Y p.snd‖ ^ 2 ≤ ‖Y‖ ^ 2 * ‖p.snd‖ ^ 2 := by
          have := Y.le_opNorm p.snd
          nlinarith [norm_nonneg (Y p.snd), mul_nonneg (norm_nonneg Y) (norm_nonneg p.snd)]
        have h2 : ‖Y p.fst‖ ^ 2 ≤ ‖Y‖ ^ 2 * ‖p.fst‖ ^ 2 := by
          have := Y.le_opNorm p.fst
          nlinarith [norm_nonneg (Y p.fst), mul_nonneg (norm_nonneg Y) (norm_nonneg p.fst)]
        have hf1 : (WithLp.toLp 2 (Y (WithLp.ofLp p).2, Y (WithLp.ofLp p).1)).fst = Y p.snd := rfl
        have hf2 : (WithLp.toLp 2 (Y (WithLp.ofLp p).2, Y (WithLp.ofLp p).1)).snd = Y p.fst := rfl
        rw [hf1, hf2]
        linarith
      nlinarith [norm_nonneg (WithLp.toLp 2 (Y (WithLp.ofLp p).2, Y (WithLp.ofLp p).1)),
        mul_nonneg (norm_nonneg Y) (norm_nonneg p)])

@[simp]
theorem swapOp_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Y : E →L[ℂ] E) (p : WithLp 2 (E × E)) :
    WithLp.ofLp (swapOp Y p) = (Y (WithLp.ofLp p).2, Y (WithLp.ofLp p).1) :=
  rfl

theorem swapOp_comp_swapOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Y : E →L[ℂ] E) :
    (swapOp Y).comp (swapOp Y) = doubleOp (Y.comp Y) := by
  ext p
  rfl

theorem swapOp_isSelfAdjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {Y : E →L[ℂ] E} (hY : IsSelfAdjoint Y) :
    IsSelfAdjoint (swapOp Y) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hY ⊢
  intro p q
  change ⟪swapOp Y p, q⟫_ℂ = ⟪p, swapOp Y q⟫_ℂ
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  have h1 : ⟪Y p.snd, q.fst⟫_ℂ = ⟪p.snd, Y q.fst⟫_ℂ := hY p.snd q.fst
  have h2 : ⟪Y p.fst, q.snd⟫_ℂ = ⟪p.fst, Y q.snd⟫_ℂ := hY p.fst q.snd
  change ⟪Y p.snd, q.fst⟫_ℂ + ⟪Y p.fst, q.snd⟫_ℂ = ⟪p.fst, Y q.snd⟫_ℂ + ⟪p.snd, Y q.fst⟫_ℂ
  rw [h1, h2, add_comm]

/-- Bounded inverse `R(m) = [[0, Y], [Y, 0]]` on `DoubledSpace (primeJacobiJ m) (primeJacobiB m)`. -/
noncomputable def primeJacobiBoundedInv (m : ℕ → ℝ) :
    DoubledSpace (primeJacobiJ m) (primeJacobiB m) →L[ℂ] DoubledSpace (primeJacobiJ m) (primeJacobiB m) :=
  swapOp (gradedY (primeJacobiJ m) (primeJacobiB m))

/-- Intrinsic unbounded prime-side Hamiltonian `H(m) = R(m)⁻¹` on `ran R(m)` (PrimeJacobi §2.4). -/
noncomputable def primeJacobiHamiltonianOp (m : ℕ → ℝ) :
    DoubledSpace (primeJacobiJ m) (primeJacobiB m) →ₗ.[ℂ] DoubledSpace (primeJacobiJ m) (primeJacobiB m) :=
  ((primeJacobiBoundedInv m :
    DoubledSpace (primeJacobiJ m) (primeJacobiB m) →ₗ[ℂ] DoubledSpace (primeJacobiJ m) (primeJacobiB m)).toPMap ⊤).inverse

/-- **The Concrete Intrinsic Prime-Side Unbounded Jacobi Hamiltonian (PrimeJacobi §2.4).** -/
noncomputable def primeJacobiHamiltonian : primeJacobiSpace →ₗ.[ℂ] primeJacobiSpace :=
  primeJacobiHamiltonianOp primeJacobiMoment

end CleanUnboundedDef

/-! ### Section 2: Sum/Difference Unitary on `WithLp 2 (E × E)` -/

section SumDiffUnitary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Self-inverse sum/difference unitary `S (u, v) = (1/√2) (u + v, u - v)` on `WithLp 2 (E × E)`. -/
noncomputable def sumDiffUnitary (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    WithLp 2 (E × E) ≃ₗᵢ[ℂ] WithLp 2 (E × E) :=
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hc2 : c * c = (1 / 2 : ℂ) := by
    dsimp only [c]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  LinearIsometryEquiv.mk
    { toFun := fun p => WithLp.toLp 2 (c • (p.fst + p.snd), c • (p.fst - p.snd))
      invFun := fun p => WithLp.toLp 2 (c • (p.fst + p.snd), c • (p.fst - p.snd))
      map_add' := fun p q => by
        apply WithLp.ofLp_injective 2
        ext
        · change c • ((p.fst + q.fst) + (p.snd + q.snd)) =
            c • (p.fst + p.snd) + c • (q.fst + q.snd)
          rw [← smul_add]; congr 1; abel
        · change c • ((p.fst + q.fst) - (p.snd + q.snd)) =
            c • (p.fst - p.snd) + c • (q.fst - q.snd)
          rw [← smul_add]; congr 1; abel
      map_smul' := fun a p => by
        apply WithLp.ofLp_injective 2
        ext
        · change c • (a • p.fst + a • p.snd) = a • (c • (p.fst + p.snd))
          rw [← smul_add, smul_comm]
        · change c • (a • p.fst - a • p.snd) = a • (c • (p.fst - p.snd))
          rw [← smul_sub, smul_comm]
      left_inv := fun p => by
        apply WithLp.ofLp_injective 2
        ext
        · change c • (c • (p.fst + p.snd) + c • (p.fst - p.snd)) = p.fst
          rw [← smul_add, smul_smul, hc2]
          have h1 : (p.fst + p.snd) + (p.fst - p.snd) = (2 : ℂ) • p.fst := by
            rw [two_smul]; abel
          rw [h1, smul_smul]
          norm_num
        · change c • (c • (p.fst + p.snd) - c • (p.fst - p.snd)) = p.snd
          rw [← smul_sub, smul_smul, hc2]
          have h1 : (p.fst + p.snd) - (p.fst - p.snd) = (2 : ℂ) • p.snd := by
            rw [two_smul]; abel
          rw [h1, smul_smul]
          norm_num
      right_inv := fun p => by
        apply WithLp.ofLp_injective 2
        ext
        · change c • (c • (p.fst + p.snd) + c • (p.fst - p.snd)) = p.fst
          rw [← smul_add, smul_smul, hc2]
          have h1 : (p.fst + p.snd) + (p.fst - p.snd) = (2 : ℂ) • p.fst := by
            rw [two_smul]; abel
          rw [h1, smul_smul]
          norm_num
        · change c • (c • (p.fst + p.snd) - c • (p.fst - p.snd)) = p.snd
          rw [← smul_sub, smul_smul, hc2]
          have h1 : (p.fst + p.snd) - (p.fst - p.snd) = (2 : ℂ) • p.snd := by
            rw [two_smul]; abel
          rw [h1, smul_smul]
          norm_num }
    (fun p => by
      change ‖WithLp.toLp 2 (c • (p.fst + p.snd), c • (p.fst - p.snd))‖ = ‖p‖
      have hc_norm : ‖c‖ ^ 2 = 1 / 2 := by
        dsimp only [c]
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have hsq : ‖WithLp.toLp 2 (c • (p.fst + p.snd), c • (p.fst - p.snd))‖ ^ 2 = ‖p‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        have hf1 : (WithLp.toLp 2 (c • (p.fst + p.snd), c • (p.fst - p.snd))).fst =
            c • (p.fst + p.snd) := rfl
        have hf2 : (WithLp.toLp 2 (c • (p.fst + p.snd), c • (p.fst - p.snd))).snd =
            c • (p.fst - p.snd) := rfl
        rw [hf1, hf2, norm_smul, norm_smul, mul_pow, mul_pow, hc_norm, ← mul_add]
        have hpar : ‖p.fst + p.snd‖ ^ 2 + ‖p.fst - p.snd‖ ^ 2 =
            2 * ‖p.fst‖ ^ 2 + 2 * ‖p.snd‖ ^ 2 := by
          have hp := parallelogram_law_with_norm (𝕜 := ℂ) p.fst p.snd
          linarith
        rw [hpar]
        ring
      nlinarith [norm_nonneg (WithLp.toLp 2 (c • (p.fst + p.snd), c • (p.fst - p.snd))),
        norm_nonneg p])

/-- `sumDiffUnitary` commutes with `doubleOp T`. -/
theorem sumDiffUnitary_doubleOp (T : E →L[ℂ] E) (p : WithLp 2 (E × E)) :
    sumDiffUnitary E (doubleOp T p) = doubleOp T (sumDiffUnitary E p) := by
  apply WithLp.ofLp_injective 2
  ext
  · change (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (T p.fst + T p.snd) =
      T ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (p.fst + p.snd))
    rw [map_smul, map_add]
  · change (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (T p.fst - T p.snd) =
      T ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (p.fst - p.snd))
    rw [map_smul, map_sub]

/-- `sumDiffUnitary` diagonalizes `swapOp Y` to `(Y, -Y)`. -/
theorem sumDiffUnitary_swapOp_fst (Y : E →L[ℂ] E) (p : WithLp 2 (E × E)) :
    (sumDiffUnitary E (swapOp Y p)).fst = Y (sumDiffUnitary E p).fst := by
  change (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (Y p.snd + Y p.fst) =
    Y ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (p.fst + p.snd))
  rw [map_smul, map_add, add_comm]

theorem sumDiffUnitary_swapOp_snd (Y : E →L[ℂ] E) (p : WithLp 2 (E × E)) :
    (sumDiffUnitary E (swapOp Y p)).snd = -(Y (sumDiffUnitary E p).snd) := by
  change (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (Y p.snd - Y p.fst) =
    -(Y ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (p.fst - p.snd)))
  rw [map_smul, map_sub, ← smul_neg, neg_sub]

end SumDiffUnitary

/-! ### Section 3: Graph Self-Adjointness and Two-Sided Inverse Identities (PrimeJacobi §2.4) -/

section BoundedInverseTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- If `R : E →L[ℂ] E` is injective (`ker = ⊥`) and self-adjoint, then `ran R` is dense in `E`. -/
theorem dense_range_of_selfAdjoint_injective {R : E →L[ℂ] E}
    (hsa : IsSelfAdjoint R) (hker : LinearMap.ker (R : E →ₗ[ℂ] E) = ⊥) :
    Dense (LinearMap.range (R : E →ₗ[ℂ] E) : Set E) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro x hx
  have hRx : R x = 0 := by
    apply ext_inner_left ℂ
    intro y
    have h1 : ⟪R y, x⟫_ℂ = 0 := (Submodule.mem_orthogonal _ x).mp hx (R y) ⟨y, rfl⟩
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa y x
    change ⟪R y, x⟫_ℂ = ⟪y, R x⟫_ℂ at hsym
    rw [← hsym, h1, inner_zero_right]
  exact (LinearMap.ker_eq_bot'.mp hker) x hRx

omit [CompleteSpace E] in
/-- The partial map `R.toPMap ⊤` has trivial kernel iff `R` has trivial kernel. -/
theorem toPMap_top_ker_eq_bot {R : E →L[ℂ] E} (hker : LinearMap.ker (R : E →ₗ[ℂ] E) = ⊥) :
    ((R : E →ₗ[ℂ] E).toPMap ⊤).ker = ⊥ := by
  rw [LinearPMap.ker_eq_bot']
  intro x hx
  apply Subtype.ext
  exact (LinearMap.ker_eq_bot'.mp hker) x.1 hx

omit [CompleteSpace E] in
/-- The domain of `((R : E →ₗ[ℂ] E).toPMap ⊤).inverse` is `ran R`. -/
theorem inverse_toPMap_top_domain (R : E →L[ℂ] E) :
    ((R : E →ₗ[ℂ] E).toPMap ⊤).inverse.domain = LinearMap.range (R : E →ₗ[ℂ] E) := by
  rw [LinearPMap.inverse_domain]
  ext y
  constructor
  · rintro ⟨⟨x, _⟩, hx⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨x, trivial⟩, hx⟩

/-- **Graph Self-Adjointness Theorem (PrimeJacobi §2.4):**
For ANY injective self-adjoint bounded operator `R : E →L[ℂ] E`, its partial inverse
`H := ((R : E →ₗ[ℂ] E).toPMap ⊤).inverse` is densely defined and self-adjoint (`H† = H`). -/
theorem isSelfAdjoint_inverse_of_selfAdjoint_injective {R : E →L[ℂ] E}
    (hsa : IsSelfAdjoint R) (hker : LinearMap.ker (R : E →ₗ[ℂ] E) = ⊥) :
    IsSelfAdjoint ((R : E →ₗ[ℂ] E).toPMap ⊤).inverse := by
  let f : E →ₗ.[ℂ] E := (R : E →ₗ[ℂ] E).toPMap ⊤
  let H : E →ₗ.[ℂ] E := f.inverse
  have hfker : f.ker = ⊥ := toPMap_top_ker_eq_bot hker
  have hHdense : Dense (H.domain : Set E) := by
    rw [inverse_toPMap_top_domain R]
    exact dense_range_of_selfAdjoint_injective hsa hker
  have hmem_H : ∀ a b : E, (a, b) ∈ H.graph ↔ a = R b := by
    intro a b
    rw [LinearPMap.inverse_graph hfker]
    constructor
    · rintro ⟨⟨x, y⟩, hxy, hswap⟩
      change (x, y) ∈ f.graph at hxy
      rw [LinearPMap.mem_graph_iff] at hxy
      rcases hxy with ⟨⟨z, _⟩, hz1, hz2⟩
      have hxb : x = b := by
        have := congrArg Prod.snd hswap
        simpa using this
      have hya : y = a := by
        have := congrArg Prod.fst hswap
        simpa using this
      have hzx : z = x := hz1
      change R z = y at hz2
      rw [← hya, ← hz2, hzx, hxb]
    · rintro rfl
      refine ⟨(b, R b), ?_, rfl⟩
      change (b, R b) ∈ f.graph
      rw [LinearPMap.mem_graph_iff]
      exact ⟨⟨b, trivial⟩, rfl, rfl⟩
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hHdense]
  ext ⟨p, q⟩
  rw [Submodule.mem_adjoint_iff, hmem_H p q]
  constructor
  · intro hadj
    apply ext_inner_left ℂ
    intro z
    have h1 := hadj (R z) z ((hmem_H (R z) z).mpr rfl)
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa z q
    change ⟪R z, q⟫_ℂ = ⟪z, R q⟫_ℂ at hsym
    exact (sub_eq_zero.mp h1).trans hsym
  · intro hp a b hab
    have ha : a = R b := (hmem_H a b).mp hab
    subst ha
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa b q
    change ⟪R b, q⟫_ℂ = ⟪b, R q⟫_ℂ at hsym
    rw [hp, hsym, sub_self]

omit [CompleteSpace E] in
/-- Evaluation of `H = R⁻¹` on `R z` returns `z`. -/
theorem inverse_toPMap_top_apply {R : E →L[ℂ] E} (hker : LinearMap.ker (R : E →ₗ[ℂ] E) = ⊥)
    (z : E) :
    ((R : E →ₗ[ℂ] E).toPMap ⊤).inverse
      ⟨R z, by rw [inverse_toPMap_top_domain]; exact ⟨z, rfl⟩⟩ = z := by
  exact LinearPMap.inverse_apply_eq (toPMap_top_ker_eq_bot hker) (x := ⟨z, trivial⟩) rfl

omit [CompleteSpace E] in
/-- **Two-Sided Resolvent Inverse Identities (PrimeJacobi §2.4):**
If `R : E →L[ℂ] E` is injective and `K : E →L[ℂ] E` satisfies
`(1 + (1/4) • R²) ∘ K = R²` and `K ∘ (1 + (1/4) • R²) = R²`,
then `H := R⁻¹` satisfies BOTH `(H² + 1/4) ∘ K = I` on all of `E`
and `K ∘ (H² + 1/4) = I` on `D(H²)`. -/
theorem inverse_comp_right {R K : E →L[ℂ] E}
    (hker : LinearMap.ker (R : E →ₗ[ℂ] E) = ⊥)
    (hRK : (1 + ((1 / 4 : ℝ) : ℂ) • (R.comp R)).comp K = R.comp R)
    (x : E) :
    ∃ (hx1 : K x ∈ ((R : E →ₗ[ℂ] E).toPMap ⊤).inverse.domain)
      (hx2 : ((R : E →ₗ[ℂ] E).toPMap ⊤).inverse ⟨K x, hx1⟩ ∈
        ((R : E →ₗ[ℂ] E).toPMap ⊤).inverse.domain),
      ((R : E →ₗ[ℂ] E).toPMap ⊤).inverse
        ⟨((R : E →ₗ[ℂ] E).toPMap ⊤).inverse ⟨K x, hx1⟩, hx2⟩ +
      ((1 / 4 : ℝ) : ℂ) • K x = x := by
  have hrel := congrArg (fun T : E →L[ℂ] E => T x) hRK
  simp only [ContinuousLinearMap.comp_apply, add_apply, one_apply_eq_self, smul_apply] at hrel
  have hKx : K x = R (R (x - ((1 / 4 : ℝ) : ℂ) • K x)) := by
    rw [map_sub, map_smul, map_sub, map_smul]
    exact eq_sub_of_add_eq hrel
  have hx1 : K x ∈ ((R : E →ₗ[ℂ] E).toPMap ⊤).inverse.domain := by
    rw [inverse_toPMap_top_domain]
    exact ⟨R (x - ((1 / 4 : ℝ) : ℂ) • K x), hKx.symm⟩
  have hH1 : ((R : E →ₗ[ℂ] E).toPMap ⊤).inverse ⟨K x, hx1⟩ =
      R (x - ((1 / 4 : ℝ) : ℂ) • K x) :=
    LinearPMap.inverse_apply_eq (toPMap_top_ker_eq_bot hker)
      (x := ⟨R (x - ((1 / 4 : ℝ) : ℂ) • K x), trivial⟩) hKx.symm
  have hx2 : ((R : E →ₗ[ℂ] E).toPMap ⊤).inverse ⟨K x, hx1⟩ ∈
      ((R : E →ₗ[ℂ] E).toPMap ⊤).inverse.domain := by
    rw [hH1, inverse_toPMap_top_domain]
    exact ⟨x - ((1 / 4 : ℝ) : ℂ) • K x, rfl⟩
  have hH2 : ((R : E →ₗ[ℂ] E).toPMap ⊤).inverse
      ⟨((R : E →ₗ[ℂ] E).toPMap ⊤).inverse ⟨K x, hx1⟩, hx2⟩ =
      x - ((1 / 4 : ℝ) : ℂ) • K x :=
    LinearPMap.inverse_apply_eq (toPMap_top_ker_eq_bot hker)
      (x := ⟨x - ((1 / 4 : ℝ) : ℂ) • K x, trivial⟩) hH1.symm
  refine ⟨hx1, hx2, ?_⟩
  rw [hH2, sub_add_cancel]

omit [CompleteSpace E] in
theorem inverse_comp_left {R K : E →L[ℂ] E}
    (hker : LinearMap.ker (R : E →ₗ[ℂ] E) = ⊥)
    (hKR : K.comp (1 + ((1 / 4 : ℝ) : ℂ) • (R.comp R)) = R.comp R)
    (x : ((R : E →ₗ[ℂ] E).toPMap ⊤).inverse.domain)
    (hx2 : ((R : E →ₗ[ℂ] E).toPMap ⊤).inverse x ∈ ((R : E →ₗ[ℂ] E).toPMap ⊤).inverse.domain) :
    K (((R : E →ₗ[ℂ] E).toPMap ⊤).inverse ⟨((R : E →ₗ[ℂ] E).toPMap ⊤).inverse x, hx2⟩ +
      ((1 / 4 : ℝ) : ℂ) • (x : E)) = (x : E) := by
  let H := ((R : E →ₗ[ℂ] E).toPMap ⊤).inverse
  let z : E := H ⟨H x, hx2⟩
  have hHx_eq : (H x : E) = R z := by
    have hmem : H x ∈ LinearMap.range (R : E →ₗ[ℂ] E) := by
      rwa [← inverse_toPMap_top_domain]
    rcases hmem with ⟨w, hw⟩
    have hzw : z = w := LinearPMap.inverse_apply_eq (toPMap_top_ker_eq_bot hker)
      (x := ⟨w, trivial⟩) hw
    rw [hzw]
    exact hw.symm
  have hx_eq : (x : E) = R (H x) := by
    have hmem : (x : E) ∈ LinearMap.range (R : E →ₗ[ℂ] E) :=
      (SetLike.ext_iff.mp (inverse_toPMap_top_domain R) x.1).mp x.2
    rcases hmem with ⟨w, hw⟩
    have hHw : H x = w := LinearPMap.inverse_apply_eq (toPMap_top_ker_eq_bot hker)
      (x := ⟨w, trivial⟩) hw
    rw [hHw]
    exact hw.symm
  have hx_R2 : (x : E) = R (R z) := by rw [hx_eq, hHx_eq]
  have hrel := congrArg (fun T : E →L[ℂ] E => T z) hKR
  simp only [ContinuousLinearMap.comp_apply, add_apply, one_apply_eq_self, smul_apply] at hrel
  change K (z + ((1 / 4 : ℝ) : ℂ) • (x : E)) = (x : E)
  rw [hx_R2]
  exact hrel

end BoundedInverseTheory

/-! ### Section 4: Strict `#hp_natural` Checks on Unbounded PrimeJacobi Definitions -/

#hp_natural gradedY
#hp_natural primeJacobiBoundedInv
#hp_natural primeJacobiHamiltonianOp
#hp_natural primeJacobiHamiltonian

end HilbertPolya.PrimeJacobi
