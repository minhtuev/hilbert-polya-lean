import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Essential-Norm Obstruction Wall (`ModularEndpoint`, Proposition 1.3)

This module formalizes the abstract operator-theoretic obstruction wall from
*An Intrinsic Modular Hilbert–Pólya Operator as a Spectral Corollary of the Riemann Hypothesis*
(Hexagon `2612.07064v1`, Proposition 1.3).

If `T : E →L[ℂ] E` is bounded below by `c > 0` (`∀ x, c * ‖x‖ ≤ ‖T x‖`) while `S : E →L[ℂ] E`
admits approximate null unit vectors in the kernel of every continuous finite-rank operator
(the exact property of a scattering compression whose minimum modulus vanishes on every
closed finite-codimensional subspace), then:
1. For every continuous finite-rank operator `F`, `c ≤ ‖S - (T + F)‖`.
2. For every operator `K` in the operator-norm closure of finite-rank operators (which
   contains every compact operator on a Hilbert space), `c ≤ ‖S - (T + K)‖`.
3. `S` and `T` are NOT boundedly similar (`¬ ∃ B : E ≃L[ℂ] E, S = B * T * B⁻¹`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ModularEndpoint.EssentialWall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `T` is bounded below by `c`: `c * ‖x‖ ≤ ‖T x‖` for all `x : E`. -/
def IsBoundedBelow (T : E →L[ℂ] E) (c : ℝ) : Prop :=
  ∀ x : E, c * ‖x‖ ≤ ‖T x‖

/-- `F` is a continuous finite-rank operator on `E`. -/
def IsFiniteRankCLM (F : E →L[ℂ] E) : Prop :=
  FiniteDimensional ℂ (LinearMap.range F.toLinearMap)

/--
`S` has zero minimum modulus on every finite-codimensional kernel `ker F` (for continuous
finite-rank `F`): for every finite-rank `F` and every `ε > 0`, there is a unit vector
`x ∈ ker F` with `‖S x‖ < ε`.
-/
def HasNullVectorsOnFiniteCodim (S : E →L[ℂ] E) : Prop :=
  ∀ F : E →L[ℂ] E, IsFiniteRankCLM F → ∀ ε : ℝ, 0 < ε →
    ∃ x : E, F x = 0 ∧ ‖x‖ = 1 ∧ ‖S x‖ < ε

/--
**Finite-Rank Perturbation Wall:** If `T` is bounded below by `c` and `S` has approximate
null vectors on every finite-codimensional kernel, then `c ≤ ‖S - (T + F)‖` for every
continuous finite-rank operator `F`.
-/
theorem essential_wall_finite_rank {S T F : E →L[ℂ] E} {c : ℝ}
    (hT : IsBoundedBelow T c) (hS : HasNullVectorsOnFiniteCodim S) (hF : IsFiniteRankCLM F) :
    c ≤ ‖S - (T + F)‖ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨x, hFx, hx1, hSx⟩ := hS F hF ε hε
  have h1 : c ≤ ‖T x‖ := by
    have := hT x
    rwa [hx1, mul_one] at this
  have hTF : (T + F) x = T x := by
    simp only [add_apply, hFx, add_zero]
  have htri : ‖T x‖ ≤ ‖(S - (T + F)) x‖ + ‖S x‖ := by
    have heq : T x = S x - (S - (T + F)) x := by
      simp only [sub_apply, hTF]
      abel
    calc
      ‖T x‖ = ‖S x - (S - (T + F)) x‖ := by rw [heq]
      _ ≤ ‖S x‖ + ‖(S - (T + F)) x‖ := norm_sub_le _ _
      _ = ‖(S - (T + F)) x‖ + ‖S x‖ := add_comm _ _
  have hop : ‖(S - (T + F)) x‖ ≤ ‖S - (T + F)‖ := by
    calc
      ‖(S - (T + F)) x‖ ≤ ‖S - (T + F)‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ x
      _ = ‖S - (T + F)‖ := by rw [hx1, mul_one]
  linarith

/--
**Compact / Essential-Norm Wall (`ModularEndpoint`, Proposition 1.3):**
For every operator `K` in the operator-norm closure of continuous finite-rank operators
(in particular, every compact operator on a Hilbert space), `c ≤ ‖S - (T + K)‖`.
-/
theorem essential_wall_compact_closure {S T K : E →L[ℂ] E} {c : ℝ}
    (hT : IsBoundedBelow T c) (hS : HasNullVectorsOnFiniteCodim S)
    (hK : K ∈ closure {F : E →L[ℂ] E | IsFiniteRankCLM F}) :
    c ≤ ‖S - (T + K)‖ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [Metric.mem_closure_iff] at hK
  obtain ⟨F, hF, hdist⟩ := hK ε hε
  have hKF : ‖K - F‖ < ε := by
    rwa [dist_eq_norm] at hdist
  have hwall := essential_wall_finite_rank (F := F) hT hS hF
  have hsplit : S - (T + F) = (S - (T + K)) + (K - F) := by abel
  have htri : ‖S - (T + F)‖ ≤ ‖S - (T + K)‖ + ‖K - F‖ := by
    rw [hsplit]
    exact norm_add_le _ _
  linarith

/-- Every continuous invertible similarity preserves boundedness below. -/
lemma isBoundedBelow_of_similarity {S T : E →L[ℂ] E} {c : ℝ} (hc : 0 ≤ c)
    (hT : IsBoundedBelow T c) (B : E ≃L[ℂ] E)
    (hsim : S = (B : E →L[ℂ] E) * T * (B.symm : E →L[ℂ] E)) :
    ∀ x : E, c * ‖x‖ ≤ ‖(B : E →L[ℂ] E)‖ * ‖(B.symm : E →L[ℂ] E)‖ * ‖S x‖ := by
  intro x
  have hx : ‖x‖ ≤ ‖(B : E →L[ℂ] E)‖ * ‖B.symm x‖ := by
    have heq : x = (B : E →L[ℂ] E) (B.symm x) := (B.apply_symm_apply x).symm
    calc
      ‖x‖ = ‖(B : E →L[ℂ] E) (B.symm x)‖ := congrArg norm heq
      _ ≤ ‖(B : E →L[ℂ] E)‖ * ‖B.symm x‖ := ContinuousLinearMap.le_opNorm _ _
  have hTbx : c * ‖B.symm x‖ ≤ ‖(B.symm : E →L[ℂ] E)‖ * ‖S x‖ := by
    have hST : T (B.symm x) = (B.symm : E →L[ℂ] E) (S x) := by
      have h1 : S x = B (T (B.symm x)) := by
        rw [hsim]; rfl
      rw [h1]
      exact (B.symm_apply_apply (T (B.symm x))).symm
    calc
      c * ‖B.symm x‖ ≤ ‖T (B.symm x)‖ := hT (B.symm x)
      _ = ‖(B.symm : E →L[ℂ] E) (S x)‖ := by rw [hST]
      _ ≤ ‖(B.symm : E →L[ℂ] E)‖ * ‖S x‖ := ContinuousLinearMap.le_opNorm _ _
  calc
    c * ‖x‖ ≤ c * (‖(B : E →L[ℂ] E)‖ * ‖B.symm x‖) := mul_le_mul_of_nonneg_left hx hc
    _ = ‖(B : E →L[ℂ] E)‖ * (c * ‖B.symm x‖) := by ring
    _ ≤ ‖(B : E →L[ℂ] E)‖ * (‖(B.symm : E →L[ℂ] E)‖ * ‖S x‖) :=
        mul_le_mul_of_nonneg_left hTbx (norm_nonneg _)
    _ = ‖(B : E →L[ℂ] E)‖ * ‖(B.symm : E →L[ℂ] E)‖ * ‖S x‖ := by ring

/--
**No Bounded Invertible Similarity (`ModularEndpoint`, Proposition 1.3):**
If `T` is bounded below by `c > 0` while `S` has approximate null vectors on every
finite-codimensional kernel, then `S` and `T` cannot be similar via any bounded invertible
operator `B : E ≃L[ℂ] E`.
-/
theorem no_bounded_similarity_of_null_vectors {S T : E →L[ℂ] E} {c : ℝ}
    (hc : 0 < c) (hT : IsBoundedBelow T c) (hS : HasNullVectorsOnFiniteCodim S) :
    ¬ ∃ B : E ≃L[ℂ] E, S = (B : E →L[ℂ] E) * T * (B.symm : E →L[ℂ] E) := by
  rintro ⟨B, hsim⟩
  have hzero_fin : IsFiniteRankCLM (0 : E →L[ℂ] E) := by
    unfold IsFiniteRankCLM
    have hrange : LinearMap.range (0 : E →L[ℂ] E).toLinearMap = ⊥ := LinearMap.range_zero
    rw [hrange]
    infer_instance
  set M : ℝ := ‖(B : E →L[ℂ] E)‖ * ‖(B.symm : E →L[ℂ] E)‖ + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ ‖(B : E →L[ℂ] E)‖ * ‖(B.symm : E →L[ℂ] E)‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith
  obtain ⟨x, _, hx1, hSx⟩ := hS 0 hzero_fin (c / M) (div_pos hc hM_pos)
  have hbound := isBoundedBelow_of_similarity hc.le hT B hsim x
  rw [hx1, mul_one] at hbound
  have hMle : ‖(B : E →L[ℂ] E)‖ * ‖(B.symm : E →L[ℂ] E)‖ ≤ M := by linarith
  have hlt : ‖(B : E →L[ℂ] E)‖ * ‖(B.symm : E →L[ℂ] E)‖ * ‖S x‖ < c := by
    calc
      ‖(B : E →L[ℂ] E)‖ * ‖(B.symm : E →L[ℂ] E)‖ * ‖S x‖
          ≤ M * ‖S x‖ := mul_le_mul_of_nonneg_right hMle (norm_nonneg _)
      _ < M * (c / M) := mul_lt_mul_of_pos_left hSx hM_pos
      _ = c := mul_div_cancel₀ c hM_pos.ne'
  linarith

/--
Specialization of Proposition 1.3 to the endpoint lower bound `c = e^{-u}` (`u ∈ ℝ`):
the essential distance is at least `e^{-u}` and no bounded invertible similarity exists.
-/
theorem modular_endpoint_wall_at_u {S T : E →L[ℂ] E} (u : ℝ)
    (hT : IsBoundedBelow T (Real.exp (-u))) (hS : HasNullVectorsOnFiniteCodim S) :
    (∀ K ∈ closure {F : E →L[ℂ] E | IsFiniteRankCLM F}, Real.exp (-u) ≤ ‖S - (T + K)‖) ∧
      ¬ ∃ B : E ≃L[ℂ] E, S = (B : E →L[ℂ] E) * T * (B.symm : E →L[ℂ] E) :=
  ⟨fun _ hK => essential_wall_compact_closure hT hS hK,
   no_bounded_similarity_of_null_vectors (Real.exp_pos (-u)) hT hS⟩

#print axioms essential_wall_finite_rank
#print axioms essential_wall_compact_closure
#print axioms no_bounded_similarity_of_null_vectors
#print axioms modular_endpoint_wall_at_u

end ModularEndpoint.EssentialWall
