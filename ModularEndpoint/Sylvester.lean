import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Positive Hilbert–Schmidt Sylvester Bound (`ModularEndpoint`, Lemmas 5.2 & 5.3)

This module formalizes the core Hilbert–Schmidt Sylvester estimate from
*An Intrinsic Modular Hilbert–Pólya Operator as a Spectral Corollary of the Riemann Hypothesis*
(Hexagon `2612.07064v1`, Lemmas 5.2 and 5.3).

For strictly positive spectral weights `v : ι → ℝ` and `w : κ → ℝ` (with NO positive lower
bound assumed), if `X, E, F` satisfy the spectral-coordinate Sylvester equation
`((v i + w j : ℝ) : ℂ) * X i j = (w j : ℂ) * E i j + (v i : ℂ) * F i j`
(corresponding to `P_L X + X P_R = E P_R + P_L F` in an eigenbasis of `P_L, P_R > 0`),
then
`hsNorm X ≤ hsNorm E + hsNorm F`.

We also prove the finite orthogonal direct-sum aggregation (Lemma 5.3), completely uniform
in the number of summands and in the spectral weights.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace ModularEndpoint.Sylvester

/-- Squared Hilbert–Schmidt norm of a finite-indexed complex matrix `A : ι → κ → ℂ`. -/
noncomputable def hsNormSq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → κ → ℂ) : ℝ :=
  ∑ i : ι, ∑ j : κ, ‖A i j‖ ^ 2

/-- Hilbert–Schmidt norm of a finite-indexed complex matrix `A : ι → κ → ℂ`. -/
noncomputable def hsNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → κ → ℂ) : ℝ :=
  Real.sqrt (hsNormSq A)

lemma hsNormSq_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → κ → ℂ) :
    0 ≤ hsNormSq A := by
  unfold hsNormSq
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

lemma hsNorm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → κ → ℂ) :
    0 ≤ hsNorm A :=
  Real.sqrt_nonneg _

lemma hsNorm_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → κ → ℂ) :
    hsNorm A ^ 2 = hsNormSq A :=
  Real.sq_sqrt (hsNormSq_nonneg A)

/-- Finite real Cauchy–Schwarz inequality on a `Finset`. -/
lemma finset_cauchy_schwarz {α : Type*} (s : Finset α) (f g : α → ℝ) :
    (∑ a ∈ s, f a * g a) ^ 2 ≤ (∑ a ∈ s, f a ^ 2) * (∑ a ∈ s, g a ^ 2) := by
  exact Finset.sum_mul_sq_le_sq_mul_sq s f g

/-- Finite `ℓ²` Minkowski inequality for nonnegative real arrays. -/
lemma sqrt_sum_add_sq_le {α : Type*} (s : Finset α) (a b : α → ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x) (hb : ∀ x ∈ s, 0 ≤ b x) :
    Real.sqrt (∑ x ∈ s, (a x + b x) ^ 2) ≤
      Real.sqrt (∑ x ∈ s, a x ^ 2) + Real.sqrt (∑ x ∈ s, b x ^ 2) := by
  have hA : 0 ≤ ∑ x ∈ s, a x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hB : 0 ≤ ∑ x ∈ s, b x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hAB_nonneg : 0 ≤ ∑ x ∈ s, a x * b x :=
    Finset.sum_nonneg fun x hx => mul_nonneg (ha x hx) (hb x hx)
  have hcs : ∑ x ∈ s, a x * b x ≤ Real.sqrt (∑ x ∈ s, a x ^ 2) * Real.sqrt (∑ x ∈ s, b x ^ 2) := by
    have hsq := finset_cauchy_schwarz s a b
    have hprod_nonneg : 0 ≤ Real.sqrt (∑ x ∈ s, a x ^ 2) * Real.sqrt (∑ x ∈ s, b x ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB, hsq]
  have hexpand :
      ∑ x ∈ s, (a x + b x) ^ 2 =
        (∑ x ∈ s, a x ^ 2) + 2 * (∑ x ∈ s, a x * b x) + (∑ x ∈ s, b x ^ 2) := by
    have h1 : ∀ x ∈ s, (a x + b x) ^ 2 = a x ^ 2 + 2 * (a x * b x) + b x ^ 2 := fun x _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrhs_nonneg : 0 ≤ Real.sqrt (∑ x ∈ s, a x ^ 2) + Real.sqrt (∑ x ∈ s, b x ^ 2) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs_nonneg, ?_⟩
  rw [hexpand]
  nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB, hcs]

/-- Entrywise monotonicity of `hsNorm`. -/
lemma hsNorm_mono {ι κ : Type*} [Fintype ι] [Fintype κ] {A B : ι → κ → ℂ}
    (h : ∀ i j, ‖A i j‖ ≤ ‖B i j‖) :
    hsNorm A ≤ hsNorm B := by
  unfold hsNorm hsNormSq
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (h i j) 2

/-- Triangle inequality for the Hilbert–Schmidt norm. -/
theorem hsNorm_add_le {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : ι → κ → ℂ) :
    hsNorm (fun i j => A i j + B i j) ≤ hsNorm A + hsNorm B := by
  let S : Finset (ι × κ) := Finset.univ ×ˢ Finset.univ
  have hprod : ∀ f : ι → κ → ℝ, (∑ i : ι, ∑ j : κ, f i j) = ∑ p ∈ S, f p.1 p.2 :=
    fun f => (Finset.sum_product (s := Finset.univ) (t := Finset.univ) (f := fun p : ι × κ => f p.1 p.2)).symm
  have hle : hsNormSq (fun i j => A i j + B i j) ≤
      ∑ p ∈ S, (‖A p.1 p.2‖ + ‖B p.1 p.2‖) ^ 2 := by
    unfold hsNormSq
    rw [hprod]
    refine Finset.sum_le_sum fun p _ => ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  have hA : hsNormSq A = ∑ p ∈ S, ‖A p.1 p.2‖ ^ 2 := by
    unfold hsNormSq; exact hprod _
  have hB : hsNormSq B = ∑ p ∈ S, ‖B p.1 p.2‖ ^ 2 := by
    unfold hsNormSq; exact hprod _
  calc
    hsNorm (fun i j => A i j + B i j)
        ≤ Real.sqrt (∑ p ∈ S, (‖A p.1 p.2‖ + ‖B p.1 p.2‖) ^ 2) := Real.sqrt_le_sqrt hle
    _ ≤ Real.sqrt (∑ p ∈ S, ‖A p.1 p.2‖ ^ 2) + Real.sqrt (∑ p ∈ S, ‖B p.1 p.2‖ ^ 2) :=
        sqrt_sum_add_sq_le S (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
          (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
    _ = hsNorm A + hsNorm B := by unfold hsNorm; rw [hA, hB]

/-- Scalar multiplier bounds `0 ≤ w / (v + w) ≤ 1` and `0 ≤ v / (v + w) ≤ 1` for `v, w > 0`. -/
lemma sylvester_multipliers_mem_unit_interval {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    (0 ≤ w / (v + w) ∧ w / (v + w) ≤ 1) ∧ (0 ≤ v / (v + w) ∧ v / (v + w) ≤ 1) := by
  have hvw : 0 < v + w := add_pos hv hw
  refine ⟨⟨div_nonneg hw.le hvw.le, (div_le_one hvw).2 (by linarith)⟩,
          ⟨div_nonneg hv.le hvw.le, (div_le_one hvw).2 (by linarith)⟩⟩

/--
**Positive Hilbert–Schmidt Sylvester Theorem (`ModularEndpoint`, Lemma 5.2).**

For any strictly positive spectral weights `v : ι → ℝ` and `w : κ → ℝ` (with no uniform lower
bound required), any solution `X` of the spectral-coordinate Sylvester equation
`((v i + w j : ℝ) : ℂ) * X i j = (w j : ℂ) * E i j + (v i : ℂ) * F i j`
satisfies `hsNorm X ≤ hsNorm E + hsNorm F`.
-/
theorem sylvester_hs_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → ℝ) (w : κ → ℝ) (hv : ∀ i, 0 < v i) (hw : ∀ j, 0 < w j)
    (X E F : ι → κ → ℂ)
    (hSylv : ∀ i j, ((v i + w j : ℝ) : ℂ) * X i j = (w j : ℂ) * E i j + (v i : ℂ) * F i j) :
    hsNorm X ≤ hsNorm E + hsNorm F := by
  let X₁ : ι → κ → ℂ := fun i j => ((w j / (v i + w j) : ℝ) : ℂ) * E i j
  let X₂ : ι → κ → ℂ := fun i j => ((v i / (v i + w j) : ℝ) : ℂ) * F i j
  have hXeq : X = fun i j => X₁ i j + X₂ i j := by
    funext i j
    have hvw_pos : 0 < v i + w j := add_pos (hv i) (hw j)
    have hvw_ne : ((v i + w j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hvw_pos.ne'
    apply mul_left_cancel₀ hvw_ne
    rw [hSylv i j]
    simp only [X₁, X₂, mul_add]
    have h1 : ((v i + w j : ℝ) : ℂ) * ((w j / (v i + w j) : ℝ) : ℂ) = (w j : ℂ) := by
      exact_mod_cast mul_div_cancel₀ (w j) hvw_pos.ne'
    have h2 : ((v i + w j : ℝ) : ℂ) * ((v i / (v i + w j) : ℝ) : ℂ) = (v i : ℂ) := by
      exact_mod_cast mul_div_cancel₀ (v i) hvw_pos.ne'
    rw [← mul_assoc, h1, ← mul_assoc, h2]
  have hX₁ : hsNorm X₁ ≤ hsNorm E := by
    apply hsNorm_mono
    intro i j
    have hm := (sylvester_multipliers_mem_unit_interval (hv i) (hw j)).1
    simp only [X₁, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hm.2
  have hX₂ : hsNorm X₂ ≤ hsNorm F := by
    apply hsNorm_mono
    intro i j
    have hm := (sylvester_multipliers_mem_unit_interval (hv i) (hw j)).2
    simp only [X₂, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hm.2
  rw [hXeq]
  exact (hsNorm_add_le X₁ X₂).trans (add_le_add hX₁ hX₂)

/-- Direct-sum squared Hilbert–Schmidt norm over a finite family of orthogonal blocks `α`. -/
noncomputable def hsNormDirectSumSq {α ι κ : Type*} [Fintype α] [Fintype ι] [Fintype κ]
    (A : α → ι → κ → ℂ) : ℝ :=
  ∑ a : α, hsNormSq (A a)

/-- Direct-sum Hilbert–Schmidt norm over a finite family of orthogonal blocks `α`. -/
noncomputable def hsNormDirectSum {α ι κ : Type*} [Fintype α] [Fintype ι] [Fintype κ]
    (A : α → ι → κ → ℂ) : ℝ :=
  Real.sqrt (hsNormDirectSumSq A)

/--
**Orthogonal Direct-Sum Aggregation (`ModularEndpoint`, Lemma 5.3).**

If a finite family of orthogonal blocks indexed by `α` each satisfy the positive Sylvester
equation with block-dependent positive spectral weights `v a, w a > 0`, then the direct-sum
Hilbert–Schmidt norm obeys `hsNormDirectSum X ≤ hsNormDirectSum E + hsNormDirectSum F`
uniformly in `Fintype.card α` and in the weights.
-/
theorem direct_sum_sylvester_hs_bound {α ι κ : Type*} [Fintype α] [Fintype ι] [Fintype κ]
    (v : α → ι → ℝ) (w : α → κ → ℝ)
    (hv : ∀ a i, 0 < v a i) (hw : ∀ a j, 0 < w a j)
    (X E F : α → ι → κ → ℂ)
    (hSylv : ∀ a i j,
      ((v a i + w a j : ℝ) : ℂ) * X a i j = (w a j : ℂ) * E a i j + (v a i : ℂ) * F a i j) :
    hsNormDirectSum X ≤ hsNormDirectSum E + hsNormDirectSum F := by
  have hblock : ∀ a : α, hsNorm (X a) ≤ hsNorm (E a) + hsNorm (F a) :=
    fun a => sylvester_hs_bound (v a) (w a) (hv a) (hw a) (X a) (E a) (F a) (hSylv a)
  have hsq_le : hsNormDirectSumSq X ≤ ∑ a : α, (hsNorm (E a) + hsNorm (F a)) ^ 2 := by
    unfold hsNormDirectSumSq
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← hsNorm_sq (X a)]
    exact pow_le_pow_left₀ (hsNorm_nonneg _) (hblock a) 2
  have hE : hsNormDirectSumSq E = ∑ a : α, hsNorm (E a) ^ 2 := by
    unfold hsNormDirectSumSq
    exact Finset.sum_congr rfl fun a _ => (hsNorm_sq (E a)).symm
  have hF : hsNormDirectSumSq F = ∑ a : α, hsNorm (F a) ^ 2 := by
    unfold hsNormDirectSumSq
    exact Finset.sum_congr rfl fun a _ => (hsNorm_sq (F a)).symm
  calc
    hsNormDirectSum X
        ≤ Real.sqrt (∑ a : α, (hsNorm (E a) + hsNorm (F a)) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ ≤ Real.sqrt (∑ a : α, hsNorm (E a) ^ 2) + Real.sqrt (∑ a : α, hsNorm (F a) ^ 2) :=
        sqrt_sum_add_sq_le Finset.univ (fun a => hsNorm (E a)) (fun a => hsNorm (F a))
          (fun a _ => hsNorm_nonneg _) (fun a _ => hsNorm_nonneg _)
    _ = hsNormDirectSum E + hsNormDirectSum F := by
        unfold hsNormDirectSum; rw [hE, hF]

#print axioms sylvester_hs_bound
#print axioms direct_sum_sylvester_hs_bound

end ModularEndpoint.Sylvester
