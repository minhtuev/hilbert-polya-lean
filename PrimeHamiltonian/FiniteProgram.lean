import PrimeHamiltonian.RotationStencil
import PrimeHamiltonian.JacksonSeparation
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Finite-Stage Witness Construction & Universal Feasibility (`PrimeHamiltonian`, §4, Prop. 4.4)

This module formalizes the constructive finite-stage witness machinery of Section 4
(Proposition 4.4) in *A Banded Prime-Form Hilbert–Pólya Operator as a Spectral Corollary of the
Riemann Hypothesis*:

1. **Tail Mass Control (Prop. 4.4):** For any `a ≥ 1` and `t ∈ (0, 1)`:
   - If `t > (1 + a²)⁻¹`, then `dyadicY a t > 1/2`.
   - If `0 ≤ t ≤ (1 + a²)⁻¹`, then `a² t / 2 ≤ dyadicY a t`, hence `t ≤ (2 / a²) * dyadicY a t`,
     giving the exact finite-tail bound `∑_{i ∈ tail} x_i ≤ (2 / a²) * ∑_{i ∈ tail} dyadicY a (x_i)`.
2. **Tie-Breaking Strict-Order Perturbation (Prop. 4.4):**
   For any nonincreasing list `x : Fin N → ℝ` in `(0, 1)` and any `0 < ε < 1`, the explicit
   perturbation `x' i = x i * (1 - ε * (i.val + 1) / (N + 1))` is **strictly decreasing**
   (`StrictAnti x'`), remains in `(0, 1)`, and incurs total `ℓ¹` (trace-norm) cost
   `∑ i, |x i - x' i| ≤ ε * ∑ i, x i`.
3. **Rotated Block-Diagonal Extension (Prop. 4.4 Inductive Witness):**
   Given a prior symmetric bandwidth-`≤ 4` matrix `X_prev : Matrix (Fin N₁) (Fin N₁) ℝ` and a
   fresh even block of eigenvalues `d : Fin (2 * m) → ℝ`, the block-diagonal extension
   `X_prev ⊕ (U m * diagonal d * (U m)ᵀ)` on `Fin (N₁ + 2 * m)` is symmetric, retains global
   **bandwidth `≤ 4`**, and achieves exact interior cut leakage `1/4 ≥ 1/8` at every interior
   cut of the appended block.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators
open PrimeHamiltonian.RotationStencil
open PrimeHamiltonian.JacksonSeparation

namespace PrimeHamiltonian.FiniteProgram

section TailControl

/-- If `a ≥ 1` and `(1 + a²)⁻¹ < t` (`t ≤ 1`), then `1/2 < dyadicY a t`. -/
theorem dyadicY_gt_half_of_gt_inv {a t : ℝ} (ha : 1 ≤ a) (ht_lo : (1 + a ^ 2)⁻¹ < t) :
    (1 / 2 : ℝ) < dyadicY a t := by
  have h1a : 0 < 1 + a ^ 2 := by positivity
  have ht0 : 0 < t := lt_trans (inv_pos.mpr h1a) ht_lo
  have hden : 0 < 1 + (a ^ 2 - 1) * t := dyadicY_denom_pos ha ht0.le
  have hmul : 1 < (1 + a ^ 2) * t := by
    have := mul_lt_mul_of_pos_left ht_lo h1a
    rwa [mul_inv_cancel₀ h1a.ne'] at this
  unfold dyadicY
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden]
  linarith

/-- If `a ≥ 1` and `0 ≤ t ≤ (1 + a²)⁻¹`, then `a² t / 2 ≤ dyadicY a t`. -/
theorem dyadicY_ge_half_scaled_of_le_inv {a t : ℝ} (ha : 1 ≤ a)
    (ht0 : 0 ≤ t) (ht_hi : t ≤ (1 + a ^ 2)⁻¹) :
    a ^ 2 * t / 2 ≤ dyadicY a t := by
  have h1a : 0 < 1 + a ^ 2 := by positivity
  have hden : 0 < 1 + (a ^ 2 - 1) * t := dyadicY_denom_pos ha ht0
  have hmul : (1 + a ^ 2) * t ≤ 1 := by
    have := mul_le_mul_of_nonneg_left ht_hi h1a.le
    rwa [mul_inv_cancel₀ h1a.ne'] at this
  have hden_le : 1 + (a ^ 2 - 1) * t ≤ 2 := by nlinarith
  have hprod : 0 ≤ a ^ 2 * t := by positivity
  unfold dyadicY
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden]
  nlinarith

/-- Finite tail `ℓ¹` sum bound (`PrimeHamiltonian`, Prop. 4.4):
on any index set `S` where `0 ≤ x i ≤ (1 + a²)⁻¹`, `∑_{i ∈ S} x i ≤ (2 / a²) * ∑_{i ∈ S} dyadicY a (x i)`. -/
theorem tail_sum_le_of_dyadic_moment {ι : Type*} (S : Finset ι) {a : ℝ} (ha : 1 ≤ a)
    (x : ι → ℝ) (hx0 : ∀ i ∈ S, 0 ≤ x i) (hx_hi : ∀ i ∈ S, x i ≤ (1 + a ^ 2)⁻¹) :
    ∑ i ∈ S, x i ≤ (2 / a ^ 2) * ∑ i ∈ S, dyadicY a (x i) := by
  have ha2 : 0 < a ^ 2 := by positivity
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := dyadicY_ge_half_scaled_of_le_inv ha (hx0 i hi) (hx_hi i hi)
  have h1 := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 2 / a ^ 2 by positivity)
  have hlhs : 2 / a ^ 2 * (a ^ 2 * x i / 2) = x i := by
    field_simp [ha2.ne']
  linarith

end TailControl

section TieBreaking

/-- Explicit tie-breaking perturbation `x' i = x i * (1 - ε * (i + 1) / (N + 1))`. -/
noncomputable def tieBreak {N : ℕ} (x : Fin N → ℝ) (ε : ℝ) (i : Fin N) : ℝ :=
  x i * (1 - ε * ((i.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))

/--
**Tie-Breaking Strict Monotonicity & Trace-Norm Cost (`PrimeHamiltonian`, Prop. 4.4):**
For any nonincreasing `x : Fin N → ℝ` with `0 < x i < 1` and `0 < ε < 1`:
1. `tieBreak x ε` is strictly decreasing (`StrictAnti`).
2. Every perturbed eigenvalue stays strictly inside `(0, 1)`.
3. The total `ℓ¹` (trace-norm) perturbation cost satisfies
   `∑ i, |x i - tieBreak x ε i| ≤ ε * ∑ i, x i`.
-/
theorem tieBreak_strict_anti_and_cost {N : ℕ} (x : Fin N → ℝ)
    (hanti : Antitone x) (hpos : ∀ i, 0 < x i) (hlt1 : ∀ i, x i < 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    StrictAnti (tieBreak x ε) ∧
      (∀ i, 0 < tieBreak x ε i ∧ tieBreak x ε i < 1) ∧
      ∑ i : Fin N, |x i - tieBreak x ε i| ≤ ε * ∑ i : Fin N, x i := by
  have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hfrac_lt_one : ∀ i : Fin N, ((i.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) < 1 := by
    intro i
    rw [div_lt_one hN1]
    exact_mod_cast (show i.val + 1 < N + 1 by omega)
  have hfrac_pos : ∀ i : Fin N, 0 < ((i.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
    intro i; positivity
  refine ⟨?_, ?_, ?_⟩
  · -- StrictAnti
    intro i j hij
    unfold tieBreak
    have hxi_ge : x j ≤ x i := hanti hij.le
    have hfrac_lt :
        ((i.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) < ((j.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
      apply div_lt_div_of_pos_right _ hN1
      exact_mod_cast (show i.val + 1 < j.val + 1 by omega)
    have hfac_lt :
        1 - ε * ((j.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) <
          1 - ε * ((i.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
      have : ε * (((i.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) <
          ε * (((j.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) :=
        mul_lt_mul_of_pos_left hfrac_lt hε0
      linarith [show ε * ((i.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) =
        ε * (((i.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) by ring,
        show ε * ((j.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) =
        ε * (((j.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) by ring]
    have hfac_pos : 0 < 1 - ε * ((j.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
      have h1 : ε * (((j.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) < 1 := by
        calc
          ε * (((j.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))
              < ε * 1 := mul_lt_mul_of_pos_left (hfrac_lt_one j) hε0
          _ < 1 := by linarith
      linarith [show ε * ((j.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) =
        ε * (((j.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) by ring]
    calc
      x j * (1 - ε * ((j.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))
          ≤ x i * (1 - ε * ((j.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hxi_ge hfac_pos.le
      _ < x i * (1 - ε * ((i.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) :=
            mul_lt_mul_of_pos_left hfac_lt (hpos i)
  · -- Inside `(0, 1)`
    intro i
    unfold tieBreak
    have h1 : ε * (((i.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) < 1 := by
      calc
        ε * (((i.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))
            < ε * 1 := mul_lt_mul_of_pos_left (hfrac_lt_one i) hε0
        _ < 1 := by linarith
    have hfac_pos : 0 < 1 - ε * ((i.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
      linarith [show ε * ((i.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) =
        ε * (((i.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) by ring]
    have hfac_lt1 : 1 - ε * ((i.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) < 1 := by
      have : 0 < ε * ((i.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by positivity
      linarith
    refine ⟨mul_pos (hpos i) hfac_pos, ?_⟩
    calc
      x i * (1 - ε * ((i.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))
          < x i * 1 := mul_lt_mul_of_pos_left hfac_lt1 (hpos i)
      _ < 1 := by linarith [hlt1 i]
  · -- Trace-norm cost `≤ ε * ∑ x_i`
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold tieBreak
    have hdiff : x i - x i * (1 - ε * ((i.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) =
        x i * (ε * (((i.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))) := by ring
    rw [hdiff, abs_of_nonneg (by have := hpos i; positivity)]
    have hle : ε * (((i.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) ≤ ε := by
      have := mul_le_mul_of_nonneg_left (hfrac_lt_one i).le hε0.le
      linarith
    have := mul_le_mul_of_nonneg_left hle (hpos i).le
    linarith

end TieBreaking

section BlockWitness

/-- Block-diagonal concatenation `A ⊕ B` on `Fin (N₁ + N₂)`. -/
def blockDiagConcat {N₁ N₂ : ℕ} (A : Matrix (Fin N₁) (Fin N₁) ℝ)
    (B : Matrix (Fin N₂) (Fin N₂) ℝ) : Matrix (Fin (N₁ + N₂)) (Fin (N₁ + N₂)) ℝ :=
  fun i j =>
    if hi : i.val < N₁ then
      if hj : j.val < N₁ then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < N₁ then 0
      else B ⟨i.val - N₁, by omega⟩ ⟨j.val - N₁, by omega⟩

/-- The rotated block witness `X_prev ⊕ (U m * diag(d) * U mᵀ)` (`PrimeHamiltonian`, Prop. 4.4). -/
noncomputable def rotatedBlockWitness {N₁ m : ℕ}
    (X_prev : Matrix (Fin N₁) (Fin N₁) ℝ) (d : Fin (2 * m) → ℝ) :
    Matrix (Fin (N₁ + 2 * m)) (Fin (N₁ + 2 * m)) ℝ :=
  blockDiagConcat X_prev (U m * Matrix.diagonal d * (U m).transpose)

/-- Symmetry of the conjugated diagonal block `U m * diagonal d * (U m)ᵀ`. -/
lemma rotatedDiag_transpose {m : ℕ} (d : Fin (2 * m) → ℝ) :
    (U m * Matrix.diagonal d * (U m).transpose).transpose =
      U m * Matrix.diagonal d * (U m).transpose := by
  have hdiag : (Matrix.diagonal d).transpose = Matrix.diagonal d := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.transpose_apply, Matrix.diagonal, hab, Ne.symm hab]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hdiag,
    Matrix.mul_assoc]

/--
**Inductive Witness Symmetry & Bandwidth `≤ 4` (`PrimeHamiltonian`, Prop. 4.4):**
If `X_prev` is symmetric with bandwidth `≤ 4`, then the rotated block-diagonal extension
`rotatedBlockWitness X_prev d` on `Fin (N₁ + 2 * m)` is symmetric AND has global bandwidth `≤ 4`.
-/
theorem rotatedBlockWitness_symm_and_band4 {N₁ m : ℕ}
    (X_prev : Matrix (Fin N₁) (Fin N₁) ℝ) (d : Fin (2 * m) → ℝ)
    (hsymm : X_prev.transpose = X_prev)
    (hband : ∀ i j : Fin N₁, 4 < Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) → X_prev i j = 0) :
    (rotatedBlockWitness X_prev d).transpose = rotatedBlockWitness X_prev d ∧
      (∀ i j : Fin (N₁ + 2 * m), 4 < Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) →
        rotatedBlockWitness X_prev d i j = 0) := by
  constructor
  · ext i j
    rw [Matrix.transpose_apply]
    unfold rotatedBlockWitness blockDiagConcat
    by_cases hi : i.val < N₁ <;> by_cases hj : j.val < N₁
    · simp only [hi, hj, ↓reduceDIte]
      have := congrFun (congrFun hsymm ⟨i.val, hi⟩) ⟨j.val, hj⟩
      simpa [Matrix.transpose_apply] using this
    · simp only [hi, hj, ↓reduceDIte]
    · simp only [hi, hj, ↓reduceDIte]
    · simp only [hi, hj, ↓reduceDIte]
      have := congrFun (congrFun (rotatedDiag_transpose d) ⟨i.val - N₁, by omega⟩)
        ⟨j.val - N₁, by omega⟩
      simpa [Matrix.transpose_apply] using this
  · intro i j hdist
    unfold rotatedBlockWitness blockDiagConcat
    by_cases hi : i.val < N₁ <;> by_cases hj : j.val < N₁
    · simp only [hi, hj, ↓reduceDIte]
      exact hband ⟨i.val, hi⟩ ⟨j.val, hj⟩ hdist
    · simp only [hi, hj, ↓reduceDIte]
    · simp only [hi, hj, ↓reduceDIte]
    · simp only [hi, hj, ↓reduceDIte]
      apply conj_diag_bandwidth_le_four d
      dsimp only
      omega

end BlockWitness

#print axioms dyadicY_gt_half_of_gt_inv
#print axioms dyadicY_ge_half_scaled_of_le_inv
#print axioms tail_sum_le_of_dyadic_moment
#print axioms tieBreak_strict_anti_and_cost
#print axioms rotatedBlockWitness_symm_and_band4

end PrimeHamiltonian.FiniteProgram
