import ModularEndpoint.Sylvester
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Site Confinement, Column Sylvester Bound & Bandwidth-4 Compactness (`PrimeHamiltonian`, §5)

This module formalizes three core operator-theoretic theorems from Section 5 of
*A Banded Prime-Form Hilbert–Pólya Operator as a Spectral Corollary of the Riemann Hypothesis*:

1. **Order Condition ⇒ Bandwidth `≤ r` for All Spectral Functions (Proposition 5.2(1)):**
   Given a finite spectral resolution with positive eigenvalues `lam : Fin N → ℝ` and
   site-eigenbasis overlaps `U : Fin N → Fin N → ℂ` (satisfying orthogonality `∑ α, conj(U i α) U j α = 0`
   for `i ≠ j`), if the site order condition holds whenever `j > i + r` (every eigenvalue in
   the spectral support of site `i` is `≥` every eigenvalue in the spectral support of site `j`),
   then for EVERY function `f : ℝ → ℂ`, the matrix entry
   `∑ α, f (lam α) * conj (U i α) * U j α` vanishes whenever `j > i + r`.
2. **Column Sylvester Square-Root Bound (Proposition 5.3(2), eq. (5.5)):**
   For positive spectral weights bounded below by `δ > 0`, any solution `Z` of the Sylvester
   equation `(λ_i + μ_j) Z_{ij} = W_{ij}` obeys `hsNorm Z ≤ (1 / (2 * δ)) * hsNorm W`.
   Specializing to `δ = √(1/β - 1)` and `hsNorm W ≤ α⁻² * E` yields the exact certified
   enclosure `hsNorm Z ≤ E / (2 * α² * √(1/β - 1))`.
3. **Bandwidth-4 Operator-Norm Tail Bound (Proposition 5.6 final step):**
   Any matrix `C` of bandwidth `≤ 4` (`|i - j| > 4 → C i j = 0`) whose columns past `m` have
   `ℓ²`-norm at most `ε` obeys the Schur/Cauchy–Schwarz bound `‖C v‖₂ ≤ 3 * ε * ‖v‖₂` on vectors
   supported past `m` (since each row meets at most `9 = 3²` columns).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators
open ModularEndpoint.Sylvester

namespace PrimeHamiltonian.SiteConfinement

section SpectralBandwidth

/--
**Order Condition Implies Bandwidth `≤ r` for Every Function `f(X)` (`PrimeHamiltonian`, Prop. 5.2(1)):**
If `i ≠ j` have orthogonal site vectors (`∑ α, star (U i α) * U j α = 0`) and their spectral
supports are ordered (`U i α ≠ 0 → U j β ≠ 0 → lam β ≤ lam α`), then for EVERY function
`f : ℝ → ℂ`, the functional-calculus cross entry `∑ α, f (lam α) * (star (U i α) * U j α)` is `0`.
-/
theorem functional_calculus_vanishes_of_ordered_supports {ι : Type*} [Fintype ι]
    (lam : ι → ℝ) (ui uj : ι → ℂ)
    (horth : ∑ α : ι, star (ui α) * uj α = 0)
    (hord : ∀ α β : ι, ui α ≠ 0 → uj β ≠ 0 → lam β ≤ lam α)
    (f : ℝ → ℂ) :
    ∑ α : ι, f (lam α) * (star (ui α) * uj α) = 0 := by
  -- Either no `α` lies in the common support `{α | ui α ≠ 0 ∧ uj α ≠ 0}`, or all such `α` share
  -- a single common eigenvalue `λ_*`:
  by_cases hex : ∃ α₀ : ι, ui α₀ ≠ 0 ∧ uj α₀ ≠ 0
  · obtain ⟨α₀, hi₀, hj₀⟩ := hex
    have hconst : ∀ α : ι, f (lam α) * (star (ui α) * uj α) =
        f (lam α₀) * (star (ui α) * uj α) := by
      intro α
      by_cases h1 : ui α = 0
      · simp [h1]
      · by_cases h2 : uj α = 0
        · simp [h2]
        · have hle1 : lam α ≤ lam α₀ := hord α₀ α hi₀ h2
          have hle2 : lam α₀ ≤ lam α := hord α α₀ h1 hj₀
          rw [le_antisymm hle1 hle2]
    rw [Finset.sum_congr rfl (fun α _ => hconst α), ← Finset.mul_sum, horth, mul_zero]
  · push Not at hex
    refine Finset.sum_eq_zero fun α _ => ?_
    by_cases h1 : ui α = 0
    · simp [h1]
    · rw [hex α h1]; simp

end SpectralBandwidth

section ColumnSylvester

/--
**Positive-Gap Sylvester HS Bound (`PrimeHamiltonian`, Prop. 5.3(2)):**
If `δ > 0`, `∀ i, δ ≤ lam i`, `∀ j, δ ≤ mu j`, and `((lam i + mu j : ℝ) : ℂ) * Z i j = W i j`,
then `hsNorm Z ≤ (1 / (2 * δ)) * hsNorm W`.
-/
theorem gapped_sylvester_hs_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    {δ : ℝ} (hδ : 0 < δ) (lam : ι → ℝ) (mu : κ → ℝ)
    (hlam : ∀ i, δ ≤ lam i) (hmu : ∀ j, δ ≤ mu j)
    (Z W : ι → κ → ℂ)
    (hSylv : ∀ i j, ((lam i + mu j : ℝ) : ℂ) * Z i j = W i j) :
    hsNorm Z ≤ (1 / (2 * δ)) * hsNorm W := by
  have hsq : hsNormSq Z ≤ (1 / (2 * δ)) ^ 2 * hsNormSq W := by
    unfold hsNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hsum_ge : 2 * δ ≤ lam i + mu j := by linarith [hlam i, hmu j]
    have hsum_pos : 0 < lam i + mu j := by linarith
    have hnorm_eq : (lam i + mu j) * ‖Z i j‖ = ‖W i j‖ := by
      have h := congrArg norm (hSylv i j)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsum_pos] at h
      exact h
    have hZ_le : ‖Z i j‖ ≤ (1 / (2 * δ)) * ‖W i j‖ := by
      have h2δ : 0 < 2 * δ := by linarith
      rw [one_div, inv_mul_eq_div, le_div_iff₀ h2δ]
      nlinarith [norm_nonneg (Z i j)]
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hZ_le 2
    linarith [show ((1 / (2 * δ)) * ‖W i j‖) ^ 2 = (1 / (2 * δ)) ^ 2 * ‖W i j‖ ^ 2 by ring]
  calc
    hsNorm Z = Real.sqrt (hsNormSq Z) := rfl
    _ ≤ Real.sqrt ((1 / (2 * δ)) ^ 2 * hsNormSq W) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((1 / (2 * δ)) ^ 2) * Real.sqrt (hsNormSq W) :=
        Real.sqrt_mul (sq_nonneg _) _
    _ = (1 / (2 * δ)) * hsNorm W := by
        rw [Real.sqrt_sq (by positivity)]; rfl

/--
**Certified Column Sylvester Enclosure (`PrimeHamiltonian`, Prop. 5.3(2), eq. (5.5)):**
With `0 < α < β < 1`, `δ = √(1 / β - 1)`, and `hsNorm W ≤ E / α²`,
`hsNorm Z ≤ E / (2 * α² * √(1 / β - 1))`.
-/
theorem column_sylvester_enclosure {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α β E : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (lam : ι → ℝ) (mu : κ → ℝ)
    (hlam : ∀ i, Real.sqrt (1 / β - 1) ≤ lam i)
    (hmu : ∀ j, Real.sqrt (1 / β - 1) ≤ mu j)
    (Z W : ι → κ → ℂ)
    (hSylv : ∀ i j, ((lam i + mu j : ℝ) : ℂ) * Z i j = W i j)
    (hW : hsNorm W ≤ E / α ^ 2) :
    hsNorm Z ≤ E / (2 * α ^ 2 * Real.sqrt (1 / β - 1)) := by
  have h1β : 0 < 1 / β - 1 := by
    rw [sub_pos, one_lt_div hβ0]; exact hβ1
  have hδ : 0 < Real.sqrt (1 / β - 1) := Real.sqrt_pos.mpr h1β
  have h1 := gapped_sylvester_hs_bound hδ lam mu hlam hmu Z W hSylv
  calc
    hsNorm Z ≤ (1 / (2 * Real.sqrt (1 / β - 1))) * hsNorm W := h1
    _ ≤ (1 / (2 * Real.sqrt (1 / β - 1))) * (E / α ^ 2) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
    _ = E / (2 * α ^ 2 * Real.sqrt (1 / β - 1)) := by ring

end ColumnSylvester

section BandwidthFourCompactness

/-- For any `i : ℕ`, the set of `j : Fin N` within distance `≤ 4` of `i` has cardinality `≤ 9`. -/
lemma band4_row_card_le_nine (N : ℕ) (i : Fin N) :
    (Finset.univ.filter (fun j : Fin N => Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ 4)).card ≤ 9 := by
  let f : Fin N → ℕ := fun j => j.val + 4 - i.val
  have hmaps : ∀ j ∈ Finset.univ.filter (fun j : Fin N => Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ 4),
      f j ∈ Finset.range 9 := by
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    simp only [Finset.mem_range, f]
    omega
  have hinj : Set.InjOn f (Finset.univ.filter (fun j : Fin N => Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ 4)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    ext
    simp only [f] at heq
    omega
  calc
    (Finset.univ.filter (fun j : Fin N => Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ 4)).card
        ≤ (Finset.range 9).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = 9 := Finset.card_range 9

/--
**Bandwidth-4 Operator-Norm Tail Bound (`PrimeHamiltonian`, Prop. 5.6 final step):**
If a finite matrix `C : Fin N → Fin N → ℂ` has bandwidth `≤ 4` (`|i - j| > 4 → C i j = 0`)
and every column `j` has `ℓ²`-norm `√(∑ i, ‖C i j‖²) ≤ ε`, then for EVERY vector `v : Fin N → ℂ`,
`∑ i, ‖∑ j, C i j * v j‖² ≤ 9 * ε² * ∑ j, ‖v j‖²` (i.e., operator norm `≤ 3 * ε`).
-/
theorem bandwidth_four_opNorm_sq_le {N : ℕ} (C : Fin N → Fin N → ℂ)
    (hband : ∀ i j : Fin N, 4 < Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) → C i j = 0)
    {ε : ℝ}
    (hcol : ∀ j : Fin N, ∑ i : Fin N, ‖C i j‖ ^ 2 ≤ ε ^ 2)
    (v : Fin N → ℂ) :
    ∑ i : Fin N, ‖∑ j : Fin N, C i j * v j‖ ^ 2 ≤ 9 * ε ^ 2 * ∑ j : Fin N, ‖v j‖ ^ 2 := by
  have hrow : ∀ i : Fin N,
      ‖∑ j : Fin N, C i j * v j‖ ^ 2 ≤ 9 * ∑ j : Fin N, ‖C i j‖ ^ 2 * ‖v j‖ ^ 2 := by
    intro i
    let S := Finset.univ.filter (fun j : Fin N => Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ 4)
    have hsum_eq : ∑ j : Fin N, C i j * v j = ∑ j ∈ S, C i j * v j := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      have hgt : 4 < Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
        exact hj
      rw [hband i j hgt, zero_mul]
    rw [hsum_eq]
    have htri : ‖∑ j ∈ S, C i j * v j‖ ≤ ∑ j ∈ S, 1 * (‖C i j‖ * ‖v j‖) := by
      calc
        ‖∑ j ∈ S, C i j * v j‖ ≤ ∑ j ∈ S, ‖C i j * v j‖ := norm_sum_le S _
        _ = ∑ j ∈ S, 1 * (‖C i j‖ * ‖v j‖) := by simp
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun j => ‖C i j‖ * ‖v j‖)
    have hcard : (∑ _j ∈ S, (1 : ℝ) ^ 2) ≤ 9 := by
      simpa using (Nat.cast_le (α := ℝ)).mpr (band4_row_card_le_nine N i)
    have hsub_le : ∑ j ∈ S, (‖C i j‖ * ‖v j‖) ^ 2 ≤ ∑ j : Fin N, ‖C i j‖ ^ 2 * ‖v j‖ ^ 2 := by
      calc
        ∑ j ∈ S, (‖C i j‖ * ‖v j‖) ^ 2
            = ∑ j ∈ S, ‖C i j‖ ^ 2 * ‖v j‖ ^ 2 := by
              refine Finset.sum_congr rfl fun j _ => mul_pow _ _ 2
        _ ≤ ∑ j : Fin N, ‖C i j‖ ^ 2 * ‖v j‖ ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    calc
      ‖∑ j ∈ S, C i j * v j‖ ^ 2
          ≤ (∑ j ∈ S, 1 * (‖C i j‖ * ‖v j‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ _j ∈ S, (1 : ℝ) ^ 2) * (∑ j ∈ S, (‖C i j‖ * ‖v j‖) ^ 2) := hcs
      _ ≤ 9 * (∑ j : Fin N, ‖C i j‖ ^ 2 * ‖v j‖ ^ 2) :=
          mul_le_mul hcard hsub_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  calc
    ∑ i : Fin N, ‖∑ j : Fin N, C i j * v j‖ ^ 2
        ≤ ∑ i : Fin N, (9 * ∑ j : Fin N, ‖C i j‖ ^ 2 * ‖v j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hrow i
    _ = 9 * ∑ j : Fin N, (∑ i : Fin N, ‖C i j‖ ^ 2) * ‖v j‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ ≤ 9 * ∑ j : Fin N, ε ^ 2 * ‖v j‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
    _ = 9 * ε ^ 2 * ∑ j : Fin N, ‖v j‖ ^ 2 := by
          rw [← Finset.mul_sum]; ring

end BandwidthFourCompactness

#print axioms functional_calculus_vanishes_of_ordered_supports
#print axioms gapped_sylvester_hs_bound
#print axioms column_sylvester_enclosure
#print axioms bandwidth_four_opNorm_sq_le

end PrimeHamiltonian.SiteConfinement
