import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Two-Layer `π/4`-Rotation Orthogonal Stencil (`PrimeHamiltonian`, Section 4.2 & Figure 3)

This module formalizes the finite-block orthogonal mixing stencil `U = U_e U_o` on `ℝ^{2m}`
from *A Banded Prime-Form Hilbert–Pólya Operator as a Spectral Corollary of the Riemann Hypothesis*
(Section 4.2 and Figure 3):
1. `U_o` applies disjoint `π/4` rotations on `{2k, 2k+1}`; `U_e` fixes `0` and `2m - 1` and
   applies disjoint `π/4` rotations on `{2k+1, 2k+2}`.
2. Both `U_o` and `U_e`, and hence `U = U_e * U_o`, are orthogonal (`Uᵀ * U = 1`, `U * Uᵀ = 1`).
3. `U` has support radius `≤ 2` (`U i j ≠ 0 → |i - j| ≤ 2`), so conjugating any diagonal
   matrix `D` gives a matrix `U * D * Uᵀ` of bandwidth `≤ 4` (`|i - j| > 4 → entry = 0`).
4. At EVERY interior cut `1 ≤ j < 2m` (both odd and even), the exact squared Hilbert–Schmidt
   cut leakage satisfies `‖Q_j (U P_j Uᵀ) P_j‖_HS² = 1/4 ≥ 1/8`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace PrimeHamiltonian.RotationStencil

/-- `1 / √2`, the exact `π/4` rotation entry. -/
noncomputable def rotS : ℝ := (Real.sqrt 2)⁻¹

lemma rotS_sq : rotS ^ 2 = (1 / 2 : ℝ) := by
  unfold rotS
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma rotS_mul_rotS : rotS * rotS = (1 / 2 : ℝ) := by
  rw [← sq, rotS_sq]

/-- Odd-layer `π/4` rotation `U_o` pairing `(2k, 2k+1)` on `Fin (2 * m)`. -/
noncomputable def Uo (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  fun i j =>
    if i.val / 2 = j.val / 2 then
      if i.val % 2 = 0 ∧ j.val % 2 = 1 then -rotS else rotS
    else 0

/-- Even-layer `π/4` rotation `U_e` fixing `0` and `2m - 1` and pairing `(2k+1, 2k+2)`. -/
noncomputable def Ue (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  fun i j =>
    if i.val = 0 ∨ i.val = 2 * m - 1 then
      if i = j then 1 else 0
    else if 1 ≤ j.val ∧ j.val ≤ 2 * m - 2 ∧ (i.val - 1) / 2 = (j.val - 1) / 2 then
      if (i.val - 1) % 2 = 0 ∧ (j.val - 1) % 2 = 1 then -rotS else rotS
    else 0

/-- The two-layer orthogonal stencil `U = U_e * U_o` on `Fin (2 * m)`. -/
noncomputable def U (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Ue m * Uo m

/-- Row/column support radius of `U_o` is `≤ 1`. -/
lemma Uo_support {m : ℕ} {i j : Fin (2 * m)} (h : Uo m i j ≠ 0) :
    Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ 1 := by
  by_cases hdiv : i.val / 2 = j.val / 2
  · omega
  · exfalso; apply h; simp [Uo, hdiv]

/-- Row/column support radius of `U_e` is `≤ 1`. -/
lemma Ue_support {m : ℕ} {i j : Fin (2 * m)} (h : Ue m i j ≠ 0) :
    Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ 1 := by
  by_cases hbd : i.val = 0 ∨ i.val = 2 * m - 1
  · by_cases hij : i = j
    · subst hij; simp
    · exfalso; apply h; simp [Ue, hbd, hij]
  · by_cases hmid : 1 ≤ j.val ∧ j.val ≤ 2 * m - 2 ∧ (i.val - 1) / 2 = (j.val - 1) / 2
    · rcases hmid with ⟨hj1, hj2, hdiv⟩
      have hi1 : 1 ≤ i.val := by omega
      have hi2 : i.val ≤ 2 * m - 2 := by omega
      omega
    · exfalso; apply h; simp [Ue, hbd, hmid]

/-- **Support Radius `≤ 2` (`PrimeHamiltonian`, Section 4.2):** `U i j ≠ 0 → |i - j| ≤ 2`. -/
theorem U_support_radius_le_two {m : ℕ} {i j : Fin (2 * m)} (h : U m i j ≠ 0) :
    Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ 2 := by
  unfold U at h
  rw [Matrix.mul_apply] at h
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : Ue m i k ≠ 0 := left_ne_zero_of_mul hk
  have h2 : Uo m k j ≠ 0 := right_ne_zero_of_mul hk
  have ha := Ue_support h1
  have hb := Uo_support h2
  omega

/--
**Bandwidth `≤ 4` (`PrimeHamiltonian`, Section 4.2):**
For any diagonal matrix `Matrix.diagonal d`, the conjugated matrix `U * D * Uᵀ` vanishes
whenever `|i - j| > 4`.
-/
theorem conj_diag_bandwidth_le_four {m : ℕ} (d : Fin (2 * m) → ℝ) {i j : Fin (2 * m)}
    (h : 4 < Int.natAbs ((i.val : ℤ) - (j.val : ℤ))) :
    (U m * Matrix.diagonal d * (U m).transpose) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  by_cases hik : U m i k = 0
  · simp [hik]
  · by_cases hjk : U m j k = 0
    · simp [hjk]
    · have h1 := U_support_radius_le_two hik
      have h2 := U_support_radius_le_two hjk
      omega

/-- Helper: in `Fin (2 * m)`, the pair partner of `i` in `U_o` (toggling parity). -/
def oddPartner {m : ℕ} (i : Fin (2 * m)) : Fin (2 * m) :=
  if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩

lemma oddPartner_val_even {m : ℕ} {i : Fin (2 * m)} (h : i.val % 2 = 0) :
    (oddPartner i).val = i.val + 1 := by
  simp [oddPartner, h]

lemma oddPartner_val_odd {m : ℕ} {i : Fin (2 * m)} (h : i.val % 2 ≠ 0) :
    (oddPartner i).val = i.val - 1 := by
  simp [oddPartner, h]

lemma oddPartner_ne {m : ℕ} (i : Fin (2 * m)) : oddPartner i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  by_cases hp : i.val % 2 = 0
  · rw [oddPartner_val_even hp] at hv; omega
  · rw [oddPartner_val_odd hp] at hv; omega

lemma Uo_eq_zero_of_ne_pair {m : ℕ} {i k : Fin (2 * m)}
    (hk1 : k ≠ i) (hk2 : k ≠ oddPartner i) : Uo m i k = 0 := by
  by_cases hdiv : i.val / 2 = k.val / 2
  · exfalso
    by_cases hp : i.val % 2 = 0
    · apply hk2; ext; rw [oddPartner_val_even hp]; have := Fin.val_ne_of_ne hk1; omega
    · apply hk2; ext; rw [oddPartner_val_odd hp]; have := Fin.val_ne_of_ne hk1; omega
  · simp [Uo, hdiv]

lemma Uo_mul_transpose (m : ℕ) : Uo m * (Uo m).transpose = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsub : ∀ k : Fin (2 * m), k ∉ ({i, oddPartner i} : Finset (Fin (2 * m))) →
      Uo m i k * (Uo m).transpose k j = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [Uo_eq_zero_of_ne_pair hk.1 hk.2, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ ({i, oddPartner i} : Finset (Fin (2 * m))))
    (fun k _ hk => hsub k hk)]
  rw [Finset.sum_pair (oddPartner_ne i).symm]
  simp only [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    by_cases hp : i.val % 2 = 0
    · have hpv := oddPartner_val_even hp
      have h1 : Uo m i i = rotS := by simp [Uo, hp]
      have h2 : Uo m i (oddPartner i) = -rotS := by
        have hdiv : i.val / 2 = (oddPartner i).val / 2 := by omega
        have hmod : (oddPartner i).val % 2 = 1 := by omega
        simp [Uo, hdiv, hp, hmod]
      rw [h1, h2]
      nlinarith [rotS_mul_rotS]
    · have hpv := oddPartner_val_odd hp
      have h1 : Uo m i i = rotS := by simp [Uo, hp]
      have h2 : Uo m i (oddPartner i) = rotS := by
        have hdiv : i.val / 2 = (oddPartner i).val / 2 := by omega
        simp [Uo, hdiv, hp]
      rw [h1, h2]
      nlinarith [rotS_mul_rotS]
  · simp only [hij, ite_false]
    by_cases hdiv : i.val / 2 = j.val / 2
    · have hj_eq : j = oddPartner i := by
        by_cases hp : i.val % 2 = 0
        · ext; rw [oddPartner_val_even hp]; have := Fin.val_ne_of_ne hij; omega
        · ext; rw [oddPartner_val_odd hp]; have := Fin.val_ne_of_ne hij; omega
      subst hj_eq
      by_cases hp : i.val % 2 = 0
      · have hpv := oddPartner_val_even hp
        have hdiv' : (oddPartner i).val / 2 = i.val / 2 := by omega
        have hmod : (oddPartner i).val % 2 = 1 := by omega
        have h1 : Uo m i i = rotS := by simp [Uo, hp]
        have h2 : Uo m (oddPartner i) i = rotS := by simp [Uo, hdiv', hmod]
        have h3 : Uo m i (oddPartner i) = -rotS := by simp [Uo, hdiv'.symm, hp, hmod]
        have h4 : Uo m (oddPartner i) (oddPartner i) = rotS := by simp [Uo, hmod]
        rw [h1, h2, h3, h4]; ring
      · have hpv := oddPartner_val_odd hp
        have hdiv' : (oddPartner i).val / 2 = i.val / 2 := by omega
        have hmod1 : i.val % 2 = 1 := by omega
        have hmod2 : (oddPartner i).val % 2 = 0 := by omega
        have h1 : Uo m i i = rotS := by simp [Uo, hmod1]
        have h2 : Uo m (oddPartner i) i = -rotS := by simp [Uo, hdiv', hmod1, hmod2]
        have h3 : Uo m i (oddPartner i) = rotS := by simp [Uo, hdiv'.symm, hmod1]
        have h4 : Uo m (oddPartner i) (oddPartner i) = rotS := by simp [Uo, hmod2]
        rw [h1, h2, h3, h4]; ring
    · have h1 : Uo m j i = 0 := by simp [Uo, Ne.symm hdiv]
      have h2 : Uo m j (oddPartner i) = 0 := by
        have hdiv2 : j.val / 2 ≠ (oddPartner i).val / 2 := by
          by_cases hp : i.val % 2 = 0
          · have := oddPartner_val_even hp; omega
          · have := oddPartner_val_odd hp; omega
        simp [Uo, hdiv2]
      rw [h1, h2]; ring

/-- Right inverse equals left inverse for finite square real matrices. -/
lemma matrix_mul_eq_one_comm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (h : A * B = 1) :
    B * A = 1 := by
  have hdet : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, h, Matrix.det_one]))
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hB : B = A⁻¹ := by
    calc B = 1 * B := (Matrix.one_mul B).symm
      _ = (A⁻¹ * A) * B := by rw [hinv]
      _ = A⁻¹ * (A * B) := Matrix.mul_assoc _ _ _
      _ = A⁻¹ := by rw [h, Matrix.mul_one]
  rw [hB, hinv]

lemma Uo_transpose_mul (m : ℕ) : (Uo m).transpose * Uo m = 1 :=
  matrix_mul_eq_one_comm (Uo_mul_transpose m)

/-- Helper: the even-layer pair partner of an interior index `1 ≤ i ≤ 2m - 2`. -/
def evenPartner {m : ℕ} (i : Fin (2 * m)) (h1 : 1 ≤ i.val) (h2 : i.val ≤ 2 * m - 2) :
    Fin (2 * m) :=
  if (i.val - 1) % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩

lemma evenPartner_val_even {m : ℕ} {i : Fin (2 * m)} {h1 : 1 ≤ i.val} {h2 : i.val ≤ 2 * m - 2}
    (hp : (i.val - 1) % 2 = 0) : (evenPartner i h1 h2).val = i.val + 1 := by
  simp [evenPartner, hp]

lemma evenPartner_val_odd {m : ℕ} {i : Fin (2 * m)} {h1 : 1 ≤ i.val} {h2 : i.val ≤ 2 * m - 2}
    (hp : (i.val - 1) % 2 ≠ 0) : (evenPartner i h1 h2).val = i.val - 1 := by
  simp [evenPartner, hp]

lemma evenPartner_ne {m : ℕ} (i : Fin (2 * m)) (h1 : 1 ≤ i.val) (h2 : i.val ≤ 2 * m - 2) :
    evenPartner i h1 h2 ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  by_cases hp : (i.val - 1) % 2 = 0
  · rw [evenPartner_val_even hp] at hv; omega
  · rw [evenPartner_val_odd hp] at hv; omega

lemma Ue_mul_transpose (m : ℕ) : Ue m * (Ue m).transpose = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hbd : i.val = 0 ∨ i.val = 2 * m - 1
  · have hsum : ∑ k : Fin (2 * m), Ue m i k * (Ue m).transpose k j = Ue m i i * Ue m j i := by
      rw [Finset.sum_eq_single i]
      · simp [Matrix.transpose_apply]
      · intro k _ hki
        have : Ue m i k = 0 := by simp [Ue, hbd, Ne.symm hki]
        rw [this, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    have hii : Ue m i i = 1 := by simp [Ue, hbd]
    rw [hii, one_mul]
    by_cases hij : i = j
    · subst hij; simp [hii]
    · simp only [hij, ite_false]
      by_cases hjbd : j.val = 0 ∨ j.val = 2 * m - 1
      · simp [Ue, hjbd, Ne.symm hij]
      · have hnot : ¬ (1 ≤ i.val ∧ i.val ≤ 2 * m - 2 ∧ (j.val - 1) / 2 = (i.val - 1) / 2) := by
          omega
        simp [Ue, hjbd, hnot]
  · have hi1 : 1 ≤ i.val := by omega
    have hi2 : i.val ≤ 2 * m - 2 := by omega
    set p := evenPartner i hi1 hi2
    have hp_bounds : 1 ≤ p.val ∧ p.val ≤ 2 * m - 2 := by
      by_cases hp : (i.val - 1) % 2 = 0
      · have := evenPartner_val_even (h1 := hi1) (h2 := hi2) hp; omega
      · have := evenPartner_val_odd (h1 := hi1) (h2 := hi2) hp; omega
    have hp_not_bd : ¬ (p.val = 0 ∨ p.val = 2 * m - 1) := by omega
    have hsub : ∀ k : Fin (2 * m), k ∉ ({i, p} : Finset (Fin (2 * m))) →
        Ue m i k * (Ue m).transpose k j = 0 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hik : Ue m i k = 0 := by
        have hnot : ¬ (1 ≤ k.val ∧ k.val ≤ 2 * m - 2 ∧ (i.val - 1) / 2 = (k.val - 1) / 2) := by
          rintro ⟨hk1, hk2, hdiv⟩
          apply hk.2
          have hki := Fin.val_ne_of_ne hk.1
          by_cases hp : (i.val - 1) % 2 = 0
          · ext; change k.val = (evenPartner i hi1 hi2).val
            rw [evenPartner_val_even hp]; omega
          · ext; change k.val = (evenPartner i hi1 hi2).val
            rw [evenPartner_val_odd hp]; omega
        simp [Ue, hbd, hnot]
      rw [hik, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ ({i, p} : Finset (Fin (2 * m))))
      (fun k _ hk => hsub k hk)]
    rw [Finset.sum_pair (evenPartner_ne i hi1 hi2).symm]
    simp only [Matrix.transpose_apply]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      by_cases hp : (i.val - 1) % 2 = 0
      · have hpv : p.val = i.val + 1 := evenPartner_val_even (h1 := hi1) (h2 := hi2) hp
        have h1 : Ue m i i = rotS := by simp [Ue, hbd, hi1, hi2, hp]
        have h2 : Ue m i p = -rotS := by
          have hdiv : (i.val - 1) / 2 = (p.val - 1) / 2 := by omega
          have hmod : (p.val - 1) % 2 = 1 := by omega
          simp [Ue, hbd, hp_bounds.1, hp_bounds.2, hdiv, hp, hmod]
        rw [h1, h2]; nlinarith [rotS_mul_rotS]
      · have hpv : p.val = i.val - 1 := evenPartner_val_odd (h1 := hi1) (h2 := hi2) hp
        have h1 : Ue m i i = rotS := by simp [Ue, hbd, hi1, hi2, hp]
        have h2 : Ue m i p = rotS := by
          have hdiv : (i.val - 1) / 2 = (p.val - 1) / 2 := by omega
          simp [Ue, hbd, hp_bounds.1, hp_bounds.2, hdiv, hp]
        rw [h1, h2]; nlinarith [rotS_mul_rotS]
    · simp only [hij, ite_false]
      by_cases hjp : j = p
      · subst hjp
        by_cases hp : (i.val - 1) % 2 = 0
        · have hpv : p.val = i.val + 1 := evenPartner_val_even (h1 := hi1) (h2 := hi2) hp
          have hdiv : (p.val - 1) / 2 = (i.val - 1) / 2 := by omega
          have hmod : (p.val - 1) % 2 = 1 := by omega
          have h1 : Ue m i i = rotS := by simp [Ue, hbd, hi1, hi2, hp]
          have h2 : Ue m p i = rotS := by simp [Ue, hp_not_bd, hi1, hi2, hdiv, hmod]
          have h3 : Ue m i p = -rotS := by simp [Ue, hbd, hp_bounds.1, hp_bounds.2, hdiv.symm, hp, hmod]
          have h4 : Ue m p p = rotS := by simp [Ue, hp_not_bd, hp_bounds.1, hp_bounds.2, hmod]
          rw [h1, h2, h3, h4]; ring
        · have hpv : p.val = i.val - 1 := evenPartner_val_odd (h1 := hi1) (h2 := hi2) hp
          have hdiv : (p.val - 1) / 2 = (i.val - 1) / 2 := by omega
          have hmod1 : (i.val - 1) % 2 = 1 := by omega
          have hmod2 : (p.val - 1) % 2 = 0 := by omega
          have h1 : Ue m i i = rotS := by simp [Ue, hbd, hi1, hi2, hmod1]
          have h2 : Ue m p i = -rotS := by simp [Ue, hp_not_bd, hi1, hi2, hdiv, hmod1, hmod2]
          have h3 : Ue m i p = rotS := by simp [Ue, hbd, hp_bounds.1, hp_bounds.2, hdiv.symm, hmod1]
          have h4 : Ue m p p = rotS := by simp [Ue, hp_not_bd, hp_bounds.1, hp_bounds.2, hmod2]
          rw [h1, h2, h3, h4]; ring
      · have hji : Ue m j i = 0 := by
          by_cases hjbd : j.val = 0 ∨ j.val = 2 * m - 1
          · simp [Ue, hjbd, Ne.symm hij]
          · have hnot : ¬ (1 ≤ i.val ∧ i.val ≤ 2 * m - 2 ∧ (j.val - 1) / 2 = (i.val - 1) / 2) := by
              rintro ⟨_, _, hdiv⟩
              apply hjp
              have hji_ne := Fin.val_ne_of_ne hij
              by_cases hp : (i.val - 1) % 2 = 0
              · ext; change j.val = (evenPartner i hi1 hi2).val
                rw [evenPartner_val_even hp]; omega
              · ext; change j.val = (evenPartner i hi1 hi2).val
                rw [evenPartner_val_odd hp]; omega
            simp [Ue, hjbd, hnot]
        have hjp0 : Ue m j p = 0 := by
          by_cases hjbd : j.val = 0 ∨ j.val = 2 * m - 1
          · simp [Ue, hjbd, hjp]
          · have hnot : ¬ (1 ≤ p.val ∧ p.val ≤ 2 * m - 2 ∧ (j.val - 1) / 2 = (p.val - 1) / 2) := by
              rintro ⟨_, _, hdiv⟩
              have hji_ne := Fin.val_ne_of_ne hij
              have hjp_ne := Fin.val_ne_of_ne hjp
              by_cases hp : (i.val - 1) % 2 = 0
              · have hpv : p.val = i.val + 1 := evenPartner_val_even (h1 := hi1) (h2 := hi2) hp
                omega
              · have hpv : p.val = i.val - 1 := evenPartner_val_odd (h1 := hi1) (h2 := hi2) hp
                omega
            simp [Ue, hjbd, hnot]
        rw [hji, hjp0]; ring

lemma Ue_transpose_mul (m : ℕ) : (Ue m).transpose * Ue m = 1 :=
  matrix_mul_eq_one_comm (Ue_mul_transpose m)

/-- **Orthogonality of the two-layer stencil (`PrimeHamiltonian`, Section 4.2):** `Uᵀ U = I`. -/
theorem U_transpose_mul (m : ℕ) : (U m).transpose * U m = 1 := by
  unfold U
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Ue m).transpose,
    Ue_transpose_mul, Matrix.one_mul, Uo_transpose_mul]

/-- **Orthogonality of the two-layer stencil:** `U Uᵀ = I`. -/
theorem U_mul_transpose (m : ℕ) : U m * (U m).transpose = 1 :=
  matrix_mul_eq_one_comm (U_transpose_mul m)

/-- Coordinate cut projection `P_j` onto `{r | r.val < j}`. -/
def cutProj (m j : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.diagonal (fun r => if r.val < j then 1 else 0)

/-- Complementary cut projection `Q_j = I - P_j` onto `{r | j ≤ r.val}`. -/
def cutComp (m j : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.diagonal (fun r => if j ≤ r.val then 1 else 0)

lemma cutProj_transpose (m j : ℕ) : (cutProj m j).transpose = cutProj m j := by
  ext a b
  by_cases hab : a = b
  · subst hab; simp [cutProj]
  · simp [cutProj, Matrix.transpose_apply, Matrix.diagonal, hab, Ne.symm hab]

/-- Squared Hilbert–Schmidt cut leakage `‖Q_j (U P_j Uᵀ) P_j‖_HS²` at cut `j`. -/
noncomputable def cutLeakageSq (m j : ℕ) : ℝ :=
  ∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
    ((cutComp m j * (U m * cutProj m j * (U m).transpose) * cutProj m j) a b) ^ 2

/-- For any orthogonal `V`, `‖V A Vᵀ‖_HS² = ‖A‖_HS²`. -/
lemma hsNormSq_conj_orth {n : ℕ} (V A : Matrix (Fin n) (Fin n) ℝ)
    (hV1 : V.transpose * V = 1) :
    (∑ a : Fin n, ∑ b : Fin n, ((V * A * V.transpose) a b) ^ 2) =
      ∑ a : Fin n, ∑ b : Fin n, (A a b) ^ 2 := by
  have htr : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      (∑ a : Fin n, ∑ b : Fin n, (M a b) ^ 2) = Matrix.trace (M.transpose * M) := by
    intro M
    simp only [Matrix.trace, Matrix.diag]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Matrix.transpose_apply, sq]
  rw [htr, htr]
  have hsimp : (V * A * V.transpose).transpose * (V * A * V.transpose) =
      V * (A.transpose * A) * V.transpose := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.transpose V, hV1, Matrix.one_mul]
  rw [hsimp, Matrix.trace_mul_cycle, hV1, Matrix.one_mul]

/-- At an even cut `j = 2k`, `U_o` commutes with `cutProj m j`. -/
lemma Uo_comm_cutProj_even {m j : ℕ} (heven : j % 2 = 0) :
    Uo m * cutProj m j = cutProj m j * Uo m := by
  ext a b
  simp only [cutProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : Uo m a b = 0
  · simp [h]
  · have hdiv : a.val / 2 = b.val / 2 := by
      by_contra hne; exact h (by simp [Uo, hne])
    have hlt : a.val < j ↔ b.val < j := by omega
    simp [hlt]

/-- At an odd cut `j = 2k + 1`, `U_e` commutes with `cutProj m j` and `cutComp m j`. -/
lemma Ue_comm_cutProj_odd {m j : ℕ} (hodd : j % 2 = 1) :
    Ue m * cutProj m j = cutProj m j * Ue m := by
  ext a b
  simp only [cutProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : Ue m a b = 0
  · simp [h]
  · by_cases hbd : a.val = 0 ∨ a.val = 2 * m - 1
    · have hab : a = b := by
        by_contra hne; exact h (by simp [Ue, hbd, hne])
      subst hab; exact mul_comm _ _
    · have hmid : 1 ≤ b.val ∧ b.val ≤ 2 * m - 2 ∧ (a.val - 1) / 2 = (b.val - 1) / 2 := by
        by_contra hne; exact h (by simp [Ue, hbd, hne])
      have ha1 : 1 ≤ a.val := by omega
      have ha2 : a.val ≤ 2 * m - 2 := by omega
      have hlt : a.val < j ↔ b.val < j := by omega
      simp [hlt]

lemma Ue_comm_cutComp_odd {m j : ℕ} (hodd : j % 2 = 1) :
    Ue m * cutComp m j = cutComp m j * Ue m := by
  ext a b
  simp only [cutComp, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : Ue m a b = 0
  · simp [h]
  · by_cases hbd : a.val = 0 ∨ a.val = 2 * m - 1
    · have hab : a = b := by
        by_contra hne; exact h (by simp [Ue, hbd, hne])
      subst hab; exact mul_comm _ _
    · have hmid : 1 ≤ b.val ∧ b.val ≤ 2 * m - 2 ∧ (a.val - 1) / 2 = (b.val - 1) / 2 := by
        by_contra hne; exact h (by simp [Ue, hbd, hne])
      have ha1 : 1 ≤ a.val := by omega
      have ha2 : a.val ≤ 2 * m - 2 := by omega
      have hle : j ≤ a.val ↔ j ≤ b.val := by omega
      simp [hle]

/--
**Exact Cut Leakage Identity (`PrimeHamiltonian`, Section 4.2 & Figure 3):**
At EVERY interior cut `1 ≤ j < 2m` (both odd and even), the two-layer stencil achieves exact
squared Hilbert–Schmidt leakage `‖Q_j (U P_j Uᵀ) P_j‖_HS² = 1/4`.
-/
theorem cutLeakageSq_eq_quarter {m j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < 2 * m) :
    cutLeakageSq m j = (1 / 4 : ℝ) := by
  let a₀ : Fin (2 * m) := ⟨j, hj2⟩
  let b₀ : Fin (2 * m) := ⟨j - 1, by omega⟩
  by_cases heven : j % 2 = 0
  · -- Even cut: U_o commutes with P_j, so U P_j Uᵀ = U_e P_j U_eᵀ.
    have hUPU : U m * cutProj m j * (U m).transpose = Ue m * cutProj m j * (Ue m).transpose := by
      unfold U
      calc
        Ue m * Uo m * cutProj m j * (Ue m * Uo m).transpose
            = Ue m * (Uo m * cutProj m j) * ((Uo m).transpose * (Ue m).transpose) := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Ue m * (cutProj m j * Uo m) * ((Uo m).transpose * (Ue m).transpose) := by
              rw [Uo_comm_cutProj_even heven]
        _ = Ue m * cutProj m j * (Uo m * (Uo m).transpose) * (Ue m).transpose := by
              simp only [Matrix.mul_assoc]
        _ = Ue m * cutProj m j * (Ue m).transpose := by
              rw [Uo_mul_transpose, Matrix.mul_one]
    unfold cutLeakageSq
    rw [hUPU]
    have ha₀_not_bd : ¬ (a₀.val = 0 ∨ a₀.val = 2 * m - 1) := by dsimp [a₀]; omega
    have hb₀_not_bd : ¬ (b₀.val = 0 ∨ b₀.val = 2 * m - 1) := by dsimp [b₀]; omega
    have hb₀_bounds : 1 ≤ b₀.val ∧ b₀.val ≤ 2 * m - 2 := by dsimp [b₀]; omega
    have hentry : ∀ a b : Fin (2 * m),
        (cutComp m j * (Ue m * cutProj m j * (Ue m).transpose) * cutProj m j) a b =
          if a = a₀ ∧ b = b₀ then (1 / 2 : ℝ) else 0 := by
      intro a b
      simp only [cutComp, cutProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hab : a = a₀ ∧ b = b₀
      · rcases hab with ⟨rfl, rfl⟩
        have hja : j ≤ a₀.val := le_rfl
        have hbj : b₀.val < j := by dsimp [b₀]; omega
        simp only [hja, hbj, ite_true, one_mul, mul_one, and_self]
        rw [Matrix.mul_apply, Finset.sum_eq_single b₀]
        · simp only [Matrix.mul_diagonal, Matrix.transpose_apply, hbj, ite_true, mul_one]
          have hdiv : (a₀.val - 1) / 2 = (b₀.val - 1) / 2 := by dsimp [a₀, b₀]; omega
          have ha_mod : (a₀.val - 1) % 2 = 1 := by dsimp [a₀]; omega
          have hb_mod : (b₀.val - 1) % 2 = 0 := by dsimp [b₀]; omega
          have h1 : Ue m a₀ b₀ = rotS := by
            simp [Ue, ha₀_not_bd, hb₀_bounds.1, hb₀_bounds.2, hdiv, ha_mod]
          have h2 : Ue m b₀ b₀ = rotS := by
            simp [Ue, hb₀_not_bd, hb₀_bounds.1, hb₀_bounds.2, hb_mod]
          rw [h1, h2, rotS_mul_rotS]
        · intro k _ hkb
          simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
          by_cases hkj : k.val < j
          · simp only [hkj, ite_true, mul_one]
            have hnot : ¬ (1 ≤ k.val ∧ k.val ≤ 2 * m - 2 ∧ (a₀.val - 1) / 2 = (k.val - 1) / 2) := by
              rintro ⟨hk1, hk2, hdiv⟩
              apply hkb; ext; dsimp [a₀, b₀] at hdiv ⊢; omega
            have h0 : Ue m a₀ k = 0 := by simp [Ue, ha₀_not_bd, hnot]
            rw [h0, zero_mul]
          · simp [hkj]
        · intro h; exact absurd (Finset.mem_univ b₀) h
      · simp only [hab, ite_false]
        by_cases hja : j ≤ a.val
        · by_cases hbj : b.val < j
          · simp only [hja, hbj, ite_true, one_mul, mul_one]
            rw [Matrix.mul_apply]
            apply Finset.sum_eq_zero
            intro k _
            simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
            by_cases hkj : k.val < j
            · simp only [hkj, ite_true, mul_one]
              by_cases hak : Ue m a k = 0
              · rw [hak, zero_mul]
              · have ha_not_bd : ¬ (a.val = 0 ∨ a.val = 2 * m - 1) := by
                  intro hbd
                  have : a = k := by
                    by_contra hne; exact hak (by simp [Ue, hbd, hne])
                  subst this; omega
                have hmid : 1 ≤ k.val ∧ k.val ≤ 2 * m - 2 ∧ (a.val - 1) / 2 = (k.val - 1) / 2 := by
                  by_contra hne; exact hak (by simp [Ue, ha_not_bd, hne])
                have ha_eq : a = a₀ := by ext; dsimp [a₀]; omega
                have hk_eq : k = b₀ := by ext; dsimp [b₀]; omega
                have hb_ne : b ≠ b₀ := fun hb => hab ⟨ha_eq, hb⟩
                have hbk : Ue m b k = 0 := by
                  by_cases hbbd : b.val = 0 ∨ b.val = 2 * m - 1
                  · have hne : b ≠ k := by rw [hk_eq]; exact hb_ne
                    simp [Ue, hbbd, hne]
                  · have hnot : ¬ (1 ≤ k.val ∧ k.val ≤ 2 * m - 2 ∧ (b.val - 1) / 2 = (k.val - 1) / 2) := by
                      rintro ⟨_, _, hdiv2⟩
                      apply hb_ne; ext
                      have hkv : k.val = j - 1 := congrArg Fin.val hk_eq
                      dsimp [b₀]; omega
                    simp [Ue, hbbd, hnot]
                rw [hbk, mul_zero]
            · simp [hkj]
          · simp [hbj]
        · simp [hja]
    simp_rw [hentry]
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single b₀]
      · simp; norm_num
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ b₀) h
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro b _
      simp [ha]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  · -- Odd cut: U_e commutes with P_j and Q_j, so conjugation by U_e preserves HS norm squared.
    have hodd : j % 2 = 1 := by omega
    have hconj :
        cutComp m j * (U m * cutProj m j * (U m).transpose) * cutProj m j =
          Ue m * (cutComp m j * (Uo m * cutProj m j * (Uo m).transpose) * cutProj m j) *
            (Ue m).transpose := by
      unfold U
      rw [Matrix.transpose_mul]
      calc
        cutComp m j * (Ue m * Uo m * cutProj m j * ((Uo m).transpose * (Ue m).transpose)) *
            cutProj m j
            = (cutComp m j * Ue m) * Uo m * cutProj m j * (Uo m).transpose *
                ((Ue m).transpose * cutProj m j) := by simp only [Matrix.mul_assoc]
        _ = (Ue m * cutComp m j) * Uo m * cutProj m j * (Uo m).transpose *
                ((Ue m).transpose * cutProj m j) := by rw [← Ue_comm_cutComp_odd hodd]
        _ = Ue m * (cutComp m j * (Uo m * cutProj m j * (Uo m).transpose) * cutProj m j) *
                (Ue m).transpose := by
              have hcommT : (Ue m).transpose * cutProj m j = cutProj m j * (Ue m).transpose := by
                have h1 := congrArg Matrix.transpose (Ue_comm_cutProj_odd (m := m) hodd)
                rw [Matrix.transpose_mul, Matrix.transpose_mul, cutProj_transpose] at h1
                exact h1.symm
              rw [hcommT]
              simp only [Matrix.mul_assoc]
    unfold cutLeakageSq
    rw [hconj, hsNormSq_conj_orth (Ue m) _ (Ue_transpose_mul m)]
    have hentry : ∀ a b : Fin (2 * m),
        (cutComp m j * (Uo m * cutProj m j * (Uo m).transpose) * cutProj m j) a b =
          if a = a₀ ∧ b = b₀ then (1 / 2 : ℝ) else 0 := by
      intro a b
      simp only [cutComp, cutProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hab : a = a₀ ∧ b = b₀
      · rcases hab with ⟨rfl, rfl⟩
        have hja : j ≤ a₀.val := le_rfl
        have hbj : b₀.val < j := by dsimp [b₀]; omega
        simp only [hja, hbj, ite_true, one_mul, mul_one, and_self]
        rw [Matrix.mul_apply, Finset.sum_eq_single b₀]
        · simp only [Matrix.mul_diagonal, Matrix.transpose_apply, hbj, ite_true, mul_one]
          have hdiv : a₀.val / 2 = b₀.val / 2 := by dsimp [a₀, b₀]; omega
          have ha_mod : a₀.val % 2 = 1 := by dsimp [a₀]; omega
          have hb_mod : b₀.val % 2 = 0 := by dsimp [b₀]; omega
          have h1 : Uo m a₀ b₀ = rotS := by simp [Uo, hdiv, ha_mod]
          have h2 : Uo m b₀ b₀ = rotS := by simp [Uo, hb_mod]
          rw [h1, h2, rotS_mul_rotS]
        · intro k _ hkb
          simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
          by_cases hkj : k.val < j
          · simp only [hkj, ite_true, mul_one]
            have hnot : a₀.val / 2 ≠ k.val / 2 := by
              intro hdiv; apply hkb; ext; dsimp [a₀, b₀] at hdiv ⊢; omega
            have h0 : Uo m a₀ k = 0 := by simp [Uo, hnot]
            rw [h0, zero_mul]
          · simp [hkj]
        · intro h; exact absurd (Finset.mem_univ b₀) h
      · simp only [hab, ite_false]
        by_cases hja : j ≤ a.val
        · by_cases hbj : b.val < j
          · simp only [hja, hbj, ite_true, one_mul, mul_one]
            rw [Matrix.mul_apply]
            apply Finset.sum_eq_zero
            intro k _
            simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
            by_cases hkj : k.val < j
            · simp only [hkj, ite_true, mul_one]
              by_cases hak : Uo m a k = 0
              · rw [hak, zero_mul]
              · have hdiv1 : a.val / 2 = k.val / 2 := by
                  by_contra hne; exact hak (by simp [Uo, hne])
                have ha_eq : a = a₀ := by ext; dsimp [a₀]; omega
                have hk_eq : k = b₀ := by ext; dsimp [b₀]; omega
                have hb_ne : b ≠ b₀ := fun hb => hab ⟨ha_eq, hb⟩
                have hdiv2 : b.val / 2 ≠ k.val / 2 := by
                  intro hdiv
                  apply hb_ne; ext
                  have hkv : k.val = j - 1 := congrArg Fin.val hk_eq
                  dsimp [b₀]; omega
                have hbk : Uo m b k = 0 := by simp [Uo, hdiv2]
                rw [hbk, mul_zero]
            · simp [hkj]
          · simp [hbj]
        · simp [hja]
    simp_rw [hentry]
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single b₀]
      · simp; norm_num
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ b₀) h
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro b _
      simp [ha]
    · intro h; exact absurd (Finset.mem_univ a₀) h

/-- Corollary (`PrimeHamiltonian`, Section 4.2): cut leakage is at least `1/8` at every cut. -/
theorem cutLeakageSq_ge_one_eighth {m j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < 2 * m) :
    (1 / 8 : ℝ) ≤ cutLeakageSq m j := by
  rw [cutLeakageSq_eq_quarter hj1 hj2]
  norm_num

#print axioms U_transpose_mul
#print axioms U_support_radius_le_two
#print axioms conj_diag_bandwidth_le_four
#print axioms cutLeakageSq_eq_quarter
#print axioms cutLeakageSq_ge_one_eighth

end PrimeHamiltonian.RotationStencil
