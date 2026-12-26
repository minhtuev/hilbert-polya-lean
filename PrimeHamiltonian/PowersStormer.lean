import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-!
# Schatten Resolvent Differences & Powers–Størmer Inequality (`PrimeHamiltonian`, Prop. 5.3(1))

This module formalizes the operator-difference estimates of Proposition 5.3(1) in
*A Banded Prime-Form Hilbert–Pólya Operator as a Spectral Corollary of the Riemann Hypothesis*:
1. Two-sided resolvent identity for `k(X) = X (1 - (3/4) X)⁻¹`:
   `k(X) - k(Y) = (1 - (3/4) X)⁻¹ (X - Y) (1 - (3/4) Y)⁻¹`,
   with norm bound `‖(1 - (3/4) X)⁻¹‖ ≤ 4`, giving `‖k(X) - k(Y)‖ ≤ 16 ‖X - Y‖`
   (and `‖2 k(X) - 2 k(Y)‖ ≤ 32 ‖X - Y‖` for the doubled operator `K`).
2. Quadratic difference factorization:
   `(X - X^2) - (Y - Y^2) = ((1/2) I - X)(X - Y) + (X - Y)((1/2) I - Y)`.
3. Powers–Størmer eigenbasis inequality for positive self-adjoint operators `A, B`:
   if `(A - B) e_i = d_i e_i` with `d_i ∈ ℝ`, then
   `∑ i, d_i^2 ≤ ∑ i, |re ⟪e_i, (A^2 - B^2) e_i⟫|`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators InnerProductSpace

namespace PrimeHamiltonian.PowersStormer

section BanachResolvent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Norm bound `‖(3/4 : ℂ) • X‖ < 1` whenever `‖X‖ ≤ 1`. -/
lemma norm_three_fourths_smul_lt_one {X : E →L[ℂ] E} (hX : ‖X‖ ≤ 1) :
    ‖((3 / 4 : ℝ) : ℂ) • X‖ < 1 := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  linarith

/--
**Quadratic Difference Factorization (`PrimeHamiltonian`, Prop. 5.3(1)):**
`(X - X^2) - (Y - Y^2) = ((1/2) I - X)(X - Y) + (X - Y)((1/2) I - Y)`.
-/
theorem quadratic_sub_factorization (X Y : E →L[ℂ] E) :
    (X - X * X) - (Y - Y * Y) =
      (((1 / 2 : ℝ) : ℂ) • (1 : E →L[ℂ] E) - X) * (X - Y) +
        (X - Y) * (((1 / 2 : ℝ) : ℂ) • (1 : E →L[ℂ] E) - Y) := by
  set h : E →L[ℂ] E := ((1 / 2 : ℝ) : ℂ) • (1 : E →L[ℂ] E)
  have h2 : h + h = 1 := by
    simp only [h, ← add_smul]
    norm_num
  have hcomm : ∀ Z : E →L[ℂ] E, Z * h = h * Z := fun Z => by
    simp only [h, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  calc
    (X - X * X) - (Y - Y * Y)
        = (h + h) * (X - Y) - X * X + Y * Y := by rw [h2]; noncomm_ring
    _ = h * (X - Y) + (X - Y) * h - X * (X - Y) - (X - Y) * Y := by
        rw [hcomm (X - Y)]; noncomm_ring
    _ = (h - X) * (X - Y) + (X - Y) * (h - Y) := by noncomm_ring

variable [CompleteSpace E]

/-- The invertible resolvent unit `1 - (3/4) X` for `‖X‖ ≤ 1`. -/
noncomputable def oneSubThreeFourthsUnit {X : E →L[ℂ] E} (hX : ‖X‖ ≤ 1) : (E →L[ℂ] E)ˣ :=
  Units.oneSub (((3 / 4 : ℝ) : ℂ) • X) (norm_three_fourths_smul_lt_one hX)

/-- Resolvent inverse `R(X) := (1 - (3/4) X)⁻¹`. -/
noncomputable def resolventInv {X : E →L[ℂ] E} (hX : ‖X‖ ≤ 1) : E →L[ℂ] E :=
  ↑(oneSubThreeFourthsUnit hX)⁻¹

/-- The compact Cayley-type rational transform `k(X) = X (1 - (3/4) X)⁻¹`. -/
noncomputable def cayleyK {X : E →L[ℂ] E} (hX : ‖X‖ ≤ 1) : E →L[ℂ] E :=
  X * resolventInv hX

/-- Uniform resolvent norm bound `‖(1 - (3/4) X)⁻¹‖ ≤ 4` for `‖X‖ ≤ 1`. -/
theorem norm_resolventInv_le_four {X : E →L[ℂ] E} (hX : ‖X‖ ≤ 1) :
    ‖resolventInv hX‖ ≤ 4 := by
  set R : E →L[ℂ] E := resolventInv hX
  have hmul : (1 - ((3 / 4 : ℝ) : ℂ) • X) * R = 1 :=
    Units.mul_inv (oneSubThreeFourthsUnit hX)
  have hR : R = 1 + (((3 / 4 : ℝ) : ℂ) • X) * R := by
    have hsub : R - (((3 / 4 : ℝ) : ℂ) • X) * R = 1 := by
      simpa [sub_mul, one_mul] using hmul
    calc
      R = (R - (((3 / 4 : ℝ) : ℂ) • X) * R) + (((3 / 4 : ℝ) : ℂ) • X) * R := by abel
      _ = 1 + (((3 / 4 : ℝ) : ℂ) • X) * R := by rw [hsub]
  have h1 : ‖R‖ ≤ ‖(1 : E →L[ℂ] E)‖ + ‖(((3 / 4 : ℝ) : ℂ) • X) * R‖ := by
    calc
      ‖R‖ = ‖(1 : E →L[ℂ] E) + (((3 / 4 : ℝ) : ℂ) • X) * R‖ := congrArg norm hR
      _ ≤ ‖(1 : E →L[ℂ] E)‖ + ‖(((3 / 4 : ℝ) : ℂ) • X) * R‖ := norm_add_le _ _
  have h1norm : ‖(1 : E →L[ℂ] E)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound (1 : E →L[ℂ] E) zero_le_one fun v => by simp
  have hprod : ‖(((3 / 4 : ℝ) : ℂ) • X) * R‖ ≤ (3 / 4 : ℝ) * ‖R‖ := by
    calc
      ‖(((3 / 4 : ℝ) : ℂ) • X) * R‖
          ≤ ‖((3 / 4 : ℝ) : ℂ) • X‖ * ‖R‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = (3 / 4 : ℝ) * ‖X‖ * ‖R‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      _ ≤ (3 / 4 : ℝ) * 1 * ‖R‖ := by
          gcongr
      _ = (3 / 4 : ℝ) * ‖R‖ := by ring
  linarith

/-- `X` commutes with `resolventInv hX`. -/
lemma mul_resolventInv_comm {X : E →L[ℂ] E} (hX : ‖X‖ ≤ 1) :
    X * resolventInv hX = resolventInv hX * X := by
  set u := oneSubThreeFourthsUnit hX
  have hcomm : X * (u : E →L[ℂ] E) = (u : E →L[ℂ] E) * X := by
    change X * (1 - ((3 / 4 : ℝ) : ℂ) • X) = (1 - ((3 / 4 : ℝ) : ℂ) • X) * X
    simp only [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
  calc
    X * (↑u⁻¹ : E →L[ℂ] E)
        = (↑u⁻¹ : E →L[ℂ] E) * (u : E →L[ℂ] E) * X * (↑u⁻¹ : E →L[ℂ] E) := by
          rw [Units.inv_mul, one_mul]
    _ = (↑u⁻¹ : E →L[ℂ] E) * ((u : E →L[ℂ] E) * X) * (↑u⁻¹ : E →L[ℂ] E) := by
          simp only [mul_assoc]
    _ = (↑u⁻¹ : E →L[ℂ] E) * (X * (u : E →L[ℂ] E)) * (↑u⁻¹ : E →L[ℂ] E) := by
          rw [hcomm]
    _ = (↑u⁻¹ : E →L[ℂ] E) * X * ((u : E →L[ℂ] E) * (↑u⁻¹ : E →L[ℂ] E)) := by
          simp only [mul_assoc]
    _ = (↑u⁻¹ : E →L[ℂ] E) * X := by rw [Units.mul_inv, mul_one]

/--
**Two-Sided Resolvent Difference Identity (`PrimeHamiltonian`, Prop. 5.3(1)):**
`k(X) - k(Y) = (1 - (3/4) X)⁻¹ (X - Y) (1 - (3/4) Y)⁻¹`.
-/
theorem cayleyK_sub_eq {X Y : E →L[ℂ] E} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    cayleyK hX - cayleyK hY = resolventInv hX * (X - Y) * resolventInv hY := by
  set uX := oneSubThreeFourthsUnit hX
  set uY := oneSubThreeFourthsUnit hY
  have hmid : X * (uY : E →L[ℂ] E) - (uX : E →L[ℂ] E) * Y = X - Y := by
    change X * (1 - ((3 / 4 : ℝ) : ℂ) • Y) - (1 - ((3 / 4 : ℝ) : ℂ) • X) * Y = X - Y
    simp only [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
    abel
  calc
    cayleyK hX - cayleyK hY
        = resolventInv hX * X - Y * resolventInv hY := by
          unfold cayleyK; rw [mul_resolventInv_comm hX]
    _ = resolventInv hX * X * ((uY : E →L[ℂ] E) * resolventInv hY) -
          (resolventInv hX * (uX : E →L[ℂ] E)) * Y * resolventInv hY := by
          have hRY : (uY : E →L[ℂ] E) * resolventInv hY = 1 := Units.mul_inv uY
          have hRX : resolventInv hX * (uX : E →L[ℂ] E) = 1 := Units.inv_mul uX
          rw [hRY, hRX, mul_one, one_mul]
    _ = resolventInv hX * (X * (uY : E →L[ℂ] E) - (uX : E →L[ℂ] E) * Y) * resolventInv hY := by
          simp only [mul_sub, sub_mul, mul_assoc]
    _ = resolventInv hX * (X - Y) * resolventInv hY := by rw [hmid]

/-- Lipschitz constant `16` for `k(X) = X (1 - (3/4) X)⁻¹` on the unit ball `‖X‖, ‖Y‖ ≤ 1`. -/
theorem norm_cayleyK_sub_le {X Y : E →L[ℂ] E} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    ‖cayleyK hX - cayleyK hY‖ ≤ 16 * ‖X - Y‖ := by
  rw [cayleyK_sub_eq hX hY]
  calc
    ‖resolventInv hX * (X - Y) * resolventInv hY‖
        ≤ ‖resolventInv hX * (X - Y)‖ * ‖resolventInv hY‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖resolventInv hX‖ * ‖X - Y‖) * ‖resolventInv hY‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ (4 * ‖X - Y‖) * 4 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right (norm_resolventInv_le_four hX) (norm_nonneg _))
            (norm_resolventInv_le_four hY) (norm_nonneg _) (by positivity)
    _ = 16 * ‖X - Y‖ := by ring

/-- Doubled constant `32` for `2 • k(X)` (`PrimeHamiltonian`, Prop. 5.3(1)). -/
theorem norm_two_cayleyK_sub_le {X Y : E →L[ℂ] E} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    ‖(2 : ℂ) • cayleyK hX - (2 : ℂ) • cayleyK hY‖ ≤ 32 * ‖X - Y‖ := by
  rw [← smul_sub, norm_smul]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  linarith [norm_cayleyK_sub_le hX hY]

end BanachResolvent

section PowersStormerHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/--
**Powers–Størmer Eigenbasis Inequality (`PrimeHamiltonian`, Prop. 5.3(1)):**
Let `A, B : H →L[ℂ] H` be positive self-adjoint operators (representing `A = √T`, `B = √S`),
and let `e : ι → H` be a finite family of eigenvectors of `A - B` with real eigenvalues `d : ι → ℝ`
(`∀ i, (A - B) (e i) = (d i : ℂ) • e i`) and `‖e i‖ = 1`.
Then
`∑ i, (d i) ^ 2 ≤ ∑ i, |((⟪e i, (A * A - B * B) (e i)⟫_ℂ)).re|`.
-/
theorem powers_stormer_eigenbasis {ι : Type*} [Fintype ι]
    (A B : H →L[ℂ] H)
    (hAsa : A.toLinearMap.IsSymmetric) (hBsa : B.toLinearMap.IsSymmetric)
    (hApos : ∀ x : H, 0 ≤ (⟪x, A x⟫_ℂ).re) (hBpos : ∀ x : H, 0 ≤ (⟪x, B x⟫_ℂ).re)
    (e : ι → H) (d : ι → ℝ)
    (he_unit : ∀ i, ‖e i‖ = 1)
    (heig : ∀ i, (A - B) (e i) = (d i : ℂ) • e i) :
    ∑ i : ι, (d i) ^ 2 ≤ ∑ i : ι, |(⟪e i, (A * A - B * B) (e i)⟫_ℂ).re| := by
  refine Finset.sum_le_sum fun i _ => ?_
  set a : ℝ := (⟪e i, A (e i)⟫_ℂ).re
  set b : ℝ := (⟪e i, B (e i)⟫_ℂ).re
  have ha : 0 ≤ a := hApos (e i)
  have hb : 0 ≤ b := hBpos (e i)
  have hinner_ee : ⟪e i, e i⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he_unit i]; norm_num
  have hdiff_ab : a - b = d i := by
    have h1 : ⟪e i, (A - B) (e i)⟫_ℂ = (d i : ℂ) := by
      rw [heig i, inner_smul_right, hinner_ee, mul_one]
    have h2 : ⟪e i, (A - B) (e i)⟫_ℂ = ⟪e i, A (e i)⟫_ℂ - ⟪e i, B (e i)⟫_ℂ := by
      simp only [sub_apply, inner_sub_right]
    have hre := congrArg Complex.re (h2.symm.trans h1)
    simpa [a, b] using hre
  -- Compute `⟪e_i, (A^2 - B^2) e_i⟫`:
  -- `2 (A^2 - B^2) = (A - B)(A + B) + (A + B)(A - B)`, so by symmetry of `A - B`:
  have hAB_sym : ∀ x y : H, ⟪(A - B) x, y⟫_ℂ = ⟪x, (A - B) y⟫_ℂ := fun x y => by
    simp only [sub_apply, inner_sub_left, inner_sub_right]
    exact congrArg₂ (· - ·) (hAsa x y) (hBsa x y)
  have hterm1 : ⟪e i, ((A - B) * (A + B)) (e i)⟫_ℂ = (d i : ℂ) * ⟪e i, (A + B) (e i)⟫_ℂ := by
    change ⟪e i, (A - B) ((A + B) (e i))⟫_ℂ = _
    rw [← hAB_sym (e i) ((A + B) (e i)), heig i, inner_smul_left, Complex.conj_ofReal]
  have hterm2 : ⟪e i, ((A + B) * (A - B)) (e i)⟫_ℂ = (d i : ℂ) * ⟪e i, (A + B) (e i)⟫_ℂ := by
    change ⟪e i, (A + B) ((A - B) (e i))⟫_ℂ = _
    rw [heig i, map_smul, inner_smul_right]
  have hid : (2 : ℂ) • (A * A - B * B) = (A - B) * (A + B) + (A + B) * (A - B) := by
    rw [two_smul]
    noncomm_ring
  have hsq_inner : ⟪e i, (A * A - B * B) (e i)⟫_ℂ = (d i : ℂ) * ⟪e i, (A + B) (e i)⟫_ℂ := by
    have h2inner : (2 : ℂ) * ⟪e i, (A * A - B * B) (e i)⟫_ℂ =
        (2 : ℂ) * ((d i : ℂ) * ⟪e i, (A + B) (e i)⟫_ℂ) := by
      have hl : ⟪e i, ((2 : ℂ) • (A * A - B * B)) (e i)⟫_ℂ =
          (2 : ℂ) * ⟪e i, (A * A - B * B) (e i)⟫_ℂ := by
        simp [inner_smul_right]
      rw [← hl, hid]
      simp only [add_apply, inner_add_right, hterm1, hterm2]
      ring
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2inner
  have hre_sq : (⟪e i, (A * A - B * B) (e i)⟫_ℂ).re = d i * (a + b) := by
    rw [hsq_inner, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp only [add_apply, inner_add_right, Complex.add_re, a, b]
  rw [hre_sq, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  have hab_ge : |d i| ≤ a + b := by
    rw [← hdiff_ab, abs_le]
    constructor <;> linarith
  calc
    (d i) ^ 2 = |d i| * |d i| := by rw [← sq, sq_abs]
    _ ≤ |d i| * (a + b) := mul_le_mul_of_nonneg_left hab_ge (abs_nonneg _)

end PowersStormerHilbert

#print axioms norm_resolventInv_le_four
#print axioms cayleyK_sub_eq
#print axioms norm_cayleyK_sub_le
#print axioms norm_two_cayleyK_sub_le
#print axioms quadratic_sub_factorization
#print axioms powers_stormer_eigenbasis

end PrimeHamiltonian.PowersStormer
