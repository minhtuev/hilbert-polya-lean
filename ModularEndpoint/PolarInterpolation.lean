import ModularEndpoint.Sylvester
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Polar Semigroup Interpolation: HS Log-Convexity & Jordan Squeezing (`ModularEndpoint`, Lemma 6.1)

This module formalizes Steps 2 and 3 of Lemma 6.1 in
*An Intrinsic Modular Hilbert–Pólya Operator as a Spectral Corollary of the Riemann Hypothesis*
(Hexagon `2612.07064v1`, Lemma 6.1):

1. **Hilbert–Schmidt Log-Convexity (Lemma 6.1(2), eq. (6.2)):**
   In spectral coordinates for a positive injective intertwiner `P` (`v i > 0, w j > 0`) with
   `v i * R₀ i j = w j * R₁ i j`, the interpolated operator
   `R_s i j := ((v i / w j) ^ s : ℝ) * R₀ i j` (`s ∈ [0, 1]`) satisfies:
   - Endpoint identities `R_0 = R₀` and `R_1 = R₁`,
   - Both intertwining identities `(v i)^s * R₀ i j = R_s i j * (w j)^s` and
     `(v i)^(1-s) * R_s i j = (w j)^(1-s) * R₁ i j`,
   - Entrywise geometric interpolation `‖R_s i j‖ = ‖R₀ i j‖ ^ (1 - s) * ‖R₁ i j‖ ^ s`,
   - **Exact Hilbert–Schmidt log-convexity** `hsNorm R_s ≤ hsNorm R₀ ^ (1 - s) * hsNorm R₁ ^ s`.
2. **Jordan-Block Dimension Squeezing (Lemma 6.1(3), Step 3):**
   Whenever injective linear maps `A, B : V →ₗ[ℂ] V` intertwine `A ∘ R₀ = R_s ∘ A` and
   `B ∘ R_s = R₁ ∘ B`, every generalized eigenspace satisfies
   `finrank (ker (R₀ - μ I)^k) ≤ finrank (ker (R_s - μ I)^k) ≤ finrank (ker (R₁ - μ I)^k)`,
   forcing equality of all Jordan block dimensions whenever the endpoints agree.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators
open ModularEndpoint.Sylvester

namespace ModularEndpoint.PolarInterpolation

section SpectralLogConvexity

/-- Spectral-coordinate polar interpolation `R_s i j = (v i / w j)^s * R₀ i j`. -/
noncomputable def interpOp {ι κ : Type*} (v : ι → ℝ) (w : κ → ℝ)
    (R₀ : ι → κ → ℂ) (s : ℝ) (i : ι) (j : κ) : ℂ :=
  (((v i / w j) ^ s : ℝ) : ℂ) * R₀ i j

lemma interpOp_zero {ι κ : Type*} (v : ι → ℝ) (w : κ → ℝ) (R₀ : ι → κ → ℂ) :
    interpOp v w R₀ 0 = R₀ := by
  funext i j
  simp [interpOp]

lemma interpOp_one {ι κ : Type*} (v : ι → ℝ) (w : κ → ℝ)
    (hw : ∀ j, 0 < w j) (R₀ R₁ : ι → κ → ℂ)
    (hint : ∀ i j, (v i : ℂ) * R₀ i j = (w j : ℂ) * R₁ i j) :
    interpOp v w R₀ 1 = R₁ := by
  funext i j
  have hw_ne : (w j : ℂ) ≠ 0 := by exact_mod_cast (hw j).ne'
  apply mul_left_cancel₀ hw_ne
  simp only [interpOp, Real.rpow_one]
  have hmul : (w j : ℂ) * ((v i / w j : ℝ) : ℂ) = (v i : ℂ) := by
    exact_mod_cast mul_div_cancel₀ (v i) (hw j).ne'
  rw [← mul_assoc, hmul, hint i j]

/-- Exact intertwining identities `w_j^s R_s = v_i^s R_0` and `v_i^{1-s} R_s = w_j^{1-s} R_1`. -/
theorem interpOp_intertwine {ι κ : Type*} (v : ι → ℝ) (w : κ → ℝ)
    (hv : ∀ i, 0 < v i) (hw : ∀ j, 0 < w j) (R₀ R₁ : ι → κ → ℂ)
    (hint : ∀ i j, (v i : ℂ) * R₀ i j = (w j : ℂ) * R₁ i j) (s : ℝ) (i : ι) (j : κ) :
    ((w j ^ s : ℝ) : ℂ) * interpOp v w R₀ s i j = ((v i ^ s : ℝ) : ℂ) * R₀ i j ∧
      ((v i ^ (1 - s) : ℝ) : ℂ) * interpOp v w R₀ s i j = ((w j ^ (1 - s) : ℝ) : ℂ) * R₁ i j := by
  have hvi := hv i
  have hwj := hw j
  have hdiv : (v i / w j) ^ s = v i ^ s / w j ^ s := Real.div_rpow hvi.le hwj.le s
  constructor
  · unfold interpOp
    rw [← mul_assoc]
    congr 1
    exact_mod_cast (by
      rw [hdiv]
      exact mul_div_cancel₀ (v i ^ s) (Real.rpow_pos_of_pos hwj s).ne' :
        w j ^ s * (v i / w j) ^ s = v i ^ s)
  · unfold interpOp
    have hcoeff : v i ^ (1 - s) * (v i / w j) ^ s = v i / w j ^ s := by
      rw [hdiv, mul_div_assoc', ← Real.rpow_add hvi]
      simp
    have h1 : ((v i ^ (1 - s) : ℝ) : ℂ) * (((v i / w j) ^ s : ℝ) : ℂ) =
        (((v i / w j ^ s : ℝ) : ℂ)) := by
      exact_mod_cast hcoeff
    rw [← mul_assoc, h1]
    have hws_ne : ((w j ^ s : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos hwj s).ne'
    apply mul_left_cancel₀ hws_ne
    have hl : ((w j ^ s : ℝ) : ℂ) * (((v i / w j ^ s : ℝ) : ℂ)) = (v i : ℂ) := by
      exact_mod_cast mul_div_cancel₀ (v i) (Real.rpow_pos_of_pos hwj s).ne'
    have hr : ((w j ^ s : ℝ) : ℂ) * ((w j ^ (1 - s) : ℝ) : ℂ) = (w j : ℂ) := by
      exact_mod_cast (by
        rw [← Real.rpow_add hwj]; simp : w j ^ s * w j ^ (1 - s) = w j)
    rw [← mul_assoc, hl, ← mul_assoc, hr, hint i j]

/-- Entrywise geometric interpolation `‖R_s i j‖ = ‖R₀ i j‖^(1-s) * ‖R₁ i j‖^s`. -/
lemma interpOp_norm_eq {ι κ : Type*} (v : ι → ℝ) (w : κ → ℝ)
    (hv : ∀ i, 0 < v i) (hw : ∀ j, 0 < w j) (R₀ R₁ : ι → κ → ℂ)
    (hint : ∀ i j, (v i : ℂ) * R₀ i j = (w j : ℂ) * R₁ i j)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (i : ι) (j : κ) :
    ‖interpOp v w R₀ s i j‖ = ‖R₀ i j‖ ^ (1 - s) * ‖R₁ i j‖ ^ s := by
  have hvi := hv i
  have hwj := hw j
  have hnorm_rel : v i * ‖R₀ i j‖ = w j * ‖R₁ i j‖ := by
    have h := congrArg norm (hint i j)
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hvi, abs_of_pos hwj] using h
  have hR₁_eq : ‖R₁ i j‖ = (v i / w j) * ‖R₀ i j‖ := by
    field_simp [hwj.ne']
    linarith
  have hr_nonneg : 0 ≤ (v i / w j) ^ s := Real.rpow_nonneg (div_nonneg hvi.le hwj.le) s
  unfold interpOp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr_nonneg, hR₁_eq,
    Real.mul_rpow (div_nonneg hvi.le hwj.le) (norm_nonneg _)]
  by_cases h0 : ‖R₀ i j‖ = 0
  · rw [h0, mul_zero]
    by_cases hs : s = 0
    · subst hs; simp
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      rw [Real.zero_rpow hs_pos.ne', mul_zero, mul_zero]
  · have hpos : 0 < ‖R₀ i j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    calc
      (v i / w j) ^ s * ‖R₀ i j‖
          = (v i / w j) ^ s * (‖R₀ i j‖ ^ (1 - s) * ‖R₀ i j‖ ^ s) := by
            rw [← Real.rpow_add hpos]; simp
      _ = ‖R₀ i j‖ ^ (1 - s) * ((v i / w j) ^ s * ‖R₀ i j‖ ^ s) := by ring

/-- Weighted AM–GM inequality: for `a, b ≥ 0` and `s ∈ [0, 1]`,
`a^(1-s) * b^s ≤ (1-s) * a + s * b`. -/
lemma weighted_am_gm {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    a ^ (1 - s) * b ^ s ≤ (1 - s) * a + s * b := by
  by_cases hs_zero : s = 0
  · subst hs_zero; simp
  · by_cases hs_one : s = 1
    · subst hs_one; simp
    · have hp_pos : 0 < 1 - s := by linarith [lt_of_le_of_ne hs1 hs_one]
      have hq_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
      have hpq : (1 - s) + s = 1 := by ring
      exact Real.geom_mean_le_arith_mean2_weighted hp_pos.le hq_pos.le ha hb hpq

/--
**Hilbert–Schmidt Log-Convexity (`ModularEndpoint`, Lemma 6.1(2), eq. (6.2)):**
For any positive spectral weights `v i > 0, w j > 0`, intertwined operators
`v i * R₀ i j = w j * R₁ i j`, and `s ∈ [0, 1]`,
`hsNorm (interpOp v w R₀ s) ≤ hsNorm R₀ ^ (1 - s) * hsNorm R₁ ^ s`.
-/
theorem polar_interp_hs_log_convex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → ℝ) (w : κ → ℝ) (hv : ∀ i, 0 < v i) (hw : ∀ j, 0 < w j)
    (R₀ R₁ : ι → κ → ℂ) (hint : ∀ i j, (v i : ℂ) * R₀ i j = (w j : ℂ) * R₁ i j)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    hsNorm (interpOp v w R₀ s) ≤ hsNorm R₀ ^ (1 - s) * hsNorm R₁ ^ s := by
  by_cases hA0 : hsNormSq R₀ = 0
  · have hzero : ∀ i j, ‖R₀ i j‖ = 0 := by
      have h1 : ∀ i ∈ (Finset.univ : Finset ι), (∑ j : κ, ‖R₀ i j‖ ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
          Finset.sum_nonneg fun j _ => sq_nonneg _)).mp hA0
      intro i j
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp (h1 i (Finset.mem_univ i))
      exact sq_eq_zero_iff.mp (h2 j (Finset.mem_univ j))
    have hRs0 : hsNormSq (interpOp v w R₀ s) = 0 := by
      unfold hsNormSq
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [interpOp_norm_eq v w hv hw R₀ R₁ hint hs0 hs1 i j, hzero i j]
      by_cases hs : s = 1
      · subst hs
        have hR1 : ‖R₁ i j‖ = 0 := by
          have := congrArg norm (hint i j)
          simp only [norm_mul, hzero i j, mul_zero, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (hw j)] at this
          exact (mul_eq_zero.mp this.symm).resolve_left (hw j).ne'
        simp [hR1]
      · have h1s : 0 < 1 - s := by linarith [lt_of_le_of_ne hs1 hs]
        rw [Real.zero_rpow h1s.ne', zero_mul, zero_pow (by norm_num)]
    unfold hsNorm
    rw [hRs0, Real.sqrt_zero]
    positivity
  · by_cases hB0 : hsNormSq R₁ = 0
    · have hzero : ∀ i j, ‖R₁ i j‖ = 0 := by
        have h1 : ∀ i ∈ (Finset.univ : Finset ι), (∑ j : κ, ‖R₁ i j‖ ^ 2) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
            Finset.sum_nonneg fun j _ => sq_nonneg _)).mp hB0
        intro i j
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp (h1 i (Finset.mem_univ i))
        exact sq_eq_zero_iff.mp (h2 j (Finset.mem_univ j))
      have hRs0 : hsNormSq (interpOp v w R₀ s) = 0 := by
        unfold hsNormSq
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        rw [interpOp_norm_eq v w hv hw R₀ R₁ hint hs0 hs1 i j, hzero i j]
        by_cases hs : s = 0
        · subst hs
          have hR0 : ‖R₀ i j‖ = 0 := by
            have := congrArg norm (hint i j)
            simp only [norm_mul, hzero i j, mul_zero, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (hv i)] at this
            exact (mul_eq_zero.mp this).resolve_left (hv i).ne'
          simp [hR0]
        · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
          rw [Real.zero_rpow hs_pos.ne', mul_zero, zero_pow (by norm_num)]
      unfold hsNorm
      rw [hRs0, Real.sqrt_zero]
      positivity
    · -- Both `A = hsNormSq R₀ > 0` and `B = hsNormSq R₁ > 0`: normalize and apply weighted AM–GM.
      set A : ℝ := hsNormSq R₀
      set B : ℝ := hsNormSq R₁
      have hA_pos : 0 < A := lt_of_le_of_ne (hsNormSq_nonneg R₀) (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne (hsNormSq_nonneg R₁) (Ne.symm hB0)
      have hsum_le :
          hsNormSq (interpOp v w R₀ s) / (A ^ (1 - s) * B ^ s) ≤ 1 := by
        have hden_pos : 0 < A ^ (1 - s) * B ^ s :=
          mul_pos (Real.rpow_pos_of_pos hA_pos _) (Real.rpow_pos_of_pos hB_pos _)
        rw [div_le_one hden_pos]
        -- Show `∑ (‖R₀‖²/A)^(1-s) * (‖R₁‖²/B)^s ≤ (1-s) * 1 + s * 1 = 1`
        have hnormed :
            ∑ i : ι, ∑ j : κ,
              (‖R₀ i j‖ ^ 2 / A) ^ (1 - s) * (‖R₁ i j‖ ^ 2 / B) ^ s ≤ 1 := by
          calc
            ∑ i : ι, ∑ j : κ, (‖R₀ i j‖ ^ 2 / A) ^ (1 - s) * (‖R₁ i j‖ ^ 2 / B) ^ s
                ≤ ∑ i : ι, ∑ j : κ, ((1 - s) * (‖R₀ i j‖ ^ 2 / A) + s * (‖R₁ i j‖ ^ 2 / B)) := by
                  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                  exact weighted_am_gm (div_nonneg (sq_nonneg _) hA_pos.le)
                    (div_nonneg (sq_nonneg _) hB_pos.le) hs0 hs1
            _ = (1 - s) * ((∑ i : ι, ∑ j : κ, ‖R₀ i j‖ ^ 2) / A) +
                  s * ((∑ i : ι, ∑ j : κ, ‖R₁ i j‖ ^ 2) / B) := by
                  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
            _ = (1 - s) * 1 + s * 1 := by
                  have hAA : (∑ i : ι, ∑ j : κ, ‖R₀ i j‖ ^ 2) / A = 1 := div_self hA_pos.ne'
                  have hBB : (∑ i : ι, ∑ j : κ, ‖R₁ i j‖ ^ 2) / B = 1 := div_self hB_pos.ne'
                  rw [hAA, hBB]
            _ = 1 := by ring
        have hident :
            hsNormSq (interpOp v w R₀ s) =
              (A ^ (1 - s) * B ^ s) *
                ∑ i : ι, ∑ j : κ, (‖R₀ i j‖ ^ 2 / A) ^ (1 - s) * (‖R₁ i j‖ ^ 2 / B) ^ s := by
          unfold hsNormSq
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [interpOp_norm_eq v w hv hw R₀ R₁ hint hs0 hs1 i j, mul_pow]
          rw [Real.div_rpow (sq_nonneg _) hA_pos.le, Real.div_rpow (sq_nonneg _) hB_pos.le]
          have hp0 : (‖R₀ i j‖ ^ (1 - s)) ^ 2 = (‖R₀ i j‖ ^ 2) ^ (1 - s) := by
            rw [← Real.rpow_natCast ‖R₀ i j‖ 2, ← Real.rpow_natCast _ 2,
              ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
            ring_nf
          have hp1 : (‖R₁ i j‖ ^ s) ^ 2 = (‖R₁ i j‖ ^ 2) ^ s := by
            rw [← Real.rpow_natCast ‖R₁ i j‖ 2, ← Real.rpow_natCast _ 2,
              ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
            ring_nf
          rw [hp0, hp1]
          field_simp [(Real.rpow_pos_of_pos hA_pos _).ne', (Real.rpow_pos_of_pos hB_pos _).ne']
        rw [hident]
        nlinarith
      have hden_pos : 0 < A ^ (1 - s) * B ^ s :=
        mul_pos (Real.rpow_pos_of_pos hA_pos _) (Real.rpow_pos_of_pos hB_pos _)
      have hsq_bound : hsNormSq (interpOp v w R₀ s) ≤ A ^ (1 - s) * B ^ s := by
        exact (div_le_one hden_pos).mp hsum_le
      calc
        hsNorm (interpOp v w R₀ s)
            = Real.sqrt (hsNormSq (interpOp v w R₀ s)) := rfl
        _ ≤ Real.sqrt (A ^ (1 - s) * B ^ s) := Real.sqrt_le_sqrt hsq_bound
        _ = Real.sqrt (A ^ (1 - s)) * Real.sqrt (B ^ s) :=
            Real.sqrt_mul (Real.rpow_nonneg hA_pos.le _) _
        _ = (Real.sqrt A) ^ (1 - s) * (Real.sqrt B) ^ s := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
              ← Real.rpow_mul hA_pos.le, ← Real.rpow_mul hA_pos.le,
              ← Real.rpow_mul hB_pos.le, ← Real.rpow_mul hB_pos.le]
            ring_nf
        _ = hsNorm R₀ ^ (1 - s) * hsNorm R₁ ^ s := rfl

end SpectralLogConvexity

section JordanSqueezing

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- If `A ∘ T₁ = T₂ ∘ A`, then `A ∘ (T₁ - μ I)^k = (T₂ - μ I)^k ∘ A` for all `k : ℕ`. -/
lemma linearMap_pow_intertwine (A T₁ T₂ : V →ₗ[ℂ] V) (μ : ℂ)
    (hint : A.comp T₁ = T₂.comp A) (k : ℕ) :
    A.comp ((T₁ - μ • LinearMap.id) ^ k) = ((T₂ - μ • LinearMap.id) ^ k).comp A := by
  have h1 : A.comp (T₁ - μ • LinearMap.id) = (T₂ - μ • LinearMap.id).comp A := by
    ext v
    have hv := congrArg (fun f : V →ₗ[ℂ] V => f v) hint
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_sub, map_smul] at hv ⊢
    rw [hv]
  induction k with
  | zero =>
    change A.comp LinearMap.id = LinearMap.id.comp A
    simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    change A.comp (((T₁ - μ • LinearMap.id) ^ k).comp (T₁ - μ • LinearMap.id)) =
      (((T₂ - μ • LinearMap.id) ^ k).comp (T₂ - μ • LinearMap.id)).comp A
    rw [← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, h1, ← LinearMap.comp_assoc]

/-- An injective intertwiner `A ∘ T₁ = T₂ ∘ A` induces `finrank (ker (T₁ - μ)^k) ≤ finrank (ker (T₂ - μ)^k)`. -/
lemma finrank_ker_pow_le_of_injective_intertwine (A T₁ T₂ : V →ₗ[ℂ] V) (μ : ℂ) (k : ℕ)
    (hA : Function.Injective A) (hint : A.comp T₁ = T₂.comp A)
    [FiniteDimensional ℂ (LinearMap.ker ((T₂ - μ • LinearMap.id) ^ k))] :
    Module.finrank ℂ (LinearMap.ker ((T₁ - μ • LinearMap.id) ^ k)) ≤
      Module.finrank ℂ (LinearMap.ker ((T₂ - μ • LinearMap.id) ^ k)) := by
  let f : LinearMap.ker ((T₁ - μ • LinearMap.id) ^ k) →ₗ[ℂ]
      LinearMap.ker ((T₂ - μ • LinearMap.id) ^ k) :=
    { toFun := fun x =>
        ⟨A x.1, by
          rw [LinearMap.mem_ker]
          have h := congrArg (fun g : V →ₗ[ℂ] V => g x.1) (linearMap_pow_intertwine A T₁ T₂ μ hint k)
          simp only [LinearMap.comp_apply] at h
          rw [← h, LinearMap.mem_ker.mp x.2, map_zero]⟩
      map_add' := fun x y => by ext; exact map_add A x.1 y.1
      map_smul' := fun c x => by ext; exact map_smul A c x.1 }
  have hf_inj : Function.Injective f := fun x y hxy => by
    ext
    exact hA (congrArg Subtype.val hxy)
  exact LinearMap.finrank_le_finrank_of_injective hf_inj

/--
**Jordan-Block Dimension Squeezing (`ModularEndpoint`, Lemma 6.1(3), Step 3):**
If injective intertwiners `A, B` satisfy `A ∘ R₀ = R_s ∘ A` and `B ∘ R_s = R₁ ∘ B` and the
generalized eigenspace `ker (R₁ - μ I)^k` is finite-dimensional with the same `finrank` as
`ker (R₀ - μ I)^k`, then `finrank (ker (R_s - μ I)^k)` equals the common value.
-/
theorem jordan_kernel_finrank_eq_of_injective_intertwine
    (A B R₀ R_s R₁ : V →ₗ[ℂ] V) (μ : ℂ) (k : ℕ)
    (hA : Function.Injective A) (hB : Function.Injective B)
    (h1 : A.comp R₀ = R_s.comp A) (h2 : B.comp R_s = R₁.comp B)
    [FiniteDimensional ℂ (LinearMap.ker ((R₁ - μ • LinearMap.id) ^ k))]
    (heq : Module.finrank ℂ (LinearMap.ker ((R₀ - μ • LinearMap.id) ^ k)) =
      Module.finrank ℂ (LinearMap.ker ((R₁ - μ • LinearMap.id) ^ k))) :
    Module.finrank ℂ (LinearMap.ker ((R_s - μ • LinearMap.id) ^ k)) =
      Module.finrank ℂ (LinearMap.ker ((R₀ - μ • LinearMap.id) ^ k)) := by
  have hle1 : Module.finrank ℂ (LinearMap.ker ((R_s - μ • LinearMap.id) ^ k)) ≤
      Module.finrank ℂ (LinearMap.ker ((R₁ - μ • LinearMap.id) ^ k)) :=
    finrank_ker_pow_le_of_injective_intertwine B R_s R₁ μ k hB h2
  have : FiniteDimensional ℂ (LinearMap.ker ((R_s - μ • LinearMap.id) ^ k)) := by
    let g : LinearMap.ker ((R_s - μ • LinearMap.id) ^ k) →ₗ[ℂ]
        LinearMap.ker ((R₁ - μ • LinearMap.id) ^ k) :=
      { toFun := fun x =>
          ⟨B x.1, by
            rw [LinearMap.mem_ker]
            have h := congrArg (fun f : V →ₗ[ℂ] V => f x.1)
              (linearMap_pow_intertwine B R_s R₁ μ h2 k)
            simp only [LinearMap.comp_apply] at h
            rw [← h, LinearMap.mem_ker.mp x.2, map_zero]⟩
        map_add' := fun x y => by ext; exact map_add B x.1 y.1
        map_smul' := fun c x => by ext; exact map_smul B c x.1 }
    have hg_inj : Function.Injective g := fun x y hxy => by
      ext; exact hB (congrArg Subtype.val hxy)
    exact Module.Finite.of_injective g hg_inj
  have hle0 : Module.finrank ℂ (LinearMap.ker ((R₀ - μ • LinearMap.id) ^ k)) ≤
      Module.finrank ℂ (LinearMap.ker ((R_s - μ • LinearMap.id) ^ k)) :=
    finrank_ker_pow_le_of_injective_intertwine A R₀ R_s μ k hA h1
  omega

end JordanSqueezing

#print axioms interpOp_intertwine
#print axioms polar_interp_hs_log_convex
#print axioms jordan_kernel_finrank_eq_of_injective_intertwine

end ModularEndpoint.PolarInterpolation
