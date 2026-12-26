import ModularEndpoint.SpectralEndpoint
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic

/-!
# Block Lower-Triangular Decoupling & First-Split Detection (`ModularEndpoint`, §6.2 & Prop. 7.1)

This module formalizes two structural ingredients of the dyadic path in
*An Intrinsic Modular Hilbert–Pólya Operator as a Spectral Corollary of the Riemann Hypothesis*
(Hexagon `2612.07064v1`, Section 6.2 First Half, Prop. 6.2 Step 1, and Proposition 7.1):

1. **Block Lower-Triangular Decoupling (§6.2):** For any bounded operator `M` on `E₁ × E₂`
   with `M₁₂ = 0`, scaling the lower-left block `M₂₁` by `α ∈ [0, 1]` equals the convex
   combination `((1 + α)/2) • M + ((1 - α)/2) • (J * M * J)` with `J = diag(1, -1)`.
   Hence `‖M_α‖ ≤ ‖M‖` for all `α ∈ [0, 1]` (preserving the exact parent group bound),
   and for `α ≠ 0`, `M_α` is similar to `M` via `diag(1, α)`.
2. **Lower-Left Block Extraction Bound (Prop. 6.2 Step 1):** If `R` is block lower-triangular
   and `R_adj` is block upper-triangular (`R_adj₂₁ = 0`), then `R₂₁ = (R - R_adj)₂₁`, so
   `‖R₂₁‖ ≤ ‖R - R_adj‖`.
3. **First-Split Detection of `C = 0` (Proposition 7.1):** Under the functional-equation
   Schwarz reflection symmetry `ρ ↦ 1 - ρ̄`, vanishing of the defect operator `C = 0` holds
   if and only if the single upper open half-strip `{k | 1/2 < Re(ρ k)}` is empty.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ModularEndpoint.BlockDecoupling

section TwoByTwoBlocks

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]

/-- Construct a block lower-triangular continuous linear map `[[M₁₁, 0], [M₂₁, M₂₂]]`
on `E₁ × E₂`. -/
def blockLower (M₁₁ : E₁ →L[ℂ] E₁) (M₂₁ : E₁ →L[ℂ] E₂) (M₂₂ : E₂ →L[ℂ] E₂) :
    (E₁ × E₂) →L[ℂ] (E₁ × E₂) :=
  (M₁₁.comp (ContinuousLinearMap.fst ℂ E₁ E₂)).prod
    (M₂₁.comp (ContinuousLinearMap.fst ℂ E₁ E₂) + M₂₂.comp (ContinuousLinearMap.snd ℂ E₁ E₂))

/-- The diagonal reflection involution `J = diag(1, -1)` on `E₁ × E₂`. -/
def blockReflect : (E₁ × E₂) →L[ℂ] (E₁ × E₂) :=
  (ContinuousLinearMap.fst ℂ E₁ E₂).prod (-ContinuousLinearMap.snd ℂ E₁ E₂)

/-- The diagonal similarity `D_α = diag(1, α)` on `E₁ × E₂`. -/
def blockScale (α : ℂ) : (E₁ × E₂) →L[ℂ] (E₁ × E₂) :=
  (ContinuousLinearMap.fst ℂ E₁ E₂).prod (α • ContinuousLinearMap.snd ℂ E₁ E₂)

@[simp]
lemma blockLower_apply (M₁₁ : E₁ →L[ℂ] E₁) (M₂₁ : E₁ →L[ℂ] E₂) (M₂₂ : E₂ →L[ℂ] E₂)
    (v : E₁ × E₂) :
    blockLower M₁₁ M₂₁ M₂₂ v = (M₁₁ v.1, M₂₁ v.1 + M₂₂ v.2) :=
  rfl

@[simp]
lemma blockReflect_apply (v : E₁ × E₂) :
    blockReflect v = (v.1, -v.2) :=
  rfl

@[simp]
lemma blockScale_apply (α : ℂ) (v : E₁ × E₂) :
    blockScale α v = (v.1, α • v.2) :=
  rfl

/-- `J` is an isometry (`‖J v‖ = ‖v‖`), hence `‖J‖ ≤ 1`. -/
lemma blockReflect_norm_apply (v : E₁ × E₂) : ‖blockReflect v‖ = ‖v‖ := by
  simp [Prod.norm_def]

lemma blockReflect_opNorm_le_one : ‖(blockReflect : (E₁ × E₂) →L[ℂ] (E₁ × E₂))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [blockReflect_norm_apply, one_mul]

/--
**Convex-Combination Decoupling Identity (`ModularEndpoint`, §6.2 First Half):**
Scaling the lower-left block by `α : ℂ` equals
`((1 + α)/2) • M + ((1 - α)/2) • (J * M * J)`.
-/
theorem blockLower_convex_identity (M₁₁ : E₁ →L[ℂ] E₁) (M₂₁ : E₁ →L[ℂ] E₂)
    (M₂₂ : E₂ →L[ℂ] E₂) (α : ℂ) :
    blockLower M₁₁ (α • M₂₁) M₂₂ =
      (((1 + α) / 2 : ℂ) • blockLower M₁₁ M₂₁ M₂₂) +
        (((1 - α) / 2 : ℂ) • (blockReflect * blockLower M₁₁ M₂₁ M₂₂ * blockReflect)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · change M₁₁ v.1 = ((1 + α) / 2) • M₁₁ v.1 + ((1 - α) / 2) • M₁₁ v.1
    rw [← add_smul]
    have h1 : ((1 + α) / 2 : ℂ) + (1 - α) / 2 = 1 := by ring
    rw [h1, one_smul]
  · change α • M₂₁ v.1 + M₂₂ v.2 =
      ((1 + α) / 2) • (M₂₁ v.1 + M₂₂ v.2) + ((1 - α) / 2) • (-(M₂₁ v.1 + M₂₂ (-v.2)))
    rw [map_neg, neg_add, neg_neg, smul_add, smul_add, smul_neg]
    have h1 : ((1 + α) / 2 : ℂ) • M₂₁ v.1 + -(((1 - α) / 2 : ℂ) • M₂₁ v.1) = α • M₂₁ v.1 := by
      rw [← neg_smul, ← add_smul]
      congr 1; ring
    have h2 : ((1 + α) / 2 : ℂ) • M₂₂ v.2 + ((1 - α) / 2 : ℂ) • M₂₂ v.2 = M₂₂ v.2 := by
      rw [← add_smul]
      have h : ((1 + α) / 2 : ℂ) + (1 - α) / 2 = 1 := by ring
      rw [h, one_smul]
    calc
      α • M₂₁ v.1 + M₂₂ v.2
          = (((1 + α) / 2 : ℂ) • M₂₁ v.1 + -(((1 - α) / 2 : ℂ) • M₂₁ v.1)) +
              (((1 + α) / 2 : ℂ) • M₂₂ v.2 + ((1 - α) / 2 : ℂ) • M₂₂ v.2) := by
            rw [h1, h2]
      _ = (((1 + α) / 2 : ℂ) • M₂₁ v.1 + ((1 + α) / 2 : ℂ) • M₂₂ v.2) +
            (-(((1 - α) / 2 : ℂ) • M₂₁ v.1) + ((1 - α) / 2 : ℂ) • M₂₂ v.2) := by abel

/--
**Convex Norm Preservation (`ModularEndpoint`, §6.2 First Half):**
For all real `α ∈ [0, 1]`, decoupling the lower-left block never increases operator norm:
`‖blockLower M₁₁ (α • M₂₁) M₂₂‖ ≤ ‖blockLower M₁₁ M₂₁ M₂₂‖`.
-/
theorem blockLower_norm_le_of_mem_unit_interval (M₁₁ : E₁ →L[ℂ] E₁) (M₂₁ : E₁ →L[ℂ] E₂)
    (M₂₂ : E₂ →L[ℂ] E₂) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ‖blockLower M₁₁ ((α : ℂ) • M₂₁) M₂₂‖ ≤ ‖blockLower M₁₁ M₂₁ M₂₂‖ := by
  let M : (E₁ × E₂) →L[ℂ] (E₁ × E₂) := blockLower M₁₁ M₂₁ M₂₂
  let J : (E₁ × E₂) →L[ℂ] (E₁ × E₂) := blockReflect
  change ‖blockLower M₁₁ ((α : ℂ) • M₂₁) M₂₂‖ ≤ ‖M‖
  rw [blockLower_convex_identity M₁₁ M₂₁ M₂₂ (α : ℂ)]
  change ‖(((1 + (α : ℂ)) / 2 : ℂ) • M) + (((1 - (α : ℂ)) / 2 : ℂ) • (J * M * J))‖ ≤ ‖M‖
  have hJ : ‖J‖ ≤ 1 := blockReflect_opNorm_le_one
  have hJMJ : ‖J * M * J‖ ≤ ‖M‖ := by
    calc
      ‖J * M * J‖ ≤ ‖J * M‖ * ‖J‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖J‖ * ‖M‖) * ‖J‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖M‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hJ (norm_nonneg _)) hJ (norm_nonneg _)
            (by positivity)
      _ = ‖M‖ := by ring
  have hc1 : ‖((1 + (α : ℂ)) / 2 : ℂ)‖ = (1 + α) / 2 := by
    have heq : ((1 + (α : ℂ)) / 2 : ℂ) = (((1 + α) / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hc2 : ‖((1 - (α : ℂ)) / 2 : ℂ)‖ = (1 - α) / 2 := by
    have heq : ((1 - (α : ℂ)) / 2 : ℂ) = (((1 - α) / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  calc
    ‖(((1 + (α : ℂ)) / 2 : ℂ) • M) + (((1 - (α : ℂ)) / 2 : ℂ) • (J * M * J))‖
        ≤ ‖((1 + (α : ℂ)) / 2 : ℂ) • M‖ + ‖((1 - (α : ℂ)) / 2 : ℂ) • (J * M * J)‖ :=
          norm_add_le _ _
    _ = ((1 + α) / 2) * ‖M‖ + ((1 - α) / 2) * ‖J * M * J‖ := by
        rw [norm_smul, norm_smul, hc1, hc2]
    _ ≤ ((1 + α) / 2) * ‖M‖ + ((1 - α) / 2) * ‖M‖ := by
        gcongr
    _ = ‖M‖ := by ring

/--
**Similarity Intertwining for `α ≠ 0` (`ModularEndpoint`, §6.2 First Half):**
`D_α * M = M_α * D_α` and `D_{α⁻¹} * D_α = 1`, `D_α * D_{α⁻¹} = 1`, so for `α ≠ 0`
all Jordan blocks and eigenvalues are preserved identically.
-/
theorem blockLower_scale_intertwine (M₁₁ : E₁ →L[ℂ] E₁) (M₂₁ : E₁ →L[ℂ] E₂)
    (M₂₂ : E₂ →L[ℂ] E₂) (α : ℂ) :
    blockScale α * blockLower M₁₁ M₂₁ M₂₂ = blockLower M₁₁ (α • M₂₁) M₂₂ * blockScale α := by
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · rfl
  · change α • (M₂₁ v.1 + M₂₂ v.2) = α • M₂₁ v.1 + M₂₂ (α • v.2)
    rw [smul_add, map_smul]

lemma blockScale_mul_inv {α : ℂ} (hα : α ≠ 0) :
    (blockScale α : (E₁ × E₂) →L[ℂ] (E₁ × E₂)) * blockScale α⁻¹ = 1 ∧
      (blockScale α⁻¹ : (E₁ × E₂) →L[ℂ] (E₁ × E₂)) * blockScale α = 1 := by
  constructor <;> (apply ContinuousLinearMap.ext; intro v; apply Prod.ext <;> simp [smul_smul, hα])

/--
**Lower-Left Block Extraction Bound (`ModularEndpoint`, Prop. 6.2 Step 1):**
If `R` is block lower-triangular (`M₂₁ = R₂₁`) and `R_adj` is block upper-triangular
(`(R_adj (x, 0)).2 = 0`), then `‖R₂₁‖ ≤ ‖R - R_adj‖`.
-/
theorem lowerLeft_norm_le_sub_upper (M₁₁ : E₁ →L[ℂ] E₁) (M₂₁ : E₁ →L[ℂ] E₂)
    (M₂₂ : E₂ →L[ℂ] E₂) (R_adj : (E₁ × E₂) →L[ℂ] (E₁ × E₂))
    (hupper : ∀ x : E₁, (R_adj (x, (0 : E₂))).2 = 0) :
    ‖M₂₁‖ ≤ ‖blockLower M₁₁ M₂₁ M₂₂ - R_adj‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have hcoord : ((blockLower M₁₁ M₂₁ M₂₂ - R_adj) (x, (0 : E₂))).2 = M₂₁ x := by
    change (M₂₁ x + M₂₂ 0) - (R_adj (x, 0)).2 = M₂₁ x
    rw [map_zero, add_zero, hupper x, sub_zero]
  have hnorm_x : ‖(x, (0 : E₂))‖ = ‖x‖ := by
    simp [Prod.norm_def]
  calc
    ‖M₂₁ x‖ = ‖((blockLower M₁₁ M₂₁ M₂₂ - R_adj) (x, (0 : E₂))).2‖ := by rw [hcoord]
    _ ≤ ‖(blockLower M₁₁ M₂₁ M₂₂ - R_adj) (x, (0 : E₂))‖ := le_max_right _ _
    _ ≤ ‖blockLower M₁₁ M₂₁ M₂₂ - R_adj‖ * ‖(x, (0 : E₂))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖blockLower M₁₁ M₂₁ M₂₂ - R_adj‖ * ‖x‖ := by rw [hnorm_x]

end TwoByTwoBlocks

section FirstSplitDetection

/--
**Detection of `C = 0` at the Very First Split (`ModularEndpoint`, Proposition 7.1):**
For any critical-strip zero family `ρ : ι → ℂ` invariant under Schwarz reflection
`β ↦ 1 - β`, the off-critical defect operator `C` vanishes if and only if the single
upper half-strip `{k | 1/2 < Re(ρ k)}` is empty.
-/
theorem first_split_detects_defect_zero {ι : Type*} (ρ : ι → ℂ)
    (hstrip : ∀ k, 0 ≤ (ρ k).re ∧ (ρ k).re ≤ 1)
    (hrefl : ∀ k : ι, ∃ k' : ι, (ρ k').re = 1 - (ρ k).re) :
    ModularEndpoint.SpectralEndpoint.defectOp ρ hstrip = 0 ↔
      ∀ k : ι, ¬ ((1 / 2 : ℝ) < (ρ k).re) := by
  rw [ModularEndpoint.SpectralEndpoint.defectOp_eq_zero_iff_critical_line]
  constructor
  · intro hcrit k hgt
    linarith [hcrit k]
  · intro hno_upper k
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨k', hk'⟩ := hrefl k
      exact hno_upper k' (by linarith)
    · exact hno_upper k hgt

end FirstSplitDetection

#print axioms blockLower_convex_identity
#print axioms blockLower_norm_le_of_mem_unit_interval
#print axioms blockLower_scale_intertwine
#print axioms lowerLeft_norm_le_sub_upper
#print axioms first_split_detects_defect_zero

end ModularEndpoint.BlockDecoupling
