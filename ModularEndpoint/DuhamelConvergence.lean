import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Common-Center Shift, Kernel Exclusion & Duhamel Convergence (`ModularEndpoint`, Prop. 6.2)

This module formalizes the three analytic convergence pillars of Proposition 6.2 in
*An Intrinsic Modular Hilbert–Pólya Operator as a Spectral Corollary of the Riemann Hypothesis*
(Hexagon `2612.07064v1`, Proposition 6.2 Steps 3, 4, and 5):

1. **Common-Center Resolvent Shift Identity (Step 3):**
   If `RAz - RAw = δ • (RAz * RAw)` and `RBz - RBw = δ • (RBw * RBz)` (the first resolvent
   identities with `δ = z - w`), then
   `RAz - RBz = (1 + δ • RAz) * (RAw - RBw) * (1 + δ • RBz)`,
   with uniform outer operator-norm bound `‖1 + δ • R‖ ≤ 9 / 8` when `|b| ≤ 1/2, t ≥ 4`.
2. **Exclusion of a Limiting Kernel (Step 4):**
   If `(-i t) R₀(i t) x → x` as `t → ∞` while `‖(-i t) R(i t) - (-i t) R₀(i t)‖ → 0`, then
   `(-i t) R(i t) x → x`; hence `R(i t) x = 0` for large `t` forces `x = 0`.
3. **Duhamel Perturbation Identity & Bound (Step 5):**
   On any complex Banach space `E`, if `τ ↦ U(u - τ)(V(τ) v)` has derivative
   `U(u - τ)(Δ (V(τ) v))` on `[0, u]` (with `U(0) = 1`, `V(0) = 1`), then
   `V(u) v - U(u) v = ∫ τ in 0..u, U(u - τ)(Δ (V(τ) v))`
   and `‖V(u) v - U(u) v‖ ≤ h * |u| * exp(|u| / 2) * ‖v‖` under `‖U(s)‖ ≤ exp(|s|/2)`,
   `‖V(τ)‖ ≤ exp(|τ|/2)`, `‖Δ‖ ≤ h`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology

namespace ModularEndpoint.DuhamelConvergence

section CommonCenterShift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/--
**Common-Center Resolvent Shift Identity (`ModularEndpoint`, Prop. 6.2 Step 3):**
If `RAz - RAw = δ • (RAz * RAw)` and `RBz - RBw = δ • (RBw * RBz)`, then
`RAz - RBz = (1 + δ • RAz) * (RAw - RBw) * (1 + δ • RBz)`.
-/
theorem common_center_resolvent_shift (RAz RAw RBz RBw : E →L[ℂ] E) (δ : ℂ)
    (hA : RAz - RAw = δ • (RAz * RAw))
    (hB : RBz - RBw = δ • (RBw * RBz)) :
    RAz - RBz = (1 + δ • RAz) * (RAw - RBw) * (1 + δ • RBz) := by
  have hA' : (1 + δ • RAz) * RAw = RAz := by
    rw [add_mul, one_mul, smul_mul_assoc, ← hA]
    abel
  have hB' : RBw * (1 + δ • RBz) = RBz := by
    rw [mul_add, mul_one, mul_smul_comm, ← hB]
    abel
  symm
  calc
    (1 + δ • RAz) * (RAw - RBw) * (1 + δ • RBz)
        = ((1 + δ • RAz) * RAw) * (1 + δ • RBz) -
            (1 + δ • RAz) * (RBw * (1 + δ • RBz)) := by
          simp only [mul_sub, sub_mul, mul_assoc]
    _ = RAz * (1 + δ • RBz) - (1 + δ • RAz) * RBz := by rw [hA', hB']
    _ = (RAz + δ • (RAz * RBz)) - (RBz + δ • (RAz * RBz)) := by
          rw [mul_add, mul_one, add_mul, one_mul, mul_smul_comm, smul_mul_assoc]
    _ = RAz - RBz := by abel

/-- Uniform `9/8` outer factor bound (`ModularEndpoint`, Prop. 6.2 Step 3):
for `‖δ‖ ≤ 1/2` and `‖R‖ ≤ 1/t` with `t ≥ 4`, `‖1 + δ • R‖ ≤ 9 / 8`. -/
theorem common_center_outer_norm_le {R : E →L[ℂ] E} {δ : ℂ} {t : ℝ}
    (ht : 4 ≤ t) (hδ : ‖δ‖ ≤ 1 / 2) (hR : ‖R‖ ≤ 1 / t) :
    ‖(1 : E →L[ℂ] E) + δ • R‖ ≤ (9 / 8 : ℝ) := by
  have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound (1 : E →L[ℂ] E) zero_le_one fun v => by simp
  have ht_pos : 0 < t := by linarith
  have hR_le : ‖R‖ ≤ 1 / 4 := by
    have : 1 / t ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) ht
    linarith
  have hprod : ‖δ • R‖ ≤ 1 / 8 := by
    rw [norm_smul]
    nlinarith [norm_nonneg δ, norm_nonneg R]
  calc
    ‖(1 : E →L[ℂ] E) + δ • R‖ ≤ ‖(1 : E →L[ℂ] E)‖ + ‖δ • R‖ := norm_add_le _ _
    _ ≤ 1 + 1 / 8 := by linarith
    _ = 9 / 8 := by norm_num

end CommonCenterShift

section KernelExclusion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/--
**Exclusion of a Limiting Kernel (`ModularEndpoint`, Prop. 6.2 Step 4):**
If `S₀ t x → x` as `t → ∞` and `‖S t - S₀ t‖ → 0` as `t → ∞`, then `S t x → x`.
In particular, if `S t x = 0` for all sufficiently large `t`, then `x = 0`.
-/
theorem tendsto_of_opNorm_diff_tendsto_zero (S S₀ : ℝ → E →L[ℂ] E) (x : E)
    (hS₀ : Tendsto (fun t => S₀ t x) atTop (nhds x))
    (hdiff : Tendsto (fun t => ‖S t - S₀ t‖) atTop (nhds 0)) :
    Tendsto (fun t => S t x) atTop (nhds x) := by
  have hvec_zero : Tendsto (fun t => (S t - S₀ t) x) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _)
      (fun t => ContinuousLinearMap.le_opNorm (S t - S₀ t) x) ?_
    simpa using hdiff.mul_const ‖x‖
  have hsum : Tendsto (fun t => (S t - S₀ t) x + S₀ t x) atTop (nhds (0 + x)) :=
    hvec_zero.add hS₀
  simpa [sub_apply, sub_add_cancel] using hsum

theorem limiting_resolvent_injective (S S₀ : ℝ → E →L[ℂ] E) (x : E)
    (hS₀ : Tendsto (fun t => S₀ t x) atTop (nhds x))
    (hdiff : Tendsto (fun t => ‖S t - S₀ t‖) atTop (nhds 0))
    (hker : ∀ᶠ t in atTop, S t x = 0) :
    x = 0 := by
  have hlim := tendsto_of_opNorm_diff_tendsto_zero S S₀ x hS₀ hdiff
  have hzero : Tendsto (fun t => S t x) atTop (nhds 0) :=
    tendsto_const_nhds.congr' (hker.mono fun _ ht => ht.symm)
  exact tendsto_nhds_unique hlim hzero

end KernelExclusion

section DuhamelBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/--
**Duhamel Perturbation Identity (`ModularEndpoint`, Prop. 6.2 Step 5):**
If `U, V : ℝ → E →L[ℂ] E` satisfy `U 0 = 1`, `V 0 = 1`, and `τ ↦ U (u - τ) (V τ v)` has
derivative `U (u - τ) (Δ (V τ v))` on `uIcc 0 u` with integrable integrand, then
`V u v - U u v = ∫ τ in (0 : ℝ)..u, U (u - τ) (Δ (V τ v))`.
-/
theorem duhamel_identity (U V : ℝ → E →L[ℂ] E) (Δ : E →L[ℂ] E) (u : ℝ) (v : E)
    (hU0 : U 0 = 1) (hV0 : V 0 = 1)
    (hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun s => U (u - s) (V s v)) (U (u - τ) (Δ (V τ v))) τ)
    (hint : IntervalIntegrable (fun τ => U (u - τ) (Δ (V τ v))) volume 0 u) :
    V u v - U u v = ∫ τ in (0 : ℝ)..u, U (u - τ) (Δ (V τ v)) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [sub_self, hU0, sub_zero, hV0, one_apply_eq_self] at hftc
  exact hftc.symm

/--
**Duhamel Group-Convergence Bound (`ModularEndpoint`, Prop. 6.2 Step 5):**
Under `‖U s‖ ≤ exp(|s| / 2)`, `‖V τ‖ ≤ exp(|τ| / 2)`, and `‖Δ‖ ≤ h`, the Duhamel integral
satisfies `‖V u v - U u v‖ ≤ h * |u| * exp(|u| / 2) * ‖v‖`.
-/
theorem duhamel_perturbation_bound (U V : ℝ → E →L[ℂ] E) (Δ : E →L[ℂ] E) (u h : ℝ) (v : E)
    (hU0 : U 0 = 1) (hV0 : V 0 = 1)
    (hU : ∀ s : ℝ, ‖U s‖ ≤ Real.exp (|s| / 2))
    (hV : ∀ τ : ℝ, ‖V τ‖ ≤ Real.exp (|τ| / 2))
    (hΔ : ‖Δ‖ ≤ h)
    (hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun s => U (u - s) (V s v)) (U (u - τ) (Δ (V τ v))) τ)
    (hint : IntervalIntegrable (fun τ => U (u - τ) (Δ (V τ v))) volume 0 u) :
    ‖V u v - U u v‖ ≤ h * |u| * Real.exp (|u| / 2) * ‖v‖ := by
  rw [duhamel_identity U V Δ u v hU0 hV0 hderiv hint]
  have hh : 0 ≤ h := (norm_nonneg Δ).trans hΔ
  have hbound : ∀ τ ∈ Set.uIoc (0 : ℝ) u,
      ‖U (u - τ) (Δ (V τ v))‖ ≤ h * Real.exp (|u| / 2) * ‖v‖ := by
    intro τ hτ
    have hmem : τ ∈ Set.uIcc (0 : ℝ) u := Set.uIoc_subset_uIcc hτ
    have habs_add : |u - τ| + |τ| = |u| := by
      rcases le_total 0 u with hu | hu
      · rw [Set.uIcc_of_le hu] at hmem
        rw [abs_of_nonneg (by linarith [hmem.2]), abs_of_nonneg hmem.1, abs_of_nonneg hu]
        ring
      · rw [Set.uIcc_of_ge hu] at hmem
        rw [abs_of_nonpos (by linarith [hmem.1]), abs_of_nonpos hmem.2, abs_of_nonpos hu]
        ring
    have hexp_mul : Real.exp (|u - τ| / 2) * Real.exp (|τ| / 2) = Real.exp (|u| / 2) := by
      rw [← Real.exp_add]
      congr 1
      linarith
    calc
      ‖U (u - τ) (Δ (V τ v))‖
          ≤ ‖U (u - τ)‖ * ‖Δ (V τ v)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖U (u - τ)‖ * (‖Δ‖ * ‖V τ v‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖U (u - τ)‖ * (‖Δ‖ * (‖V τ‖ * ‖v‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
            (norm_nonneg _)
      _ ≤ Real.exp (|u - τ| / 2) * (h * (Real.exp (|τ| / 2) * ‖v‖)) := by
          gcongr
          · exact hU (u - τ)
          · exact hV τ
      _ = h * (Real.exp (|u - τ| / 2) * Real.exp (|τ| / 2)) * ‖v‖ := by ring
      _ = h * Real.exp (|u| / 2) * ‖v‖ := by rw [hexp_mul]
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  calc
    ‖∫ τ in (0 : ℝ)..u, U (u - τ) (Δ (V τ v))‖
        ≤ h * Real.exp (|u| / 2) * ‖v‖ * |u - 0| := hnorm_int
    _ = h * |u| * Real.exp (|u| / 2) * ‖v‖ := by rw [sub_zero]; ring

end DuhamelBound

#print axioms common_center_resolvent_shift
#print axioms common_center_outer_norm_le
#print axioms limiting_resolvent_injective
#print axioms duhamel_identity
#print axioms duhamel_perturbation_bound

end ModularEndpoint.DuhamelConvergence
