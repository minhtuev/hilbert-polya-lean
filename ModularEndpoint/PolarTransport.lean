import ModularEndpoint.Sylvester
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic

/-!
# Polar Transport Cost & Dyadic Geometric Cauchy Convergence (`ModularEndpoint`, Lemma 5.3 & Prop. 6.2)

This module formalizes the polar transport Hilbert–Schmidt resolvent estimate and the dyadic
Cauchy convergence mechanism from
*An Intrinsic Modular Hilbert–Pólya Operator as a Spectral Corollary of the Riemann Hypothesis*
(Hexagon `2612.07064v1`, Lemma 5.3 and Proposition 6.2 Steps 2–3):

1. Exact operator-level resolvent Sylvester identity: if `P R₁ = R₂ P` and `R₁' P = P R₂'`, then
   `P (R₁ - R₂) + (R₁ - R₂) P = (R₁ - R₁') P - P (R₂ - R₂')`.
2. Reflected spectral-parameter margin: for `|b| + h ≤ 1/2` and `t ≥ 4`,
   `t - 1/2 ≥ (7/8) * t` and `|±t + b| - h ≥ t - 1/2`.
3. Direct-sum Hilbert–Schmidt polar transport bound (Lemma 5.3, eq. (5.6)): combining
   `ModularEndpoint.Sylvester.direct_sum_sylvester_hs_bound` with the componentwise resolvent
   error bounds `hsNorm (E a) ≤ (2h / (t - 1/2)) * hsNorm (R a)` and
   `hsNorm (F a) ≤ (2h / (t - 1/2)) * hsNorm (R' a)` yields
   `hsNormDirectSum (R - R') ≤ (2h / (t - 1/2)) * (hsNormDirectSum R + hsNormDirectSum R')`,
   and inserting `hsNormDirectSum R, hsNormDirectSum R' ≤ √(K₂ log(2+t) / t)` gives the exact
   `O(h t^{-3/2} √(log(2+t)))` decay rate.
4. Dyadic geometric Cauchy convergence: any sequence in a complete normed space with
   `‖x (n+1) - x n‖ ≤ C * (1/2) ^ (n+1)` converges to a unique limit `x_∞` with
   `‖x n - x_∞‖ ≤ C * (1/2) ^ n`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators
open ModularEndpoint.Sylvester

namespace ModularEndpoint.PolarTransport

section OperatorSylvester

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/--
**Exact Resolvent–Sylvester Intertwining Identity (`ModularEndpoint`, Lemma 5.3, eq. (5.5)):**
If `P R₁ = R₂ P` and `R₁' P = P R₂'`, then
`P (R₁ - R₂) + (R₁ - R₂) P = (R₁ - R₁') P - P (R₂ - R₂')`.
-/
theorem resolvent_sylvester_identity (P R₁ R₂ R₁' R₂' : E →L[ℂ] E)
    (h1 : P * R₁ = R₂ * P) (h2 : R₁' * P = P * R₂') :
    P * (R₁ - R₂) + (R₁ - R₂) * P = (R₁ - R₁') * P - P * (R₂ - R₂') := by
  calc
    P * (R₁ - R₂) + (R₁ - R₂) * P
        = P * R₁ - P * R₂ + R₁ * P - R₂ * P := by noncomm_ring
    _ = R₂ * P - P * R₂ + R₁ * P - R₂ * P := by rw [h1]
    _ = R₁ * P - P * R₂ := by noncomm_ring
    _ = R₁ * P - R₁' * P - P * R₂ + P * R₂' := by rw [h2]; noncomm_ring
    _ = (R₁ - R₁') * P - P * (R₂ - R₂') := by noncomm_ring

end OperatorSylvester

section ReflectedMargin

/-- Reflected spectral parameter distance bound (`ModularEndpoint`, Lemma 5.1 & 5.3):
if `|b| + h ≤ 1/2` and `t ≥ 4`, then both `|t + b| - h ≥ t - 1/2` and `|-t + b| - h ≥ t - 1/2`,
and `t - 1/2 ≥ (7/8) * t > 0`. -/
theorem reflected_parameter_margin {b h t : ℝ} (hh : 0 ≤ h) (hbh : |b| + h ≤ 1 / 2) (ht : 4 ≤ t) :
    t - 1 / 2 ≤ |t + b| - h ∧ t - 1 / 2 ≤ |-t + b| - h ∧ (7 / 8 : ℝ) * t ≤ t - 1 / 2 := by
  have hb_lo : -(1 / 2 : ℝ) + h ≤ b := by
    have := neg_abs_le b; linarith
  have hb_hi : b ≤ 1 / 2 - h := by
    have := le_abs_self b; linarith
  have h1 : 0 ≤ t + b := by linarith
  have h2 : -t + b ≤ 0 := by linarith
  refine ⟨?_, ?_, by linarith⟩
  · rw [abs_of_nonneg h1]; linarith
  · rw [abs_of_nonpos h2]; linarith

end ReflectedMargin

section DirectSumPolarStep

/-- Scalar scaling of `hsNormDirectSumSq`: if `hsNorm (E a) ≤ c * hsNorm (R a)` (`c ≥ 0`)
on every block `a`, then `hsNormDirectSum E ≤ c * hsNormDirectSum R`. -/
lemma hsNormDirectSum_le_mul {α ι κ : Type*} [Fintype α] [Fintype ι] [Fintype κ]
    {c : ℝ} (hc : 0 ≤ c) (E R : α → ι → κ → ℂ)
    (hblock : ∀ a : α, hsNorm (E a) ≤ c * hsNorm (R a)) :
    hsNormDirectSum E ≤ c * hsNormDirectSum R := by
  have hsq : hsNormDirectSumSq E ≤ c ^ 2 * hsNormDirectSumSq R := by
    unfold hsNormDirectSumSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← hsNorm_sq (E a), ← hsNorm_sq (R a)]
    have h1 := pow_le_pow_left₀ (hsNorm_nonneg (E a)) (hblock a) 2
    linarith [show (c * hsNorm (R a)) ^ 2 = c ^ 2 * hsNorm (R a) ^ 2 by ring]
  have hR_nonneg : 0 ≤ hsNormDirectSumSq R :=
    Finset.sum_nonneg fun a _ => hsNormSq_nonneg (R a)
  calc
    hsNormDirectSum E
        = Real.sqrt (hsNormDirectSumSq E) := rfl
    _ ≤ Real.sqrt (c ^ 2 * hsNormDirectSumSq R) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (c ^ 2) * Real.sqrt (hsNormDirectSumSq R) :=
        Real.sqrt_mul (sq_nonneg c) _
    _ = c * hsNormDirectSum R := by rw [Real.sqrt_sq hc]; rfl

/--
**One-Step Direct-Sum Polar Transport Bound (`ModularEndpoint`, Lemma 5.3):**
Under componentwise positive Sylvester equations `P_a Δ_a + Δ_a P_a = E_a P_a - P_a F_a`
(expressed in spectral coordinates with `v a i > 0`, `w a j > 0`) and componentwise resolvent
bounds `‖E_a‖₂ ≤ (2h/(t - 1/2)) ‖R_a‖₂`, `‖F_a‖₂ ≤ (2h/(t - 1/2)) ‖R'_a‖₂`, the direct-sum
Hilbert–Schmidt difference satisfies
`‖Δ‖₂ ≤ (2h / (t - 1/2)) * (‖R‖₂ + ‖R'‖₂)`
uniformly in the number of blocks `Fintype.card α` and in the weights `v, w`.
-/
theorem polar_step_direct_sum_bound {α ι κ : Type*} [Fintype α] [Fintype ι] [Fintype κ]
    {h t : ℝ} (hh : 0 ≤ h) (ht : 1 / 2 < t)
    (v : α → ι → ℝ) (w : α → κ → ℝ)
    (hv : ∀ a i, 0 < v a i) (hw : ∀ a j, 0 < w a j)
    (Δ E F R R' : α → ι → κ → ℂ)
    (hSylv : ∀ a i j,
      ((v a i + w a j : ℝ) : ℂ) * Δ a i j = (w a j : ℂ) * E a i j - (v a i : ℂ) * F a i j)
    (hE : ∀ a, hsNorm (E a) ≤ (2 * h / (t - 1 / 2)) * hsNorm (R a))
    (hF : ∀ a, hsNorm (F a) ≤ (2 * h / (t - 1 / 2)) * hsNorm (R' a)) :
    hsNormDirectSum Δ ≤ (2 * h / (t - 1 / 2)) * (hsNormDirectSum R + hsNormDirectSum R') := by
  have hc : 0 ≤ 2 * h / (t - 1 / 2) := div_nonneg (by linarith) (by linarith)
  -- Apply `direct_sum_sylvester_hs_bound` with `-F` in place of `F`:
  let negF : α → ι → κ → ℂ := fun a i j => -F a i j
  have hSylv' : ∀ a i j,
      ((v a i + w a j : ℝ) : ℂ) * Δ a i j = (w a j : ℂ) * E a i j + (v a i : ℂ) * negF a i j := by
    intro a i j
    simp only [negF, mul_neg, ← sub_eq_add_neg]
    exact hSylv a i j
  have hnegF_norm : hsNormDirectSum negF = hsNormDirectSum F := by
    unfold hsNormDirectSum hsNormDirectSumSq hsNormSq negF
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by simp
  have h1 : hsNormDirectSum Δ ≤ hsNormDirectSum E + hsNormDirectSum F := by
    rw [← hnegF_norm]
    exact direct_sum_sylvester_hs_bound v w hv hw Δ E negF hSylv'
  have h2 : hsNormDirectSum E ≤ (2 * h / (t - 1 / 2)) * hsNormDirectSum R :=
    hsNormDirectSum_le_mul hc E R hE
  have h3 : hsNormDirectSum F ≤ (2 * h / (t - 1 / 2)) * hsNormDirectSum R' :=
    hsNormDirectSum_le_mul hc F R' hF
  linarith

/--
**Asymptotic Rate Specialization (`ModularEndpoint`, eq. (5.6)):**
Inserting `t ≥ 4` and the uniform resolvent bound `‖R‖₂, ‖R'‖₂ ≤ √(K₂ log(2+t) / t)` gives
`‖Δ‖₂ ≤ (32 / 7) * √K₂ * h * t ^ (-3/2) * √(log(2+t))`.
-/
theorem polar_step_asymptotic_rate {h t K₂ normΔ normR normR' : ℝ}
    (hh : 0 ≤ h) (ht : 4 ≤ t) (hK₂ : 0 ≤ K₂)
    (hstep : normΔ ≤ (2 * h / (t - 1 / 2)) * (normR + normR'))
    (hR : normR ≤ Real.sqrt (K₂ * Real.log (2 + t) / t))
    (hR' : normR' ≤ Real.sqrt (K₂ * Real.log (2 + t) / t)) :
    normΔ ≤ (32 / 7 : ℝ) * Real.sqrt K₂ * h * t ^ (-(3 / 2 : ℝ)) * Real.sqrt (Real.log (2 + t)) := by
  have ht_pos : 0 < t := by linarith
  have htm_pos : 0 < t - 1 / 2 := by linarith
  have hlog_nonneg : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith)
  have hinv_le : 2 * h / (t - 1 / 2) ≤ (16 / 7 : ℝ) * h / t := by
    have h78 : (7 / 8 : ℝ) * t ≤ t - 1 / 2 := by linarith
    have h1 : 1 / (t - 1 / 2) ≤ 1 / ((7 / 8 : ℝ) * t) :=
      one_div_le_one_div_of_le (by positivity) h78
    have h2 : (2 * h) * (1 / (t - 1 / 2)) ≤ (2 * h) * (1 / ((7 / 8 : ℝ) * t)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    calc
      2 * h / (t - 1 / 2) = (2 * h) * (1 / (t - 1 / 2)) := by ring
      _ ≤ (2 * h) * (1 / ((7 / 8 : ℝ) * t)) := h2
      _ = (16 / 7 : ℝ) * h / t := by field_simp [ht_pos.ne']; ring
  have hsqrt_split :
      Real.sqrt (K₂ * Real.log (2 + t) / t) =
        Real.sqrt K₂ * Real.sqrt (Real.log (2 + t)) * t ^ (-(1 / 2 : ℝ)) := by
    rw [div_eq_mul_inv, Real.sqrt_mul (mul_nonneg hK₂ hlog_nonneg),
      Real.sqrt_mul hK₂, Real.sqrt_inv, Real.sqrt_eq_rpow t, ← Real.rpow_neg ht_pos.le]
  have hpow : t ^ (-(1 / 2 : ℝ)) / t = t ^ (-(3 / 2 : ℝ)) := by
    calc
      t ^ (-(1 / 2 : ℝ)) / t = t ^ (-(1 / 2 : ℝ)) * t ^ (-(1 : ℝ)) := by
        rw [div_eq_mul_inv, Real.rpow_neg_one]
      _ = t ^ (-(1 / 2 : ℝ) + -(1 : ℝ)) := (Real.rpow_add ht_pos _ _).symm
      _ = t ^ (-(3 / 2 : ℝ)) := by norm_num
  have hsum_nonneg : 0 ≤ 2 * Real.sqrt (K₂ * Real.log (2 + t) / t) := by positivity
  calc
    normΔ ≤ (2 * h / (t - 1 / 2)) * (normR + normR') := hstep
    _ ≤ (2 * h / (t - 1 / 2)) * (2 * Real.sqrt (K₂ * Real.log (2 + t) / t)) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) htm_pos.le)
    _ ≤ ((16 / 7 : ℝ) * h / t) * (2 * Real.sqrt (K₂ * Real.log (2 + t) / t)) :=
        mul_le_mul_of_nonneg_right hinv_le hsum_nonneg
    _ = (32 / 7 : ℝ) * Real.sqrt K₂ * h * (t ^ (-(1 / 2 : ℝ)) / t) *
          Real.sqrt (Real.log (2 + t)) := by
        rw [hsqrt_split]; ring
    _ = (32 / 7 : ℝ) * Real.sqrt K₂ * h * t ^ (-(3 / 2 : ℝ)) *
          Real.sqrt (Real.log (2 + t)) := by rw [hpow]

end DirectSumPolarStep

section DyadicCauchy

variable {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]

/--
**Dyadic Geometric Cauchy Convergence (`ModularEndpoint`, eqs. (6.5) & (6.6)):**
If `x : ℕ → X` in a complete normed group obeys `‖x (n + 1) - x n‖ ≤ C * (1 / 2) ^ (n + 1)`
(`C ≥ 0`), then `x` converges to a unique limit `x_∞` with explicit geometric error bound
`‖x n - x_∞‖ ≤ C * (1 / 2) ^ n` for every `n : ℕ`.
-/
theorem dyadic_cauchy_limit (x : ℕ → X) {C : ℝ}
    (hstep : ∀ n : ℕ, ‖x (n + 1) - x n‖ ≤ C * (1 / 2 : ℝ) ^ (n + 1)) :
    ∃ x_inf : X, Filter.Tendsto x Filter.atTop (nhds x_inf) ∧
      ∀ n : ℕ, ‖x n - x_inf‖ ≤ C * (1 / 2 : ℝ) ^ n := by
  have hdist : ∀ n : ℕ, dist (x n) (x (n + 1)) ≤ (C / 2) * (1 / 2 : ℝ) ^ n := by
    intro n
    rw [dist_comm, dist_eq_norm]
    calc
      ‖x (n + 1) - x n‖ ≤ C * (1 / 2 : ℝ) ^ (n + 1) := hstep n
      _ = (C / 2) * (1 / 2 : ℝ) ^ n := by rw [pow_succ]; ring
  have hcauchy : CauchySeq x :=
    cauchySeq_of_le_geometric (1 / 2 : ℝ) (C / 2) (by norm_num) hdist
  obtain ⟨x_inf, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨x_inf, hlim, fun n => ?_⟩
  have hle := dist_le_of_le_geometric_of_tendsto (1 / 2 : ℝ) (C / 2) (by norm_num) hdist hlim n
  rw [dist_eq_norm] at hle
  calc
    ‖x n - x_inf‖ ≤ (C / 2) * (1 / 2 : ℝ) ^ n / (1 - 1 / 2 : ℝ) := hle
    _ = C * (1 / 2 : ℝ) ^ n := by ring

end DyadicCauchy

#print axioms resolvent_sylvester_identity
#print axioms reflected_parameter_margin
#print axioms polar_step_direct_sum_bound
#print axioms polar_step_asymptotic_rate
#print axioms dyadic_cauchy_limit

end ModularEndpoint.PolarTransport
