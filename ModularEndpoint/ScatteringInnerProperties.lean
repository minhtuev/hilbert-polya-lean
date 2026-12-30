import ModularEndpoint.ZetaScatteringInner
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Tactic

/-!
# Analytic Properties & Boundary Unitary Operator of `Θ(q) = ξ(q)/ξ(1+q)` (`ModularEndpoint`, §2, Lemma 2.1)

This module proves the remaining concrete real-ray, reflection, and boundary-operator properties
of the modular scattering function `modularTheta q = modularXi q / modularXi (1 + q)` directly
from Mathlib (`fc4f59e5`):

1. **Exact Scattering Reflection / Unitarity Functional Equation (`modularTheta_neg_mul`):**
   Whenever `modularXi q ≠ 0` and `modularXi (1 + q) ≠ 0`, `modularTheta (-q) * modularTheta q = 1`.
2. **Elementary Gamma-Ratio Upper Bound (`real_gamma_ratio_le`):**
   For every real `x > 0`,
   `Real.Gamma x / Real.Gamma (x + 1 / 2) ≤ Real.sqrt (x + 1 / 2) / x`,
   proved directly from `Real.Gamma_eq_integral` via the pointwise quadratic bound
   `a b ≤ (1 / (2 c)) a² + (c / 2) b²` with `c = 1 / √(x + 1/2)` and `Real.Gamma_add_one`.
3. **Real-Ray Positivity, Explicit `O(R^{-1/2})` Bound & Decay (`modularTheta_tendsto_zero_real_ray`):**
   - For every real `R > 1`, `(modularTheta (R : ℂ)).im = 0` and `0 < (modularTheta (R : ℂ)).re`;
   - For every real `R ≥ 4`, `‖modularTheta (R : ℂ)‖ ≤ 4 * Real.sqrt Real.pi / Real.sqrt R`;
   - Consequently `Tendsto (fun R : ℝ => modularTheta (R : ℂ)) atTop (nhds 0)` (`ModularEndpoint`,
     Lemma 2.1 — the exact analytic decay driving the reproducing-kernel null sequence in §8!).
4. **Concrete Unitary Boundary Multiplication Operator (`scatteringBoundaryUnitary`):**
   On `Lp ℂ 2 (volume : Measure ℝ)`, pointwise multiplication by `η ↦ modularTheta (η * I)` is
   constructed as a concrete `LinearIsometryEquiv` (unitary operator) using the already-proved
   unimodularity `‖modularTheta (η * I)‖ = 1` and continuity along the imaginary axis.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal
open ModularEndpoint.ZetaScatteringInner

namespace ModularEndpoint.ScatteringInnerProperties

section ReflectionAndGammaBound

/-- **Scattering Reflection / Unitarity Functional Equation (`ModularEndpoint`, §2):**
`modularTheta (-q) * modularTheta q = 1` wherever `modularXi q ≠ 0` and `modularXi (1 + q) ≠ 0`. -/
theorem modularTheta_neg_mul {q : ℂ} (hq : modularXi q ≠ 0) (h1q : modularXi (1 + q) ≠ 0) :
    modularTheta (-q) * modularTheta q = 1 := by
  unfold modularTheta
  have h1 : modularXi (-q) = modularXi (1 + q) := by
    have h := modularXi_one_sub (-q)
    have heq : (1 : ℂ) - (-q) = 1 + q := by ring
    rw [heq] at h
    exact h.symm
  have h2 : modularXi (1 + (-q)) = modularXi q := by
    have heq : (1 : ℂ) + (-q) = 1 - q := by ring
    rw [heq]
    exact modularXi_one_sub q
  rw [h1, h2]
  field_simp [hq, h1q]

/-- **Elementary Gamma-Ratio Bound (Gautschi upper bound):**
For every real `x > 0`, `Real.Gamma x / Real.Gamma (x + 1 / 2) ≤ Real.sqrt (x + 1 / 2) / x`. -/
theorem real_gamma_ratio_le {x : ℝ} (hx : 0 < x) :
    Real.Gamma x / Real.Gamma (x + 1 / 2) ≤ Real.sqrt (x + 1 / 2) / x := by
  have hx12 : 0 < x + 1 / 2 := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have hx32 : 0 < x + 3 / 2 := by linarith
  have hG12_pos : 0 < Real.Gamma (x + 1 / 2) := Real.Gamma_pos_of_pos hx12
  have hG1 : Real.Gamma (x + 1) = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ ((x + 1) - 1) :=
    Real.Gamma_eq_integral hx1
  have hG12 : Real.Gamma (x + 1 / 2) = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ ((x + 1 / 2) - 1) :=
    Real.Gamma_eq_integral hx12
  have hG32 : Real.Gamma (x + 3 / 2) = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ ((x + 3 / 2) - 1) :=
    Real.Gamma_eq_integral hx32
  have hint1 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((x + 1) - 1)) (Set.Ioi 0) volume :=
    Real.GammaIntegral_convergent hx1
  have hint12 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((x + 1 / 2) - 1)) (Set.Ioi 0) volume :=
    Real.GammaIntegral_convergent hx12
  have hint32 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((x + 3 / 2) - 1)) (Set.Ioi 0) volume :=
    Real.GammaIntegral_convergent hx32
  set s : ℝ := Real.sqrt (x + 1 / 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hx12
  have hs_sq : s * s = x + 1 / 2 := Real.mul_self_sqrt hx12.le
  -- Pointwise quadratic bound for `t > 0`:
  -- `e^{-t} t^x ≤ (s / 2) e^{-t} t^{x - 1/2} + (1 / (2 s)) e^{-t} t^{x + 1/2}`
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      Real.exp (-t) * t ^ ((x + 1) - 1) ≤
        (s / 2) * (Real.exp (-t) * t ^ ((x + 1 / 2) - 1)) +
        (1 / (2 * s)) * (Real.exp (-t) * t ^ ((x + 3 / 2) - 1)) := by
    intro t ht
    simp only [Set.mem_Ioi] at ht
    have hpow_mul : t ^ ((x + 1 / 2) - 1) * t ^ ((x + 3 / 2) - 1) = (t ^ ((x + 1) - 1)) ^ 2 := by
      rw [← Real.rpow_add ht, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      congr 1
      push_cast
      ring
    have hsq : 0 ≤ (Real.sqrt (s * t ^ ((x + 1 / 2) - 1)) -
        Real.sqrt (s⁻¹ * t ^ ((x + 3 / 2) - 1))) ^ 2 := sq_nonneg _
    have h1_nn : 0 ≤ s * t ^ ((x + 1 / 2) - 1) := by positivity
    have h2_nn : 0 ≤ s⁻¹ * t ^ ((x + 3 / 2) - 1) := by positivity
    have hprod_sqrt :
        Real.sqrt (s * t ^ ((x + 1 / 2) - 1)) * Real.sqrt (s⁻¹ * t ^ ((x + 3 / 2) - 1)) =
          t ^ ((x + 1) - 1) := by
      rw [← Real.sqrt_mul h1_nn]
      have hmid : (s * t ^ ((x + 1 / 2) - 1)) * (s⁻¹ * t ^ ((x + 3 / 2) - 1)) =
          (t ^ ((x + 1) - 1)) ^ 2 := by
        calc
          (s * t ^ ((x + 1 / 2) - 1)) * (s⁻¹ * t ^ ((x + 3 / 2) - 1))
              = (s * s⁻¹) * (t ^ ((x + 1 / 2) - 1) * t ^ ((x + 3 / 2) - 1)) := by ring
          _ = 1 * (t ^ ((x + 1) - 1)) ^ 2 := by rw [mul_inv_cancel₀ hs_pos.ne', hpow_mul]
          _ = (t ^ ((x + 1) - 1)) ^ 2 := one_mul _
      rw [hmid, Real.sqrt_sq (Real.rpow_nonneg ht.le _)]
    have hamgm : 2 * t ^ ((x + 1) - 1) ≤
        s * t ^ ((x + 1 / 2) - 1) + s⁻¹ * t ^ ((x + 3 / 2) - 1) := by
      have hexp := hsq
      rw [sub_sq, Real.sq_sqrt h1_nn, Real.sq_sqrt h2_nn, mul_assoc, hprod_sqrt] at hexp
      linarith
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hmul := mul_le_mul_of_nonneg_left hamgm (by positivity : 0 ≤ Real.exp (-t) / 2)
    have hlhs : Real.exp (-t) / 2 * (2 * t ^ ((x + 1) - 1)) = Real.exp (-t) * t ^ ((x + 1) - 1) := by
      ring
    have hrhs : Real.exp (-t) / 2 * (s * t ^ ((x + 1 / 2) - 1) + s⁻¹ * t ^ ((x + 3 / 2) - 1)) =
        (s / 2) * (Real.exp (-t) * t ^ ((x + 1 / 2) - 1)) +
        (1 / (2 * s)) * (Real.exp (-t) * t ^ ((x + 3 / 2) - 1)) := by
      field_simp [hs_pos.ne']
    linarith
  have hint_rhs : IntegrableOn
      (fun t : ℝ => (s / 2) * (Real.exp (-t) * t ^ ((x + 1 / 2) - 1)) +
        (1 / (2 * s)) * (Real.exp (-t) * t ^ ((x + 3 / 2) - 1))) (Set.Ioi 0) volume :=
    (hint12.const_mul (s / 2)).add (hint32.const_mul (1 / (2 * s)))
  have hint_le : Real.Gamma (x + 1) ≤
      (s / 2) * Real.Gamma (x + 1 / 2) + (1 / (2 * s)) * Real.Gamma (x + 3 / 2) := by
    rw [hG1, hG12, hG32, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint12.const_mul _) (hint32.const_mul _)]
    exact setIntegral_mono_on hint1 hint_rhs measurableSet_Ioi hpt
  have hG1_rec : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hx.ne'
  have hG32_rec : Real.Gamma (x + 3 / 2) = (x + 1 / 2) * Real.Gamma (x + 1 / 2) := by
    have hsplit : x + 3 / 2 = (x + 1 / 2) + 1 := by ring
    rw [hsplit, Real.Gamma_add_one hx12.ne']
  rw [hG1_rec, hG32_rec] at hint_le
  have hrhs_simp : (s / 2) * Real.Gamma (x + 1 / 2) +
      (1 / (2 * s)) * ((x + 1 / 2) * Real.Gamma (x + 1 / 2)) = s * Real.Gamma (x + 1 / 2) := by
    rw [← hs_sq]
    field_simp [hs_pos.ne']
    ring
  rw [hrhs_simp] at hint_le
  rw [div_le_div_iff₀ hG12_pos hx]
  linarith

end ReflectionAndGammaBound

section RealRayDecay

/-- On the real half-line `R > 1`, `riemannZeta (R : ℂ)` is real and strictly `≥ 1`, and for
`R ≥ 2` it satisfies `(riemannZeta (R : ℂ)).re ≤ 2`. -/
theorem riemannZeta_real_bounds {R : ℝ} (hR : 1 < R) :
    (riemannZeta (R : ℂ)).im = 0 ∧ 1 ≤ (riemannZeta (R : ℂ)).re ∧
      (2 ≤ R → (riemannZeta (R : ℂ)).re ≤ 2) := by
  have hre : 1 < (R : ℂ).re := by simpa using hR
  have hsum_c : Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ (R : ℂ)) := by
    have h0 : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ (R : ℂ)) :=
      Complex.summable_one_div_nat_cpow.mpr hre
    exact (h0.comp_injective fun _ _ h => Nat.succ.inj h).congr fun n => by simp
  have hterm_eq : ∀ n : ℕ,
      (1 : ℂ) / ((n : ℂ) + 1) ^ (R : ℂ) = (((1 : ℝ) / ((n : ℝ) + 1) ^ R : ℝ) : ℂ) := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow hpos.le]
    push_cast
    rfl
  have hsum_r : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ R) := by
    have h0 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ R) :=
      Real.summable_one_div_nat_rpow.mpr hR
    exact (h0.comp_injective fun _ _ h => Nat.succ.inj h).congr fun n => by simp
  have hzeta_eq : riemannZeta (R : ℂ) = ((∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ R : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre, Complex.ofReal_tsum]
    exact tsum_congr hterm_eq
  rw [hzeta_eq]
  refine ⟨Complex.ofReal_im _, ?_, ?_⟩
  · rw [Complex.ofReal_re, hsum_r.tsum_eq_zero_add]
    have h0 : (1 : ℝ) / ((0 : ℝ) + 1) ^ R = 1 := by simp
    have htail_nn : 0 ≤ ∑' n : ℕ, (1 : ℝ) / ((↑(n + 1) : ℝ) + 1) ^ R :=
      tsum_nonneg fun n => by positivity
    linarith
  · intro hR2
    rw [Complex.ofReal_re]
    have hsum2 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ (2 : ℝ)) := by
      have h0 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (2 : ℝ)) :=
        Real.summable_one_div_nat_rpow.mpr (by norm_num)
      exact (h0.comp_injective fun _ _ h => Nat.succ.inj h).congr fun n => by simp
    have hle_sum : (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ R) ≤
        ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ (2 : ℝ) := by
      refine hsum_r.tsum_le_tsum (fun n => ?_) hsum2
      have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_le hge1 hR2)
    have hval2_le : (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ (2 : ℝ)) ≤ 2 := by
      rw [hsum2.tsum_eq_zero_add]
      have h0 : (1 : ℝ) / ((0 : ℝ) + 1) ^ (2 : ℝ) = 1 := by simp
      rw [h0]
      suffices htail : (∑' n : ℕ, (1 : ℝ) / ((↑(n + 1) : ℝ) + 1) ^ (2 : ℝ)) ≤ 1 by linarith
      have hsum_t : Summable (fun n : ℕ => (1 : ℝ) / ((↑(n + 1) : ℝ) + 1) ^ (2 : ℝ)) :=
        (summable_nat_add_iff 1).mpr hsum2
      refine le_of_tendsto hsum_t.hasSum.tendsto_sum_nat (Eventually.of_forall fun N => ?_)
      have htele : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) =
          1 - 1 / ((N : ℝ) + 1) := by
        intro M
        induction M with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast
          ring
      have hpt : ∀ n : ℕ, (1 : ℝ) / ((↑(n + 1) : ℝ) + 1) ^ (2 : ℝ) ≤
          (1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
        intro n
        have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hcast : ((↑(n + 1) : ℝ) + 1) ^ (2 : ℝ) = ((n : ℝ) + 2) ^ 2 := by
          rw [Real.rpow_two]; push_cast; ring
        rw [hcast]
        have hdiff : (1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) =
            1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
          field_simp [h1.ne', h2.ne']
          ring
        rw [hdiff]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      calc
        ∑ n ∈ Finset.range N, (1 : ℝ) / ((↑(n + 1) : ℝ) + 1) ^ (2 : ℝ)
            ≤ ∑ n ∈ Finset.range N, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) :=
              Finset.sum_le_sum fun n _ => hpt n
        _ = 1 - 1 / ((N : ℝ) + 1) := htele N
        _ ≤ 1 := by linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]
    linarith

/-- Exact real-ray formula for `modularTheta (R : ℂ)` when `R > 1`. -/
theorem modularTheta_ofReal_eq {R : ℝ} (hR : 1 < R) :
    modularTheta (R : ℂ) =
      (((R - 1) / (R + 1) * Real.sqrt Real.pi *
        (Real.Gamma (R / 2) / Real.Gamma ((R + 1) / 2)) *
        ((riemannZeta (R : ℂ)).re / (riemannZeta ((R + 1 : ℝ) : ℂ)).re) : ℝ) : ℂ) := by
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hR1 : (R : ℂ) ≠ 1 := by
    intro h; have := Complex.ofReal_injective h; linarith
  have hRm1 : (R : ℂ) ≠ -1 := by
    intro h
    have := Complex.ofReal_injective (by simpa using h : (R : ℂ) = ((-1 : ℝ) : ℂ))
    linarith
  have h1R0 : (1 : ℂ) + (R : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hR1_eq : (1 : ℂ) + (R : ℂ) = ((R + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [modularTheta_eq_blaschke_mul_completedRatio hR0 hR1 hRm1, hR1_eq]
  -- Express `completedRiemannZeta (t : ℂ)` as `((π^{-t/2} * Γ(t/2) * (ζ t).re : ℝ) : ℂ)` for `t > 1`:
  have hcomp_real : ∀ t : ℝ, 1 < t →
      completedRiemannZeta (t : ℂ) =
        ((Real.pi ^ (-t / 2) * Real.Gamma (t / 2) * (riemannZeta (t : ℂ)).re : ℝ) : ℂ) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hΓℝ_ne : (t : ℂ).Gammaℝ ≠ 0 := by
      rw [Complex.Gammaℝ_def]
      refine mul_ne_zero ?_ ?_
      · rw [Ne, Complex.cpow_eq_zero_iff]
        intro h; exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp h.1)
      · exact Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hΛ : completedRiemannZeta (t : ℂ) = (t : ℂ).Gammaℝ * riemannZeta (t : ℂ) := by
      rw [riemannZeta_def_of_ne_zero ht0, mul_div_cancel₀ _ hΓℝ_ne]
    have hζ_eq : riemannZeta (t : ℂ) = (((riemannZeta (t : ℂ)).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simp [(riemannZeta_real_bounds ht).1]
    have hcpow : (Real.pi : ℂ) ^ (-(t : ℂ) / 2) = ((Real.pi ^ (-t / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow Real.pi_pos.le]
      push_cast
      rfl
    have hgam : Complex.Gamma ((t : ℂ) / 2) = ((Real.Gamma (t / 2) : ℝ) : ℂ) := by
      rw [← Complex.Gamma_ofReal]
      push_cast
      rfl
    rw [hΛ, Complex.Gammaℝ_def, hcpow, hgam, hζ_eq]
    push_cast
    ring
  rw [hcomp_real R hR, hcomp_real (R + 1) (by linarith)]
  have hpi_ratio : Real.pi ^ (-R / 2) / Real.pi ^ (-(R + 1) / 2) = Real.sqrt Real.pi := by
    rw [← Real.rpow_sub Real.pi_pos, show -R / 2 - -(R + 1) / 2 = (1 / 2 : ℝ) by ring,
      Real.sqrt_eq_rpow]
  have hG1_ne : Real.Gamma ((R + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hζ1_ne : (riemannZeta ((R + 1 : ℝ) : ℂ)).re ≠ 0 := by
    linarith [(riemannZeta_real_bounds (by linarith : 1 < R + 1)).2.1]
  have hpi_ne : Real.pi ^ (-(R + 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hRp1_ne : R + 1 ≠ 0 := by linarith
  have hreal_id :
      ((R - 1) / (R + 1)) *
        ((Real.pi ^ (-R / 2) * Real.Gamma (R / 2) * (riemannZeta (R : ℂ)).re) /
          (Real.pi ^ (-(R + 1) / 2) * Real.Gamma ((R + 1) / 2) * (riemannZeta ((R + 1 : ℝ) : ℂ)).re)) =
      (R - 1) / (R + 1) * Real.sqrt Real.pi *
        (Real.Gamma (R / 2) / Real.Gamma ((R + 1) / 2)) *
        ((riemannZeta (R : ℂ)).re / (riemannZeta ((R + 1 : ℝ) : ℂ)).re) := by
    rw [← hpi_ratio]
    field_simp [hRp1_ne, hpi_ne, hG1_ne, hζ1_ne]
  have hcast_eq := congrArg (fun r : ℝ => (r : ℂ)) hreal_id
  simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_one] using hcast_eq

/-- On the real ray `R > 1`, `modularTheta (R : ℂ)` is real and strictly positive. -/
theorem modularTheta_real_pos {R : ℝ} (hR : 1 < R) :
    (modularTheta (R : ℂ)).im = 0 ∧ 0 < (modularTheta (R : ℂ)).re := by
  rw [modularTheta_ofReal_eq hR]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  have h1 : 0 < (R - 1) / (R + 1) := by positivity
  have h2 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h3 : 0 < Real.Gamma (R / 2) / Real.Gamma ((R + 1) / 2) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  have h4 : 0 < (riemannZeta (R : ℂ)).re / (riemannZeta ((R + 1 : ℝ) : ℂ)).re :=
    div_pos (by linarith [(riemannZeta_real_bounds hR).2.1])
      (by linarith [(riemannZeta_real_bounds (by linarith : 1 < R + 1)).2.1])
  positivity

/-- **Explicit `O(R^{-1/2})` Real-Ray Decay Bound (`ModularEndpoint`, Lemma 2.1):**
For every real `R ≥ 4`, `‖modularTheta (R : ℂ)‖ ≤ 4 * Real.sqrt Real.pi / Real.sqrt R`. -/
theorem norm_modularTheta_real_le {R : ℝ} (hR : 4 ≤ R) :
    ‖modularTheta (R : ℂ)‖ ≤ 4 * Real.sqrt Real.pi / Real.sqrt R := by
  have hR1 : 1 < R := by linarith
  have hpos := (modularTheta_real_pos hR1).2
  rw [modularTheta_ofReal_eq hR1, Complex.norm_real, Real.norm_eq_abs]
  have hval_pos : 0 < (R - 1) / (R + 1) * Real.sqrt Real.pi *
      (Real.Gamma (R / 2) / Real.Gamma ((R + 1) / 2)) *
      ((riemannZeta (R : ℂ)).re / (riemannZeta ((R + 1 : ℝ) : ℂ)).re) := by
    simpa [modularTheta_ofReal_eq hR1] using hpos
  rw [abs_of_pos hval_pos]
  have hfac1 : (R - 1) / (R + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hfac_zeta : (riemannZeta (R : ℂ)).re / (riemannZeta ((R + 1 : ℝ) : ℂ)).re ≤ 2 := by
    have hnum : (riemannZeta (R : ℂ)).re ≤ 2 := (riemannZeta_real_bounds hR1).2.2 (by linarith)
    have hden : 1 ≤ (riemannZeta ((R + 1 : ℝ) : ℂ)).re :=
      (riemannZeta_real_bounds (by linarith : 1 < R + 1)).2.1
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hfac_gamma : Real.Gamma (R / 2) / Real.Gamma ((R + 1) / 2) ≤ 2 / Real.sqrt R := by
    have hsplit : (R + 1) / 2 = R / 2 + 1 / 2 := by ring
    rw [hsplit]
    have hga := real_gamma_ratio_le (x := R / 2) (by linarith)
    have hsqrt_le : Real.sqrt (R / 2 + 1 / 2) ≤ Real.sqrt R :=
      Real.sqrt_le_sqrt (by linarith)
    have hR_sqrt : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt (by linarith)
    calc
      Real.Gamma (R / 2) / Real.Gamma (R / 2 + 1 / 2)
          ≤ Real.sqrt (R / 2 + 1 / 2) / (R / 2) := hga
      _ ≤ Real.sqrt R / (R / 2) := div_le_div_of_nonneg_right hsqrt_le (by linarith)
      _ = 2 / Real.sqrt R := by
            have hsr : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
            field_simp [hsr]
            linarith [hR_sqrt]
  have hpi_nn : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
  have hgam_nn : 0 ≤ Real.Gamma (R / 2) / Real.Gamma ((R + 1) / 2) :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos (by linarith)).le
  have hζ_nn : 0 ≤ (riemannZeta (R : ℂ)).re / (riemannZeta ((R + 1 : ℝ) : ℂ)).re :=
    div_nonneg (by linarith [(riemannZeta_real_bounds hR1).2.1])
      (by linarith [(riemannZeta_real_bounds (by linarith : 1 < R + 1)).2.1])
  calc
    (R - 1) / (R + 1) * Real.sqrt Real.pi *
        (Real.Gamma (R / 2) / Real.Gamma ((R + 1) / 2)) *
        ((riemannZeta (R : ℂ)).re / (riemannZeta ((R + 1 : ℝ) : ℂ)).re)
        ≤ 1 * Real.sqrt Real.pi * (2 / Real.sqrt R) * 2 := by
          gcongr
    _ = 4 * Real.sqrt Real.pi / Real.sqrt R := by ring

/-- **Real-Ray Decay of the Modular Scattering Function (`ModularEndpoint`, Lemma 2.1):**
`modularTheta (R : ℂ) → 0` as `R → +∞`. -/
theorem modularTheta_tendsto_zero_real_ray :
    Tendsto (fun R : ℝ => modularTheta (R : ℂ)) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt : Tendsto Real.sqrt atTop atTop :=
    tendsto_atTop_atTop.mpr fun M => ⟨(max M 0) ^ 2, fun R hR =>
      le_trans (le_max_left M 0) ((Real.le_sqrt (le_max_right M 0) (by nlinarith [sq_nonneg (max M 0)])).mpr hR)⟩
  have hinv : Tendsto (fun R : ℝ => 4 * Real.sqrt Real.pi / Real.sqrt R) atTop (nhds 0) := by
    have h0 : Tendsto (fun R : ℝ => (Real.sqrt R)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hsqrt
    simpa [div_eq_mul_inv] using h0.const_mul (4 * Real.sqrt Real.pi)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hinv
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with R hR
  exact norm_modularTheta_real_le hR

end RealRayDecay

section BoundaryUnitaryOperator

/-- Boundary value function `η ↦ modularTheta (η * I)` on `ℝ`. -/
noncomputable def boundaryTheta (η : ℝ) : ℂ :=
  modularTheta ((η : ℂ) * Complex.I)

lemma continuous_boundaryTheta : Continuous boundaryTheta := by
  rw [continuous_iff_continuousAt]
  intro η
  have hre : 0 ≤ ((η : ℂ) * Complex.I).re := by simp
  have hdiff : DifferentiableAt ℂ modularTheta ((η : ℂ) * Complex.I) :=
    differentiableAt_modularTheta_of_re_nonneg hre
  exact hdiff.continuousAt.comp (Complex.continuous_ofReal.mul continuous_const).continuousAt

lemma norm_boundaryTheta (η : ℝ) : ‖boundaryTheta η‖ = 1 :=
  norm_modularTheta_on_imag_axis η

/-- Concrete boundary multiplication operator `M_Θ f (η) = Θ(i η) f(η)` on `Lp ℂ 2 volume`,
proved to be an exact unitary equivalence (`LinearIsometryEquiv`). -/
noncomputable def scatteringBoundaryUnitary :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) := by
  have hmul_mem : ∀ (g : ℝ → ℂ), Continuous g → (∀ η, ‖g η‖ = 1) →
      ∀ f : Lp ℂ 2 (volume : Measure ℝ), MemLp (fun η => g η * (f : ℝ → ℂ) η) 2 volume := by
    intro g hg hgn f
    have hf : MemLp (f : ℝ → ℂ) 2 volume := Lp.memLp f
    refine hf.mono' (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards with η
    rw [norm_mul, hgn η, one_mul]
  have hmul_norm : ∀ (g : ℝ → ℂ) (hg : Continuous g) (hgn : ∀ η, ‖g η‖ = 1)
      (f : Lp ℂ 2 (volume : Measure ℝ)),
      ‖(hmul_mem g hg hgn f).toLp (fun η => g η * (f : ℝ → ℂ) η)‖ = ‖f‖ := by
    intro g hg hgn f
    have hsq : ∀ F : Lp ℂ 2 (volume : Measure ℝ), ‖F‖ ^ 2 = ∫ η : ℝ, ‖(F : ℝ → ℂ) η‖ ^ 2 := by
      intro F
      have hre : ‖F‖ ^ 2 = (inner ℂ F F).re := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
      rw [hre, L2.inner_def, ← Complex.reCLM_apply,
        ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner F F)]
      congr 1 with η
      change (inner ℂ ((F : ℝ → ℂ) η) ((F : ℝ → ℂ) η)).re = ‖(F : ℝ → ℂ) η‖ ^ 2
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
    have heq : ‖(hmul_mem g hg hgn f).toLp (fun η => g η * (f : ℝ → ℂ) η)‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [hsq, hsq]
      refine integral_congr_ae ?_
      filter_upwards [(hmul_mem g hg hgn f).coeFn_toLp] with η hη
      rw [hη, norm_mul, hgn η, one_mul]
    nlinarith [norm_nonneg ((hmul_mem g hg hgn f).toLp (fun η => g η * (f : ℝ → ℂ) η)), norm_nonneg f]
  have hconj_cont : Continuous (fun η : ℝ => (starRingEnd ℂ) (boundaryTheta η)) :=
    Complex.continuous_conj.comp continuous_boundaryTheta
  have hconj_norm : ∀ η : ℝ, ‖(starRingEnd ℂ) (boundaryTheta η)‖ = 1 := fun η => by
    rw [Complex.norm_conj]; exact norm_boundaryTheta η
  exact LinearIsometryEquiv.mk
    { toFun := fun f => (hmul_mem boundaryTheta continuous_boundaryTheta norm_boundaryTheta f).toLp _
      invFun := fun f => (hmul_mem (fun η => (starRingEnd ℂ) (boundaryTheta η)) hconj_cont hconj_norm f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(hmul_mem _ continuous_boundaryTheta norm_boundaryTheta (f + g)).coeFn_toLp,
          (hmul_mem _ continuous_boundaryTheta norm_boundaryTheta f).coeFn_toLp,
          (hmul_mem _ continuous_boundaryTheta norm_boundaryTheta g).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add
            ((hmul_mem _ continuous_boundaryTheta norm_boundaryTheta f).toLp _)
            ((hmul_mem _ continuous_boundaryTheta norm_boundaryTheta g).toLp _)] with η h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(hmul_mem _ continuous_boundaryTheta norm_boundaryTheta (c • f)).coeFn_toLp,
          (hmul_mem _ continuous_boundaryTheta norm_boundaryTheta f).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((hmul_mem _ continuous_boundaryTheta norm_boundaryTheta f).toLp _)] with η h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring
      left_inv := fun f => by
        apply Lp.ext
        let Mf := (hmul_mem _ continuous_boundaryTheta norm_boundaryTheta f).toLp _
        filter_upwards [(hmul_mem _ hconj_cont hconj_norm Mf).coeFn_toLp,
          (hmul_mem _ continuous_boundaryTheta norm_boundaryTheta f).coeFn_toLp] with η h1 h2
        rw [h1, h2, ← mul_assoc]
        have hunit : (starRingEnd ℂ) (boundaryTheta η) * boundaryTheta η = 1 := by
          rw [mul_comm, Complex.mul_conj]
          have hnorm : Complex.normSq (boundaryTheta η) = 1 := by
            rw [Complex.normSq_eq_norm_sq, norm_boundaryTheta η, one_pow]
          rw [hnorm, Complex.ofReal_one]
        rw [hunit, one_mul]
      right_inv := fun f => by
        apply Lp.ext
        let Mf := (hmul_mem _ hconj_cont hconj_norm f).toLp _
        filter_upwards [(hmul_mem _ continuous_boundaryTheta norm_boundaryTheta Mf).coeFn_toLp,
          (hmul_mem _ hconj_cont hconj_norm f).coeFn_toLp] with η h1 h2
        rw [h1, h2, ← mul_assoc]
        have hunit : boundaryTheta η * (starRingEnd ℂ) (boundaryTheta η) = 1 := by
          rw [Complex.mul_conj]
          have hnorm : Complex.normSq (boundaryTheta η) = 1 := by
            rw [Complex.normSq_eq_norm_sq, norm_boundaryTheta η, one_pow]
          rw [hnorm, Complex.ofReal_one]
        rw [hunit, one_mul] }
    (fun f => hmul_norm boundaryTheta continuous_boundaryTheta norm_boundaryTheta f)

end BoundaryUnitaryOperator

#print axioms modularTheta_neg_mul
#print axioms real_gamma_ratio_le
#print axioms riemannZeta_real_bounds
#print axioms modularTheta_real_pos
#print axioms norm_modularTheta_real_le
#print axioms modularTheta_tendsto_zero_real_ray
#print axioms scatteringBoundaryUnitary

end ModularEndpoint.ScatteringInnerProperties
