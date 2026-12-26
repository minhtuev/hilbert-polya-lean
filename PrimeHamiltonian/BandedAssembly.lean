import PrimeHamiltonian.LimitOperator
import PrimeHamiltonian.SiteConfinement
import ModularEndpoint.EssentialWall
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Riemann–von Mangoldt Diagonal, Bandwidth-4 Compactness & Mixing Persistence (`PrimeHamiltonian`, §§4–5, 8)

This module formalizes three core operator-theoretic results from Sections 1, 5, and 8 of
*A Banded Prime-Form Hilbert–Pólya Operator as a Spectral Corollary of the Riemann Hypothesis*:

1. **Riemann–von Mangoldt Diagonal `d_j` & Fail-Safe Tail (Theorem 1.1 & Prop. 5.1):**
   For `rvmFn t := (t / (2π)) * log (t / (2π e))`:
   - `StrictMonoOn rvmFn (Set.Ici (2π e))` with `rvmFn (2π e) = 0`;
   - For every `j ≥ 1`, there exists a **unique** `d > 2π e` solving `rvmFn d = j`;
   - For every `j ≥ 3`, the unique solution obeys the explicit lower bound `2π j / log j ≤ d`
     (used in Prop. 5.1 to prove trace-norm convergence on the fail-safe branch).
2. **Infinite-Dimensional Bandwidth-4 Compactness Criterion on `ℓ²(ℕ, ℂ)` (Prop. 5.6 final step):**
   On `HalfLine := lp (fun _ : ℕ => ℂ) 2`, if a bounded operator `C : HalfLine →L[ℂ] HalfLine`
   has bandwidth `≤ 4` (`4 < |i - j| → ⟪e_i, C e_j⟫ = 0`) and decaying column norms
   `‖C e_j‖ → 0`, then for every `m` with `∀ j ≥ m, ‖C e_j‖ ≤ ε` (`ε ≥ 0`), the tail operator
   norm obeys `‖C - C * coordProj m‖ ≤ 3 * ε`. Consequently `C * coordProj m → C` in operator
   norm, so `C` lies in the operator-norm closure of continuous finite-rank operators (compact).
3. **Persistence of Non-Diagonal Cut Mixing (`‖(I - P_j) E_j P_j‖_HS² ≥ 1 / 8`, Thm. 1.1 & §8.1):**
   If finite-matrix projections `E_n` converge entrywise/in Hilbert–Schmidt norm to a limit `E`
   while maintaining squared cut leakage `≥ 1 / 8`, then the limit `E` retains squared cut
   leakage `≥ 1 / 8` and therefore cannot commute with the coordinate projection `P_j`
   (`P_j` does not reduce `E`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology
open scoped BigOperators InnerProductSpace ENNReal
open PrimeHamiltonian.LimitOperator
open ModularEndpoint.Sylvester
open ModularEndpoint.EssentialWall

namespace PrimeHamiltonian.BandedAssembly

section RiemannVonMangoldtDiagonal

/-- Smooth Riemann–von Mangoldt counting function `Ψ₀(t) = (t / (2π)) log (t / (2π e))`. -/
noncomputable def rvmFn (t : ℝ) : ℝ :=
  (t / (2 * Real.pi)) * Real.log (t / (2 * Real.pi * Real.exp 1))

lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

lemma two_pi_e_pos : (0 : ℝ) < 2 * Real.pi * Real.exp 1 := by positivity

lemma rvmFn_base : rvmFn (2 * Real.pi * Real.exp 1) = 0 := by
  unfold rvmFn
  rw [div_self two_pi_e_pos.ne', Real.log_one, mul_zero]

/-- Exact derivative `rvmFn' t = (1 / (2π)) log (t / (2π))` for `t > 0`. -/
lemma hasDerivAt_rvmFn {t : ℝ} (ht : 0 < t) :
    HasDerivAt rvmFn ((1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi))) t := by
  have h2pi : (2 * Real.pi) ≠ 0 := two_pi_pos.ne'
  have h2pie : (2 * Real.pi * Real.exp 1) ≠ 0 := two_pi_e_pos.ne'
  have h1 : HasDerivAt (fun s : ℝ => s / (2 * Real.pi)) (1 / (2 * Real.pi)) t := by
    simpa using (hasDerivAt_id t).div_const (2 * Real.pi)
  have h2 : HasDerivAt (fun s : ℝ => s / (2 * Real.pi * Real.exp 1))
      (1 / (2 * Real.pi * Real.exp 1)) t := by
    simpa using (hasDerivAt_id t).div_const (2 * Real.pi * Real.exp 1)
  have hdiv_ne : t / (2 * Real.pi * Real.exp 1) ≠ 0 := div_ne_zero ht.ne' h2pie
  have hlog : HasDerivAt (fun s : ℝ => Real.log (s / (2 * Real.pi * Real.exp 1)))
      ((1 / (2 * Real.pi * Real.exp 1)) / (t / (2 * Real.pi * Real.exp 1))) t :=
    h2.log hdiv_ne
  have hprod := h1.mul hlog
  refine hprod.congr_deriv ?_
  have hlog_eq : Real.log (t / (2 * Real.pi * Real.exp 1)) = Real.log (t / (2 * Real.pi)) - 1 := by
    have hsplit : t / (2 * Real.pi * Real.exp 1) = (t / (2 * Real.pi)) / Real.exp 1 := by
      field_simp [h2pi, (Real.exp_pos 1).ne']
    rw [hsplit, Real.log_div (div_ne_zero ht.ne' h2pi) (Real.exp_pos 1).ne', Real.log_exp]
  rw [hlog_eq]
  field_simp [ht.ne', h2pi, (Real.exp_pos 1).ne']
  ring

/-- `rvmFn` is strictly increasing on `[2π e, ∞)`. -/
theorem rvmFn_strictMonoOn : StrictMonoOn rvmFn (Set.Ici (2 * Real.pi * Real.exp 1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
  · intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le two_pi_e_pos ht
    exact (hasDerivAt_rvmFn ht_pos).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := lt_trans two_pi_e_pos ht
    rw [(hasDerivAt_rvmFn ht_pos).deriv]
    have hgt1 : 1 < t / (2 * Real.pi) := by
      rw [one_lt_div two_pi_pos]
      have ht' : 2 * Real.pi * Real.exp 1 < t := ht
      have he : (1 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
        linarith
      nlinarith [two_pi_pos]
    exact mul_pos (one_div_pos.mpr two_pi_pos) (Real.log_pos hgt1)

/--
**Existence & Uniqueness of the Riemann–von Mangoldt Diagonal `d_j` (`PrimeHamiltonian`, Thm. 1.1):**
For every positive integer `j ≥ 1`, there exists a unique `d > 2π e` satisfying
`(d / (2π)) * log (d / (2π e)) = j`.
-/
theorem existsUnique_rvmDiag {j : ℕ} (hj : 1 ≤ j) :
    ∃! d : ℝ, 2 * Real.pi * Real.exp 1 < d ∧ rvmFn d = (j : ℝ) := by
  set a : ℝ := 2 * Real.pi * Real.exp 1
  set b : ℝ := a * Real.exp (j : ℝ)
  have ha_pos : 0 < a := two_pi_e_pos
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hab : a ≤ b := by
    have he : (1 : ℝ) ≤ Real.exp (j : ℝ) := Real.one_le_exp hj_pos.le
    nlinarith
  have hcont : ContinuousOn rvmFn (Set.Icc a b) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    exact (hasDerivAt_rvmFn ht_pos).continuousAt.continuousWithinAt
  have hfa : rvmFn a = 0 := rvmFn_base
  have hfb_ge : (j : ℝ) ≤ rvmFn b := by
    unfold rvmFn
    have hdiv1 : b / (2 * Real.pi) = Real.exp 1 * Real.exp (j : ℝ) := by
      dsimp [b, a]
      field_simp [two_pi_pos.ne']
    have hdiv2 : b / (2 * Real.pi * Real.exp 1) = Real.exp (j : ℝ) := by
      dsimp [b, a]
      field_simp [two_pi_e_pos.ne']
    rw [hdiv1, hdiv2, Real.log_exp]
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hej : (1 : ℝ) ≤ Real.exp (j : ℝ) := Real.one_le_exp hj_pos.le
    have hprod : (1 : ℝ) ≤ Real.exp 1 * Real.exp (j : ℝ) := by nlinarith
    nlinarith
  have hmem : (j : ℝ) ∈ Set.Icc (rvmFn a) (rvmFn b) := ⟨by linarith, hfb_ge⟩
  obtain ⟨d, hd_mem, hd_eq⟩ := intermediate_value_Icc hab hcont hmem
  have hd_gt : a < d := by
    rcases lt_or_eq_of_le hd_mem.1 with hlt | heq
    · exact hlt
    · exfalso; rw [← heq, hfa] at hd_eq; linarith
  refine ⟨d, ⟨hd_gt, hd_eq⟩, ?_⟩
  intro d' ⟨hd'_gt, hd'_eq⟩
  exact rvmFn_strictMonoOn.injOn hd'_gt.le hd_gt.le (hd'_eq.trans hd_eq.symm)

/--
**Fail-Safe Tail Asymptotic Lower Bound (`PrimeHamiltonian`, Prop. 5.1):**
For every integer `j ≥ 3`, the unique solution `d > 2π e` of `rvmFn d = j` satisfies
`2π j / log j ≤ d`.
-/
theorem rvmDiag_ge_two_pi_div_log {j : ℕ} (hj : 3 ≤ j) {d : ℝ}
    (hd_gt : 2 * Real.pi * Real.exp 1 < d) (hd_eq : rvmFn d = (j : ℝ)) :
    2 * Real.pi * (j : ℝ) / Real.log (j : ℝ) ≤ d := by
  set t : ℝ := 2 * Real.pi * (j : ℝ) / Real.log (j : ℝ)
  have hj_real : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hlog_pos : 0 < Real.log (j : ℝ) := Real.log_pos (by linarith)
  by_cases ht : t ≤ 2 * Real.pi * Real.exp 1
  · exact le_trans ht hd_gt.le
  · push Not at ht
    -- Show `rvmFn t < j = rvmFn d`, then apply `rvmFn_strictMonoOn`:
    have he_gt1 : (1 : ℝ) < Real.exp 1 * Real.log (j : ℝ) := by
      have he2 : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
        linarith
      -- `log 3 > 1` since `exp 1 < 3`:
      have hlog3 : (1 : ℝ) < Real.log (j : ℝ) := by
        rw [Real.lt_log_iff_exp_lt (by linarith)]
        have := Real.exp_one_lt_d9
        linarith
      nlinarith
    have hlt_j : rvmFn t < (j : ℝ) := by
      unfold rvmFn
      have h1 : t / (2 * Real.pi) = (j : ℝ) / Real.log (j : ℝ) := by
        dsimp [t]; field_simp [two_pi_pos.ne']
      have h2 : t / (2 * Real.pi * Real.exp 1) = (j : ℝ) / (Real.exp 1 * Real.log (j : ℝ)) := by
        dsimp [t]; field_simp [two_pi_pos.ne', (Real.exp_pos 1).ne', hlog_pos.ne']
      rw [h1, h2]
      have hfrac_lt : (j : ℝ) / (Real.exp 1 * Real.log (j : ℝ)) < (j : ℝ) := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      have hlog_lt : Real.log ((j : ℝ) / (Real.exp 1 * Real.log (j : ℝ))) < Real.log (j : ℝ) :=
        Real.log_lt_log (by positivity) hfrac_lt
      calc
        ((j : ℝ) / Real.log (j : ℝ)) * Real.log ((j : ℝ) / (Real.exp 1 * Real.log (j : ℝ)))
            < ((j : ℝ) / Real.log (j : ℝ)) * Real.log (j : ℝ) :=
              mul_lt_mul_of_pos_left hlog_lt (by positivity)
        _ = (j : ℝ) := div_mul_cancel₀ (j : ℝ) hlog_pos.ne'
    by_contra hnot
    push Not at hnot
    have hge : rvmFn d ≤ rvmFn t := rvmFn_strictMonoOn.monotoneOn hd_gt.le ht.le hnot.le
    linarith

end RiemannVonMangoldtDiagonal

section InfiniteBandwidthFourCompactness

/-- Coordinate projection `P_m` on `HalfLine = ℓ²(ℕ, ℂ)` onto the first `m` sites `0, ..., m - 1`. -/
noncomputable def coordProj (m : ℕ) : HalfLine →L[ℂ] HalfLine :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨fun k => if k < m then x k else 0, by
          have hx : Memℓp x 2 := lp.memℓp x
          change Memℓp (fun k => if k < m then x k else 0) 2
          have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
          rw [memℓp_gen_iff h2] at hx ⊢
          refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hx
          by_cases hk : k < m
          · simp [hk]
          · simp only [hk, ↓reduceIte, norm_zero]
            have : (2 : ENNReal).toReal ≠ 0 := by norm_num
            rw [Real.zero_rpow this]
            exact Real.rpow_nonneg (norm_nonneg _) _⟩
      map_add' := fun x y => by
        ext k
        change (if k < m then x k + y k else 0) =
          (if k < m then x k else 0) + (if k < m then y k else 0)
        split_ifs <;> simp
      map_smul' := fun c x => by
        ext k
        change (if k < m then c * x k else 0) = c * (if k < m then x k else 0)
        split_ifs <;> simp }
    1
    (fun x => by
      have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have h2eq : (2 : ENNReal).toReal = 2 := by norm_num
      rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2, one_mul]
      change (∑' k, ‖if k < m then x k else 0‖ ^ (2 : ENNReal).toReal) ^ (1 / (2 : ENNReal).toReal) ≤
        (∑' k, ‖x k‖ ^ (2 : ENNReal).toReal) ^ (1 / (2 : ENNReal).toReal)
      rw [h2eq]
      have hx : Summable (fun k => ‖x k‖ ^ (2 : ℝ)) := by
        have := (memℓp_gen_iff h2).mp (lp.memℓp x)
        rwa [h2eq] at this
      have hpx : Summable (fun k => ‖if k < m then x k else 0‖ ^ (2 : ℝ)) := by
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hx
        by_cases hk : k < m
        · simp [hk]
        · simp [hk]
      refine Real.rpow_le_rpow (tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) ?_ (by norm_num)
      exact hpx.tsum_le_tsum (fun k => by
        by_cases hk : k < m
        · simp [hk]
        · simp [hk]) hx)

@[simp]
lemma coordProj_apply (m : ℕ) (x : HalfLine) (k : ℕ) :
    coordProj m x k = if k < m then x k else 0 := rfl

/-- `coordProj m` is a continuous finite-rank operator on `HalfLine`. -/
lemma coordProj_isFiniteRank (m : ℕ) : IsFiniteRankCLM (coordProj m) := by
  unfold IsFiniteRankCLM
  let φ : LinearMap.range (coordProj m).toLinearMap →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun y i => y.1 i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ_inj : Function.Injective φ := by
    intro y₁ y₂ heq
    rcases y₁ with ⟨v₁, ⟨x₁, rfl⟩⟩
    rcases y₂ with ⟨v₂, ⟨x₂, rfl⟩⟩
    ext k
    by_cases hk : k < m
    · exact congrFun heq ⟨k, hk⟩
    · change coordProj m x₁ k = coordProj m x₂ k
      simp [hk]
  exact Module.Finite.of_injective φ hφ_inj

/-- Post-composing a finite-rank operator with any bounded operator `C` stays finite-rank. -/
lemma comp_coordProj_isFiniteRank (C : HalfLine →L[ℂ] HalfLine) (m : ℕ) :
    IsFiniteRankCLM (C * coordProj m) := by
  unfold IsFiniteRankCLM
  have : FiniteDimensional ℂ (LinearMap.range (coordProj m).toLinearMap) :=
    coordProj_isFiniteRank m
  let ψ : LinearMap.range (coordProj m).toLinearMap →ₗ[ℂ]
      LinearMap.range (C * coordProj m).toLinearMap :=
    { toFun := fun y =>
        ⟨C y.1, by
          rcases y.2 with ⟨x, hx⟩
          exact ⟨x, congrArg C hx⟩⟩
      map_add' := fun y₁ y₂ => by ext k; change C (y₁.1 + y₂.1) k = (C y₁.1 + C y₂.1) k; rw [map_add]
      map_smul' := fun c y => by ext k; change C (c • y.1) k = (c • C y.1) k; rw [map_smul] }
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨w, ⟨x, rfl⟩⟩
    exact ⟨⟨coordProj m x, ⟨x, rfl⟩⟩, rfl⟩
  exact Module.Finite.of_surjective ψ hψ_surj

/-- Finite coordinate truncations `coordProj N x` converge to `x` in `HalfLine = ℓ²(ℕ, ℂ)`. -/
lemma tendsto_coordProj (x : HalfLine) :
    Tendsto (fun N : ℕ => coordProj N x) atTop (nhds x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2eq : (2 : ENNReal).toReal = 2 := by norm_num
  have hx : Summable (fun k => ‖x k‖ ^ (2 : ℝ)) := by
    have := (memℓp_gen_iff h2).mp (lp.memℓp x)
    rwa [h2eq] at this
  have htail : Tendsto (fun N : ℕ => ∑' k : ℕ, if N ≤ k then ‖x k‖ ^ (2 : ℝ) else 0)
      atTop (nhds 0) := by
    have h := hx.hasSum.tendsto_sum_nat
    have hsub : Tendsto (fun N : ℕ => (∑' k : ℕ, ‖x k‖ ^ (2 : ℝ)) - ∑ k ∈ Finset.range N, ‖x k‖ ^ (2 : ℝ))
        atTop (nhds 0) := by
      have h0 := (tendsto_const_nhds (x := ∑' k : ℕ, ‖x k‖ ^ (2 : ℝ))).sub h
      rwa [sub_self] at h0
    refine hsub.congr fun N => ?_
    have hsplit : (∑' k : ℕ, ‖x k‖ ^ (2 : ℝ)) =
        (∑ k ∈ Finset.range N, ‖x k‖ ^ (2 : ℝ)) + ∑' k : ℕ, if N ≤ k then ‖x k‖ ^ (2 : ℝ) else 0 := by
      have h1 : HasSum (fun k => if k < N then ‖x k‖ ^ (2 : ℝ) else 0)
          (∑ k ∈ Finset.range N, ‖x k‖ ^ (2 : ℝ)) := by
        rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by split_ifs <;> positivity)]
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun M hM => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      have h2_summ : Summable (fun k => if N ≤ k then ‖x k‖ ^ (2 : ℝ) else 0) :=
        Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
          (fun k => by split_ifs <;> simp) hx
      have hadd := h1.add h2_summ.hasSum
      have hfun : (fun k => (if k < N then ‖x k‖ ^ (2 : ℝ) else 0) +
          (if N ≤ k then ‖x k‖ ^ (2 : ℝ) else 0)) = fun k => ‖x k‖ ^ (2 : ℝ) := by
        funext k
        by_cases hk : k < N
        · have : ¬ (N ≤ k) := by omega
          simp [hk, this]
        · have : N ≤ k := by omega
          simp [hk, this]
      rw [hfun] at hadd
      exact hadd.tsum_eq
    linarith
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htail) (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [dist_eq_norm, lp.norm_eq_tsum_rpow h2, h2eq]
  have hdiff_eq : (∑' k : ℕ, ‖(coordProj N x - x) k‖ ^ (2 : ℝ)) =
      ∑' k : ℕ, if N ≤ k then ‖x k‖ ^ (2 : ℝ) else 0 := by
    congr 1
    funext k
    change ‖coordProj N x k - x k‖ ^ (2 : ℝ) = _
    by_cases hk : k < N
    · have : ¬ (N ≤ k) := by omega
      simp [hk, this]
    · have : N ≤ k := by omega
      simp [hk, this]
  rw [hdiff_eq]
  have hlt_sq : (∑' k : ℕ, if N ≤ k then ‖x k‖ ^ (2 : ℝ) else 0) < ε ^ 2 := by
    have h := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k => by split_ifs <;> positivity)] at h
    exact h
  calc
    (∑' k : ℕ, if N ≤ k then ‖x k‖ ^ (2 : ℝ) else 0) ^ (1 / (2 : ℝ))
        < (ε ^ 2) ^ (1 / (2 : ℝ)) :=
          Real.rpow_lt_rpow (tsum_nonneg fun k => by split_ifs <;> positivity) hlt_sq (by norm_num)
    _ = ε := by
          rw [← Real.rpow_two, ← Real.rpow_mul hε.le]
          norm_num

/-- Finite expansion `coordProj N x = ∑ j ∈ Finset.range N, (x j) • stdBasis j`. -/
lemma coordProj_eq_finset_sum (N : ℕ) (x : HalfLine) :
    coordProj N x = ∑ j ∈ Finset.range N, (x j) • stdBasis j := by
  ext k
  have heval : (∑ j ∈ Finset.range N, (x j) • stdBasis j) k =
      ∑ j ∈ Finset.range N, ((x j) • stdBasis j) k := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      change (∑ j ∈ Finset.range m, x j • stdBasis j) k + (x m • stdBasis m) k = _
      rw [ih]
  rw [heval, coordProj_apply]
  by_cases hk : k < N
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp [stdBasis]
    · intro j _ hjk
      simp [stdBasis, Ne.symm hjk]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · simp only [hk, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have hne : j ≠ k := by
      have := Finset.mem_range.mp hj; omega
    simp [stdBasis, Ne.symm hne]

/-- Inner product with `stdBasis i` extracts the `i`-th coordinate of `u : HalfLine`. -/
lemma inner_stdBasis_eq_apply (i : ℕ) (u : HalfLine) :
    ⟪stdBasis i, u⟫_ℂ = u i := by
  rw [lp.inner_eq_tsum (𝕜 := ℂ)]
  rw [tsum_eq_single i]
  · simp [stdBasis, RCLike.inner_apply]
  · intro k hk
    simp [stdBasis, RCLike.inner_apply, hk]

/-- For any `i : ℕ` and `N : ℕ`, the set `{j < N | |i - j| ≤ 4}` has cardinality `≤ 9`. -/
lemma band4_nat_card_le_nine (i N : ℕ) :
    ((Finset.range N).filter (fun j : ℕ => Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ 4)).card ≤ 9 := by
  let f : ℕ → ℕ := fun j => j + 4 - i
  have hmaps : ∀ j ∈ (Finset.range N).filter (fun j : ℕ => Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ 4),
      f j ∈ Finset.range 9 := by
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    simp only [Finset.mem_range, f]
    omega
  have hinj : Set.InjOn f ((Finset.range N).filter (fun j : ℕ => Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ 4)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    simp only [f] at heq
    omega
  calc
    ((Finset.range N).filter (fun j : ℕ => Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ 4)).card
        ≤ (Finset.range 9).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = 9 := Finset.card_range 9

/--
**Infinite-Dimensional Bandwidth-4 Tail Operator-Norm Bound (`PrimeHamiltonian`, Prop. 5.6):**
If `C : HalfLine →L[ℂ] HalfLine` has bandwidth `≤ 4` (`4 < |i - j| → ⟪e_i, C e_j⟫ = 0`) and
column norms past `m` bounded by `ε ≥ 0` (`∀ j ≥ m, ‖C (stdBasis j)‖ ≤ ε`), then
`‖C - C * coordProj m‖ ≤ 3 * ε`.
-/
theorem bandwidth_four_tail_opNorm_le (C : HalfLine →L[ℂ] HalfLine)
    (hband : ∀ i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, C (stdBasis j)⟫_ℂ = 0)
    (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hcol : ∀ j : ℕ, m ≤ j → ‖C (stdBasis j)‖ ≤ ε) :
    ‖C - C * coordProj m‖ ≤ 3 * ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set w : HalfLine := v - coordProj m v
  have hCw : (C - C * coordProj m) v = C w := by
    change C v - C (coordProj m v) = C (v - coordProj m v)
    rw [map_sub]
  rw [hCw]
  have hw_zero : ∀ j : ℕ, j < m → w j = 0 := fun j hj => by
    change v j - coordProj m v j = 0
    simp [hj]
  have hw_norm_le : ‖w‖ ≤ ‖v‖ := by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have h2eq : (2 : ENNReal).toReal = 2 := by norm_num
    rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2, h2eq]
    have hv : Summable (fun k => ‖v k‖ ^ (2 : ℝ)) := by
      have := (memℓp_gen_iff h2).mp (lp.memℓp v)
      rwa [h2eq] at this
    have hw_s : Summable (fun k => ‖w k‖ ^ (2 : ℝ)) := by
      have := (memℓp_gen_iff h2).mp (lp.memℓp w)
      rwa [h2eq] at this
    refine Real.rpow_le_rpow (tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) ?_ (by norm_num)
    exact hw_s.tsum_le_tsum (fun k => by
      change ‖v k - coordProj m v k‖ ^ (2 : ℝ) ≤ ‖v k‖ ^ (2 : ℝ)
      by_cases hk : k < m
      · simp [hk]
      · simp [hk]) hv
  -- For each finite truncation `coordProj N w`, prove `‖C (coordProj N w)‖ ≤ 3 * ε * ‖w‖`:
  have hfin : ∀ N : ℕ, ‖C (coordProj N w)‖ ≤ 3 * ε * ‖w‖ := by
    intro N
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have h2eq : (2 : ENNReal).toReal = 2 := by norm_num
    have hC_sum : C (coordProj N w) = ∑ j ∈ Finset.range N, (w j) • C (stdBasis j) := by
      rw [coordProj_eq_finset_sum N w, map_sum]
      refine Finset.sum_congr rfl fun j _ => map_smul C (w j) (stdBasis j)
    have hcoord : ∀ i : ℕ, (C (coordProj N w)) i =
        ∑ j ∈ Finset.range N, (w j) * (C (stdBasis j) i) := by
      intro i
      rw [← inner_stdBasis_eq_apply i (C (coordProj N w)), hC_sum, inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, inner_stdBasis_eq_apply]
    have hcol_sq : ∀ j : ℕ, m ≤ j → (∑' i : ℕ, ‖C (stdBasis j) i‖ ^ 2) ≤ ε ^ 2 := by
      intro j hj
      have hsq : ‖C (stdBasis j)‖ ^ 2 = ∑' i : ℕ, ‖C (stdBasis j) i‖ ^ 2 := by
        rw [lp.norm_eq_tsum_rpow h2, h2eq]
        have hnn : 0 ≤ ∑' i : ℕ, ‖C (stdBasis j) i‖ ^ (2 : ℝ) :=
          tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
        norm_num
      rw [← hsq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hcol j hj) 2
    have hrow_sq : ∀ i : ℕ,
        ‖C (coordProj N w) i‖ ^ 2 ≤ 9 * ∑ j ∈ Finset.range N, ‖C (stdBasis j) i‖ ^ 2 * ‖w j‖ ^ 2 := by
      intro i
      rw [hcoord i]
      let S := (Finset.range N).filter (fun j : ℕ => Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ 4)
      have hsub_eq : ∑ j ∈ Finset.range N, w j * C (stdBasis j) i =
          ∑ j ∈ S, w j * C (stdBasis j) i := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjS => ?_
        have hgt : 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) := by
          simp only [S, Finset.mem_filter, not_and, not_le] at hjS
          exact hjS hj
        have hzero : C (stdBasis j) i = 0 := by
          rw [← inner_stdBasis_eq_apply i (C (stdBasis j))]
          exact hband i j hgt
        rw [hzero, mul_zero]
      rw [hsub_eq]
      have htri : ‖∑ j ∈ S, w j * C (stdBasis j) i‖ ≤ ∑ j ∈ S, 1 * (‖C (stdBasis j) i‖ * ‖w j‖) := by
        calc
          ‖∑ j ∈ S, w j * C (stdBasis j) i‖ ≤ ∑ j ∈ S, ‖w j * C (stdBasis j) i‖ := norm_sum_le S _
          _ = ∑ j ∈ S, 1 * (‖C (stdBasis j) i‖ * ‖w j‖) := by
            refine Finset.sum_congr rfl fun j _ => by rw [one_mul, norm_mul, mul_comm]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ))
        (fun j => ‖C (stdBasis j) i‖ * ‖w j‖)
      have hcard : (∑ _j ∈ S, (1 : ℝ) ^ 2) ≤ 9 := by
        simpa using (Nat.cast_le (α := ℝ)).mpr (band4_nat_card_le_nine i N)
      have hsub_le : ∑ j ∈ S, (‖C (stdBasis j) i‖ * ‖w j‖) ^ 2 ≤
          ∑ j ∈ Finset.range N, ‖C (stdBasis j) i‖ ^ 2 * ‖w j‖ ^ 2 := by
        calc
          ∑ j ∈ S, (‖C (stdBasis j) i‖ * ‖w j‖) ^ 2
              = ∑ j ∈ S, ‖C (stdBasis j) i‖ ^ 2 * ‖w j‖ ^ 2 :=
                Finset.sum_congr rfl fun j _ => mul_pow _ _ 2
          _ ≤ ∑ j ∈ Finset.range N, ‖C (stdBasis j) i‖ ^ 2 * ‖w j‖ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
      calc
        ‖∑ j ∈ S, w j * C (stdBasis j) i‖ ^ 2
            ≤ (∑ j ∈ S, 1 * (‖C (stdBasis j) i‖ * ‖w j‖)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (∑ _j ∈ S, (1 : ℝ) ^ 2) * (∑ j ∈ S, (‖C (stdBasis j) i‖ * ‖w j‖) ^ 2) := hcs
        _ ≤ 9 * (∑ j ∈ Finset.range N, ‖C (stdBasis j) i‖ ^ 2 * ‖w j‖ ^ 2) :=
              mul_le_mul hcard hsub_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
    have hsumm_lhs : Summable (fun i : ℕ => ‖C (coordProj N w) i‖ ^ 2) := by
      have := (memℓp_gen_iff h2).mp (lp.memℓp (C (coordProj N w)))
      rw [h2eq] at this
      simpa only [Real.rpow_two] using this
    have hsumm_j : ∀ j ∈ Finset.range N, Summable (fun i : ℕ => ‖C (stdBasis j) i‖ ^ 2 * ‖w j‖ ^ 2) := by
      intro j _
      have := (memℓp_gen_iff h2).mp (lp.memℓp (C (stdBasis j)))
      rw [h2eq] at this
      have hsq : Summable (fun i : ℕ => ‖C (stdBasis j) i‖ ^ 2) := by
        simpa only [Real.rpow_two] using this
      exact hsq.mul_right (‖w j‖ ^ 2)
    have hsumm_rhs : Summable (fun i : ℕ => 9 * ∑ j ∈ Finset.range N, ‖C (stdBasis j) i‖ ^ 2 * ‖w j‖ ^ 2) :=
      (summable_sum hsumm_j).mul_left 9
    have htsum_sq : (∑' i : ℕ, ‖C (coordProj N w) i‖ ^ 2) ≤ 9 * ε ^ 2 * ‖w‖ ^ 2 := by
      have h1 : (∑' i : ℕ, ‖C (coordProj N w) i‖ ^ 2) ≤
          ∑' i : ℕ, 9 * ∑ j ∈ Finset.range N, ‖C (stdBasis j) i‖ ^ 2 * ‖w j‖ ^ 2 :=
        hsumm_lhs.tsum_le_tsum hrow_sq hsumm_rhs
      have h2' : (∑' i : ℕ, 9 * ∑ j ∈ Finset.range N, ‖C (stdBasis j) i‖ ^ 2 * ‖w j‖ ^ 2) =
          9 * ∑ j ∈ Finset.range N, (∑' i : ℕ, ‖C (stdBasis j) i‖ ^ 2) * ‖w j‖ ^ 2 := by
        rw [tsum_mul_left, Summable.tsum_finsetSum hsumm_j]
        congr 1
        refine Finset.sum_congr rfl fun j _ => tsum_mul_right
      have h3 : ∑ j ∈ Finset.range N, (∑' i : ℕ, ‖C (stdBasis j) i‖ ^ 2) * ‖w j‖ ^ 2 ≤
          ∑ j ∈ Finset.range N, ε ^ 2 * ‖w j‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hjm : m ≤ j
        · exact mul_le_mul_of_nonneg_right (hcol_sq j hjm) (sq_nonneg _)
        · have hjlt : j < m := by omega
          rw [hw_zero j hjlt, norm_zero, zero_pow (by norm_num), mul_zero, mul_zero]
      have hw_sq_sum : (∑ j ∈ Finset.range N, ‖w j‖ ^ 2) ≤ ‖w‖ ^ 2 := by
        have hw_s : Summable (fun j : ℕ => ‖w j‖ ^ 2) := by
          have := (memℓp_gen_iff h2).mp (lp.memℓp w)
          rw [h2eq] at this
          simpa only [Real.rpow_two] using this
        have hnorm_sq : ‖w‖ ^ 2 = ∑' j : ℕ, ‖w j‖ ^ 2 := by
          rw [lp.norm_eq_tsum_rpow h2, h2eq]
          have hnn : 0 ≤ ∑' j : ℕ, ‖w j‖ ^ (2 : ℝ) :=
            tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
          norm_num
        rw [hnorm_sq]
        exact hw_s.sum_le_tsum (Finset.range N) fun _ _ => sq_nonneg _
      calc
        (∑' i : ℕ, ‖C (coordProj N w) i‖ ^ 2)
            ≤ 9 * ∑ j ∈ Finset.range N, (∑' i : ℕ, ‖C (stdBasis j) i‖ ^ 2) * ‖w j‖ ^ 2 := by
              linarith [h1, h2']
        _ ≤ 9 * ∑ j ∈ Finset.range N, ε ^ 2 * ‖w j‖ ^ 2 :=
              mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ = 9 * ε ^ 2 * ∑ j ∈ Finset.range N, ‖w j‖ ^ 2 := by rw [← Finset.mul_sum]; ring
        _ ≤ 9 * ε ^ 2 * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_left hw_sq_sum (by positivity)
    have hnorm_sq_eq : ‖C (coordProj N w)‖ ^ 2 = ∑' i : ℕ, ‖C (coordProj N w) i‖ ^ 2 := by
      rw [lp.norm_eq_tsum_rpow h2, h2eq]
      have hnn : 0 ≤ ∑' i : ℕ, ‖C (coordProj N w) i‖ ^ (2 : ℝ) :=
        tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
      norm_num
    have hsq_le : ‖C (coordProj N w)‖ ^ 2 ≤ (3 * ε * ‖w‖) ^ 2 := by
      rw [hnorm_sq_eq]; linarith
    nlinarith [norm_nonneg (C (coordProj N w)), mul_nonneg (show (0 : ℝ) ≤ 3 * ε by positivity) (norm_nonneg w)]
  have hlim_norm : Tendsto (fun N : ℕ => ‖C (coordProj N w)‖) atTop (nhds ‖C w‖) :=
    (continuous_norm.tendsto _).comp ((C.continuous.tendsto w).comp (tendsto_coordProj w))
  have hCw_le : ‖C w‖ ≤ 3 * ε * ‖w‖ := le_of_tendsto' hlim_norm hfin
  calc
    ‖C w‖ ≤ 3 * ε * ‖w‖ := hCw_le
    _ ≤ 3 * ε * ‖v‖ := mul_le_mul_of_nonneg_left hw_norm_le (by positivity)

/--
**Infinite-Dimensional Bandwidth-4 Compactness Theorem (`PrimeHamiltonian`, Prop. 5.6):**
If `C : HalfLine →L[ℂ] HalfLine` has bandwidth `≤ 4` and decaying column norms
`‖C (stdBasis j)‖ → 0`, then `C * coordProj m → C` in operator norm; hence `C` lies in
the operator-norm closure of continuous finite-rank operators (i.e., `C` is compact).
-/
theorem bandwidth_four_compact_of_column_decay (C : HalfLine →L[ℂ] HalfLine)
    (hband : ∀ i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, C (stdBasis j)⟫_ℂ = 0)
    (hdecay : Tendsto (fun j : ℕ => ‖C (stdBasis j)‖) atTop (nhds 0)) :
    Tendsto (fun m : ℕ => C * coordProj m) atTop (nhds C) ∧
      C ∈ closure {F : HalfLine →L[ℂ] HalfLine | IsFiniteRankCLM F} := by
  have hlim : Tendsto (fun m : ℕ => C * coordProj m) atTop (nhds C) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hdecay) (δ / 4) (by linarith)
    refine ⟨M, fun m hm => ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hcol : ∀ j : ℕ, m ≤ j → ‖C (stdBasis j)‖ ≤ δ / 4 := by
      intro j hj
      have h := hM j (le_trans hm hj)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
      exact h.le
    have hle := bandwidth_four_tail_opNorm_le C hband m (by linarith) hcol
    linarith
  refine ⟨hlim, mem_closure_of_tendsto hlim (Eventually.of_forall fun m => ?_)⟩
  exact comp_coordProj_isFiniteRank C m

end InfiniteBandwidthFourCompactness

section MixingPersistence

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/--
**Persistence of Non-Diagonal Cut Mixing (`PrimeHamiltonian`, Theorem 1.1 & §8.1):**
If a sequence of operators `L_n` on `Fin N × Fin N` (representing `(I - P_j) E_j^{(n)} P_j`)
converges entrywise to `L` (`(I - P_j) E_j P_j`) and satisfies `hsNormSq (L_n) ≥ 1 / 8` for
all `n`, then `hsNormSq L ≥ 1 / 8` and in particular `L ≠ 0` (so `P_j` does not reduce `E_j`).
-/
theorem mixing_leakage_persists_in_limit {N : ℕ}
    (L_seq : ℕ → Fin N → Fin N → ℂ) (L : Fin N → Fin N → ℂ)
    (hlim : ∀ a b : Fin N, Tendsto (fun n => L_seq n a b) atTop (nhds (L a b)))
    (hmix : ∀ n : ℕ, (1 / 8 : ℝ) ≤ hsNormSq (L_seq n)) :
    (1 / 8 : ℝ) ≤ hsNormSq L ∧ ∃ a b : Fin N, L a b ≠ 0 := by
  have hhs_lim : Tendsto (fun n => hsNormSq (L_seq n)) atTop (nhds (hsNormSq L)) := by
    unfold hsNormSq
    refine tendsto_finset_sum_real Finset.univ _ _ fun a _ =>
      tendsto_finset_sum_real Finset.univ _ _ fun b _ => ?_
    exact ((continuous_norm.pow 2).tendsto (L a b)).comp (hlim a b)
  have hge : (1 / 8 : ℝ) ≤ hsNormSq L := ge_of_tendsto' hhs_lim hmix
  refine ⟨hge, ?_⟩
  by_contra hzero
  push Not at hzero
  have hsq0 : hsNormSq L = 0 := by
    unfold hsNormSq
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by simp [hzero a b]
  linarith

end MixingPersistence

#print axioms rvmFn_strictMonoOn
#print axioms existsUnique_rvmDiag
#print axioms rvmDiag_ge_two_pi_div_log
#print axioms bandwidth_four_tail_opNorm_le
#print axioms bandwidth_four_compact_of_column_decay
#print axioms mixing_leakage_persists_in_limit

end PrimeHamiltonian.BandedAssembly
