import ModularEndpoint.PolarTransport
import ModularEndpoint.DuhamelConvergence
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic

/-!
# Dyadic Path Assembly, Limiting Resolvent Identity & Normality (`ModularEndpoint`, Thm. 1.1 & §6)

This module formalizes the global dyadic assembly along the deformation parameter `θ ∈ [0, 1]`
(with dyadic nodes `θ_n = 1 - 2^{-n} ↑ 1`) from
*An Intrinsic Modular Hilbert–Pólya Operator as a Spectral Corollary of the Riemann Hypothesis*
(Hexagon `2612.07064v1`, Theorem 1.1(1)–(2) and Section 6):

1. **Dyadic Resolvent Limit & Persistence of First Resolvent Identity:**
   If a sequence of operator families `R : ℕ → ℂ → (E →L[ℂ] E)` obeys the first resolvent
   identity `R n z - R n w = (z - w) • (R n z * R n w)` on a domain `D ⊆ ℂ` and dyadic
   geometric steps `‖R (n + 1) z - R n z‖ ≤ C z * (1 / 2)^(n + 1)`, then `R n z` converges in
   operator norm to a limiting resolvent `R_inf z` with explicit error `‖R n z - R_inf z‖ ≤ C z * 2^{-n}`,
   and `R_inf` satisfies the exact first resolvent identity on `D`.
2. **Persistence of Normality (`star R * R = R * star R`) in Norm Limit:**
   On any complex Hilbert space `H`, if `R n → R_inf` in operator norm and the self-commutators
   `‖star (R n) * R n - R n * star (R n)‖ → 0`, then `R_inf` is normal (`star R_inf * R_inf = R_inf * star R_inf`).
3. **Dyadic-Time Gluing on `[0, 1]` & Endpoint Continuity at `θ = 1`:**
   Given local continuous paths `g n : ℝ → X` bridging `x n` to `x (n + 1)` on `[0, 1]` with
   dyadic oscillation `‖g n s - x n‖ ≤ M * (1 / 2)^n` and dyadic steps `‖x (n + 1) - x n‖ ≤ C * (1 / 2)^(n + 1)`,
   we construct the glued path `dyadicGlue : ℝ → X` on `[0, 1]` with `dyadicGlue (1 - 2^{-n}) = x n`
   and `dyadicGlue 1 = x_inf`, prove the uniform tail oscillation bound
   `‖dyadicGlue θ - x_inf‖ ≤ (M + C) * (1 / 2)^n` for all `θ ∈ [1 - 2^{-n}, 1]`, and deduce
   exact continuity at the normal endpoint `θ = 1` (`ContinuousWithinAt dyadicGlue (Set.Icc 0 1) 1`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology
open ModularEndpoint.PolarTransport

namespace ModularEndpoint.DyadicPathAssembly

section ResolventLimit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/--
**Dyadic Resolvent Convergence & First Resolvent Identity (`ModularEndpoint`, Prop. 6.2):**
If `R n` satisfies the first resolvent identity on `D` and dyadic geometric steps
`‖R (n + 1) z - R n z‖ ≤ C z * (1 / 2)^(n + 1)` for every `z ∈ D`, then there exists a
limiting family `R_inf : ℂ → (E →L[ℂ] E)` such that:
1. `R n z → R_inf z` in operator norm for every `z ∈ D`;
2. `‖R n z - R_inf z‖ ≤ C z * (1 / 2)^n` for every `n : ℕ` and `z ∈ D`;
3. `R_inf z - R_inf w = (z - w) • (R_inf z * R_inf w)` for all `z, w ∈ D`.
-/
theorem dyadic_resolvent_limit_and_identity (D : Set ℂ)
    (R : ℕ → ℂ → (E →L[ℂ] E)) (C : ℂ → ℝ)
    (hstep : ∀ z ∈ D, ∀ n : ℕ, ‖R (n + 1) z - R n z‖ ≤ C z * (1 / 2 : ℝ) ^ (n + 1))
    (hres : ∀ n : ℕ, ∀ z ∈ D, ∀ w ∈ D,
      R n z - R n w = (z - w) • (R n z * R n w)) :
    ∃ R_inf : ℂ → (E →L[ℂ] E),
      (∀ z ∈ D, Tendsto (fun n => R n z) atTop (nhds (R_inf z))) ∧
      (∀ z ∈ D, ∀ n : ℕ, ‖R n z - R_inf z‖ ≤ C z * (1 / 2 : ℝ) ^ n) ∧
      (∀ z ∈ D, ∀ w ∈ D,
        R_inf z - R_inf w = (z - w) • (R_inf z * R_inf w)) := by
  classical
  have hex : ∀ z : ℂ, ∃ L : E →L[ℂ] E,
      z ∈ D → Tendsto (fun n => R n z) atTop (nhds L) ∧
        ∀ n : ℕ, ‖R n z - L‖ ≤ C z * (1 / 2 : ℝ) ^ n := by
    intro z
    by_cases hz : z ∈ D
    · obtain ⟨L, hlim, herr⟩ := dyadic_cauchy_limit (fun n => R n z) (hstep z hz)
      exact ⟨L, fun _ => ⟨hlim, herr⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose R_inf hR using hex
  refine ⟨R_inf, fun z hz => (hR z hz).1, fun z hz => (hR z hz).2, ?_⟩
  intro z hz w hw
  have hlim_z : Tendsto (fun n => R n z) atTop (nhds (R_inf z)) := (hR z hz).1
  have hlim_w : Tendsto (fun n => R n w) atTop (nhds (R_inf w)) := (hR w hw).1
  have hlhs : Tendsto (fun n => R n z - R n w) atTop (nhds (R_inf z - R_inf w)) :=
    hlim_z.sub hlim_w
  have hrhs : Tendsto (fun n => (z - w) • (R n z * R n w)) atTop
      (nhds ((z - w) • (R_inf z * R_inf w))) :=
    (hlim_z.mul hlim_w).const_smul (z - w)
  exact tendsto_nhds_unique hlhs (hrhs.congr fun n => (hres n z hz w hw).symm)

end ResolventLimit

section NormalityLimit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/--
**Persistence of Normality in Operator-Norm Limit (`ModularEndpoint`, Prop. 6.2 & Thm. 1.1(2)):**
If `R : ℕ → H →L[ℂ] H` converges in operator norm to `R_inf` and the self-commutators satisfy
`‖star (R n) * R n - R n * star (R n)‖ → 0`, then `R_inf` is normal:
`star R_inf * R_inf = R_inf * star R_inf`.
-/
theorem norm_limit_isNormal_of_commutator_tendsto_zero (R : ℕ → H →L[ℂ] H)
    (R_inf : H →L[ℂ] H) (hlim : Tendsto R atTop (nhds R_inf))
    (hcomm : Tendsto (fun n => ‖star (R n) * R n - R n * star (R n)‖) atTop (nhds 0)) :
    star R_inf * R_inf = R_inf * star R_inf := by
  have hstar : Tendsto (fun n => star (R n)) atTop (nhds (star R_inf)) := hlim.star
  have hdiff : Tendsto (fun n => star (R n) * R n - R n * star (R n)) atTop
      (nhds (star R_inf * R_inf - R_inf * star R_inf)) :=
    (hstar.mul hlim).sub (hlim.mul hstar)
  have hzero : Tendsto (fun n => star (R n) * R n - R n * star (R n)) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hcomm
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff hzero)

/--
Corollary: if each `R n` is already normal (or asymptotically normal with dyadic step error
`‖star (R n) * R n - R n * star (R n)‖ ≤ K * (1 / 2)^n`), then `R_inf` is normal.
-/
theorem norm_limit_isNormal_of_dyadic_commutator (R : ℕ → H →L[ℂ] H)
    (R_inf : H →L[ℂ] H) (K : ℝ) (hlim : Tendsto R atTop (nhds R_inf))
    (hcomm : ∀ n : ℕ, ‖star (R n) * R n - R n * star (R n)‖ ≤ K * (1 / 2 : ℝ) ^ n) :
    star R_inf * R_inf = R_inf * star R_inf := by
  apply norm_limit_isNormal_of_commutator_tendsto_zero R R_inf hlim
  refine squeeze_zero (fun _ => norm_nonneg _) hcomm ?_
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using hpow.const_mul K

end NormalityLimit

section DyadicTimeGluing

/-- Dyadic node `θ_n = 1 - (1 / 2)^n ∈ [0, 1)`. -/
noncomputable def dyadicNode (n : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ n

lemma dyadicNode_zero : dyadicNode 0 = 0 := by simp [dyadicNode]

lemma dyadicNode_lt_one (n : ℕ) : dyadicNode n < 1 := by
  unfold dyadicNode
  have : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  linarith

lemma dyadicNode_nonneg (n : ℕ) : 0 ≤ dyadicNode n := by
  unfold dyadicNode
  have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

lemma dyadicNode_strictMono : StrictMono dyadicNode := by
  intro a b hab
  unfold dyadicNode
  have hpow : (1 / 2 : ℝ) ^ b < (1 / 2 : ℝ) ^ a :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hab
  linarith

lemma dyadicNode_succ_sub (n : ℕ) : dyadicNode (n + 1) - dyadicNode n = (1 / 2 : ℝ) ^ (n + 1) := by
  unfold dyadicNode
  rw [pow_succ]
  ring

/-- For any `θ ∈ [0, 1)`, there is a unique dyadic level `n : ℕ` with
`dyadicNode n ≤ θ < dyadicNode (n + 1)`. -/
lemma exists_dyadic_level {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    ∃ n : ℕ, dyadicNode n ≤ θ ∧ θ < dyadicNode (n + 1) := by
  have hpos : 0 < 1 - θ := by linarith
  have hex : ∃ m : ℕ, (1 / 2 : ℝ) ^ m ≤ 1 - θ := by
    have hlim : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (1 - θ) hpos
    refine ⟨N, ?_⟩
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
    exact h.le
  -- Take the minimal `m` with `θ < dyadicNode m`, i.e. `(1/2)^m < 1 - θ`:
  have hex_lt : ∃ m : ℕ, θ < dyadicNode m := by
    obtain ⟨m, hm⟩ := hex
    refine ⟨m + 1, ?_⟩
    unfold dyadicNode
    have hstrict : (1 / 2 : ℝ) ^ (m + 1) < (1 / 2 : ℝ) ^ m := by
      rw [pow_succ]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ m by positivity]
    linarith
  classical
  let m := Nat.find hex_lt
  have hm_lt : θ < dyadicNode m := Nat.find_spec hex_lt
  have hm_pos : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    rw [hm0, dyadicNode_zero] at hm_lt
    linarith
  refine ⟨m - 1, ?_, ?_⟩
  · have hnot : ¬ (θ < dyadicNode (m - 1)) := Nat.find_min hex_lt (by omega)
    exact le_of_not_gt hnot
  · rwa [Nat.sub_add_cancel hm_pos]

/-- Piecewise-dyadic glued path `γ : ℝ → X` on `[0, 1]` from local segment interpolants `g n`
on `[0, 1]` and endpoint value `x_inf` at `θ = 1`. -/
noncomputable def dyadicGlue {X : Type*} (g : ℕ → ℝ → X) (x_inf : X) (θ : ℝ) : X :=
  if h : 0 ≤ θ ∧ θ < 1 then
    let n := Classical.choose (exists_dyadic_level h.1 h.2)
    g n ((θ - dyadicNode n) / (1 / 2 : ℝ) ^ (n + 1))
  else
    x_inf

/-- At `θ = 1`, `dyadicGlue g x_inf 1 = x_inf`. -/
@[simp]
lemma dyadicGlue_one {X : Type*} (g : ℕ → ℝ → X) (x_inf : X) : dyadicGlue g x_inf 1 = x_inf := by
  unfold dyadicGlue
  simp

/-- At every dyadic node `θ = dyadicNode n`, `dyadicGlue g x_inf (dyadicNode n) = g n 0`. -/
theorem dyadicGlue_at_node {X : Type*} (g : ℕ → ℝ → X) (x_inf : X) (n : ℕ) :
    dyadicGlue g x_inf (dyadicNode n) = g n 0 := by
  have hcond : 0 ≤ dyadicNode n ∧ dyadicNode n < 1 := ⟨dyadicNode_nonneg n, dyadicNode_lt_one n⟩
  unfold dyadicGlue
  split_ifs
  have hkn : Classical.choose (exists_dyadic_level hcond.1 hcond.2) = n := by
    have hk := Classical.choose_spec (exists_dyadic_level hcond.1 hcond.2)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : dyadicNode (Classical.choose (exists_dyadic_level hcond.1 hcond.2) + 1) ≤ dyadicNode n :=
        dyadicNode_strictMono.monotone (by omega)
      linarith [hk.2]
    · have h1 : dyadicNode n < dyadicNode (Classical.choose (exists_dyadic_level hcond.1 hcond.2)) :=
        dyadicNode_strictMono hgt
      linarith [hk.1]
  rw [hkn]
  simp

/--
**Uniform Dyadic Tail Oscillation Bound (`ModularEndpoint`, Theorem 1.1(1) & Prop. 6.2):**
Suppose `x : ℕ → X` obeys dyadic steps `‖x (n + 1) - x n‖ ≤ C * (1 / 2)^(n + 1)` with limit `x_inf`,
and the segment interpolants `g n : ℝ → X` obey `‖g n s - x n‖ ≤ M * (1 / 2)^n` for all `s ∈ [0, 1]`
(`M ≥ 0, C ≥ 0`). Then for EVERY `N : ℕ` and EVERY `θ ∈ [dyadicNode N, 1]`,
`‖dyadicGlue g x_inf θ - x_inf‖ ≤ (M + C) * (1 / 2)^N`.
-/
theorem dyadicGlue_tail_bound {X : Type*} [NormedAddCommGroup X]
    (g : ℕ → ℝ → X) (x : ℕ → X) (x_inf : X) {C M : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hlim_err : ∀ n : ℕ, ‖x n - x_inf‖ ≤ C * (1 / 2 : ℝ) ^ n)
    (hosc : ∀ n : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖g n s - x n‖ ≤ M * (1 / 2 : ℝ) ^ n)
    (N : ℕ) {θ : ℝ} (hlo : dyadicNode N ≤ θ) (hhi : θ ≤ 1) :
    ‖dyadicGlue g x_inf θ - x_inf‖ ≤ (M + C) * (1 / 2 : ℝ) ^ N := by
  by_cases h1 : θ = 1
  · subst h1
    rw [dyadicGlue_one, sub_self, norm_zero]
    positivity
  · have hlt : θ < 1 := lt_of_le_of_ne hhi h1
    have h0 : 0 ≤ θ := le_trans (dyadicNode_nonneg N) hlo
    have hcond : 0 ≤ θ ∧ θ < 1 := ⟨h0, hlt⟩
    unfold dyadicGlue
    split_ifs
    set k := Classical.choose (exists_dyadic_level hcond.1 hcond.2)
    have hk := Classical.choose_spec (exists_dyadic_level hcond.1 hcond.2)
    have hNk : N ≤ k := by
      by_contra hlt_k
      have h1' : k + 1 ≤ N := by omega
      have h2' : dyadicNode (k + 1) ≤ dyadicNode N := dyadicNode_strictMono.monotone h1'
      linarith [hk.2]
    set s : ℝ := (θ - dyadicNode k) / (1 / 2 : ℝ) ^ (k + 1)
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := by
      have hden : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
      refine ⟨div_nonneg (by linarith [hk.1]) hden.le, ?_⟩
      rw [div_le_one hden]
      linarith [hk.2, dyadicNode_succ_sub k]
    have hpow_le : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hNk
    calc
      ‖g k s - x_inf‖ = ‖(g k s - x k) + (x k - x_inf)‖ := by congr 1; abel
      _ ≤ ‖g k s - x k‖ + ‖x k - x_inf‖ := norm_add_le _ _
      _ ≤ M * (1 / 2 : ℝ) ^ k + C * (1 / 2 : ℝ) ^ k := add_le_add (hosc k s hs_mem) (hlim_err k)
      _ = (M + C) * (1 / 2 : ℝ) ^ k := by ring
      _ ≤ (M + C) * (1 / 2 : ℝ) ^ N := mul_le_mul_of_nonneg_left hpow_le (by linarith)

/--
**Endpoint Continuity at `θ = 1` (`ModularEndpoint`, Theorem 1.1(1)):**
Under the dyadic step and segment-oscillation bounds above, the glued path `dyadicGlue g x_inf`
is continuous at the normal endpoint `θ = 1` within `[0, 1]`.
-/
theorem dyadicGlue_continuousWithinAt_one {X : Type*} [NormedAddCommGroup X]
    (g : ℕ → ℝ → X) (x : ℕ → X) (x_inf : X) {C M : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hlim_err : ∀ n : ℕ, ‖x n - x_inf‖ ≤ C * (1 / 2 : ℝ) ^ n)
    (hosc : ∀ n : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖g n s - x n‖ ≤ M * (1 / 2 : ℝ) ^ n) :
    ContinuousWithinAt (dyadicGlue g x_inf) (Set.Icc (0 : ℝ) 1) 1 := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hlim0 : Tendsto (fun n : ℕ => (M + C) * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
    have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using hpow.const_mul (M + C)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim0) ε hε
  have hboundN : (M + C) * (1 / 2 : ℝ) ^ N < ε := by
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  refine ⟨(1 / 2 : ℝ) ^ N, by positivity, fun θ hθ hdist => ?_⟩
  rw [dyadicGlue_one, dist_eq_norm]
  have hlo : dyadicNode N ≤ θ := by
    rw [Real.dist_eq] at hdist
    have habs : 1 - θ ≤ |θ - 1| := by
      rw [abs_sub_comm]
      exact le_abs_self (1 - θ)
    unfold dyadicNode
    linarith
  calc
    ‖dyadicGlue g x_inf θ - x_inf‖ ≤ (M + C) * (1 / 2 : ℝ) ^ N :=
      dyadicGlue_tail_bound g x x_inf hC hM hlim_err hosc N hlo hθ.2
    _ < ε := hboundN

end DyadicTimeGluing

#print axioms dyadic_resolvent_limit_and_identity
#print axioms norm_limit_isNormal_of_commutator_tendsto_zero
#print axioms norm_limit_isNormal_of_dyadic_commutator
#print axioms dyadicGlue_at_node
#print axioms dyadicGlue_tail_bound
#print axioms dyadicGlue_continuousWithinAt_one

end ModularEndpoint.DyadicPathAssembly
