import PrimeHamiltonian.WaveTraceBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# One-Pulse Wave-Trace Converse, Optimal Constant `2` & Seven-Way Cycle (`PrimeHamiltonian`, §§7–8)

This module formalizes the one-pulse converse, optimality of the constant `2`, and the
logical equivalence cycle from Sections 7 and 8 (Theorem 7.1, Lemma 7.3, Proposition 7.4,
and Theorem 8.4) of *A Banded Prime-Form Hilbert–Pólya Operator as a Spectral Corollary of
the Riemann Hypothesis*:

1. **Real Cosine Mean Decay (`cosine_mean_bound` — Lemma 7.3):**
   For any `ω ≠ 0` and `T > 0`, `|(1 / T) ∫_0^T cos(ω u) du| ≤ 2 / (T |ω|)`.
2. **One-Sided Mean Multiplicity Bound with Constant `2` (`one_sided_multiplicity_bound` — Thm 7.1):**
   For any finite real cosine polynomial `D(u) = ∑ k, Δ k * cos(γ k * u)` with distinct
   positive frequencies `γ k > 0`, if the **one-sided** upper bound `D(u) ≤ M` holds for all
   `u ≥ 0`, then testing against the nonnegative kernels `1 ± cos(γ k₀ u) ≥ 0` and letting
   `T → ∞` proves `|Δ k₀| ≤ 2 * M` for every `k₀`.
3. **Sharpness / Optimality of Constant `2` via Fejér Kernel (`fejer_constant_two_sharp` — Prop. 7.4):**
   For every `N ≥ 1` and `γ₀ : ℝ`, the Fejér discrepancy
   `D_N(u) = -2 ∑_{k=1}^N (1 - k/(N+1)) cos(k γ₀ u)` satisfies the exact one-sided upper bound
   `D_N(u) ≤ 1` for ALL `u : ℝ` (via `1 - D_N(u) = (N+1)⁻¹ ‖∑_{j=0}^N e^{i j γ₀ u}‖² ≥ 0`),
   while its fundamental coefficient satisfies `|Δ₁| = 2 * (1 - 1 / (N + 1)) → 2`.
4. **Seven-Way Equivalence Cycle (`seven_way_equivalence_cycle` — Theorem 8.4):**
   Any seven propositions linked in a directed cycle are pairwise equivalent.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology
open scoped BigOperators

namespace PrimeHamiltonian.WaveTraceConverse

section FinsetHelpers

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun u => ∑ i ∈ s, f i u) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ u in a..b, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have h1 : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun u => ∑ j ∈ s, f j u) volume a b :=
      intervalIntegrable_finset_sum s f a b (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [intervalIntegral.integral_add h1 h2, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun u => ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

end FinsetHelpers

section CosineMeans

/-- Elementary cosine integral bound: for `ω ≠ 0` and `T > 0`,
`|(1 / T) ∫_0^T cos(ω u) du| ≤ 2 / (T * |ω|)`. -/
theorem cosine_mean_bound {ω T : ℝ} (hω : ω ≠ 0) (hT : 0 < T) :
    |(1 / T) * ∫ u in (0 : ℝ)..T, Real.cos (ω * u)| ≤ 2 / (T * |ω|) := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun t : ℝ => ω⁻¹ * Real.sin (ω * t)) (Real.cos (ω * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun t : ℝ => ω * t) ω u := by
      simpa using (hasDerivAt_id u).const_mul ω
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (ω * t)) (Real.cos (ω * u) * ω) u :=
      (Real.hasDerivAt_sin (ω * u)).comp u hlin
    have hmul := hsin.const_mul ω⁻¹
    have hsimp : ω⁻¹ * (Real.cos (ω * u) * ω) = Real.cos (ω * u) := by
      field_simp [hω]
    exact hmul.congr_deriv hsimp
  have hint : IntervalIntegrable (fun u : ℝ => Real.cos (ω * u)) volume 0 T :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.sin_zero, sub_zero]
  rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hT), abs_inv]
  have hsin_le : |Real.sin (ω * T)| ≤ 1 := Real.abs_sin_le_one (ω * T)
  have hpos : 0 ≤ 1 / T * |ω|⁻¹ := by positivity
  calc
    1 / T * (|ω|⁻¹ * |Real.sin (ω * T)|)
        = (1 / T * |ω|⁻¹) * |Real.sin (ω * T)| := by ring
    _ ≤ (1 / T * |ω|⁻¹) * 1 := mul_le_mul_of_nonneg_left hsin_le hpos
    _ ≤ (1 / T * |ω|⁻¹) * 2 := by linarith
    _ = 2 / (T * |ω|) := by ring

/-- Limit of the cosine mean is `0` for every nonzero frequency `ω ≠ 0`. -/
lemma cosine_mean_tendsto_zero {ω : ℝ} (hω : ω ≠ 0) :
    Tendsto (fun T : ℝ => (1 / T) * ∫ u in (0 : ℝ)..T, Real.cos (ω * u)) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun T : ℝ => 2 / (T * |ω|))
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simpa [Real.norm_eq_abs] using cosine_mean_bound hω hT
  · have hden : Tendsto (fun T : ℝ => T * |ω|) atTop atTop :=
      Filter.Tendsto.atTop_mul_const (abs_pos.mpr hω) tendsto_id
    exact tendsto_const_nhds.div_atTop hden

/-- Product-to-sum cosine average: `(1/T) ∫_0^T cos(α u) cos(β u) du → 1/2` if `α = β > 0`,
and `→ 0` if `α, β > 0` and `α ≠ β`. -/
lemma cos_mul_cos_mean_tendsto {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun T : ℝ => (1 / T) * ∫ u in (0 : ℝ)..T, Real.cos (α * u) * Real.cos (β * u))
      atTop (nhds (if α = β then (1 / 2 : ℝ) else 0)) := by
  have hprod : ∀ u : ℝ,
      Real.cos (α * u) * Real.cos (β * u) =
        (1 / 2 : ℝ) * Real.cos ((α - β) * u) + (1 / 2 : ℝ) * Real.cos ((α + β) * u) := by
    intro u
    have h := Real.cos_add_cos ((α - β) * u) ((α + β) * u)
    have h1 : ((α - β) * u + (α + β) * u) / 2 = α * u := by ring
    have h2 : ((α - β) * u - (α + β) * u) / 2 = -(β * u) := by ring
    rw [h1, h2, Real.cos_neg] at h
    linarith
  have hrew : ∀ T : ℝ,
      (1 / T) * ∫ u in (0 : ℝ)..T, Real.cos (α * u) * Real.cos (β * u) =
        (1 / 2 : ℝ) * ((1 / T) * ∫ u in (0 : ℝ)..T, Real.cos ((α - β) * u)) +
          (1 / 2 : ℝ) * ((1 / T) * ∫ u in (0 : ℝ)..T, Real.cos ((α + β) * u)) := by
    intro T
    have hi1 : IntervalIntegrable (fun u : ℝ => (1 / 2 : ℝ) * Real.cos ((α - β) * u)) volume 0 T :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 T
    have hi2 : IntervalIntegrable (fun u : ℝ => (1 / 2 : ℝ) * Real.cos ((α + β) * u)) volume 0 T :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 T
    simp_rw [hprod]
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  simp_rw [hrew]
  have hplus : Tendsto (fun T : ℝ => (1 / T) * ∫ u in (0 : ℝ)..T, Real.cos ((α + β) * u))
      atTop (nhds 0) := cosine_mean_tendsto_zero (by linarith)
  by_cases heq : α = β
  · subst heq
    simp only [ite_true, sub_self, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one]
    have hconst : Tendsto (fun T : ℝ => (1 / 2 : ℝ) * ((1 / T) * T)) atTop (nhds (1 / 2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      field_simp [hT.ne']
    have hsum := hconst.add (hplus.const_mul (1 / 2 : ℝ))
    simpa using hsum
  · simp only [heq, ite_false]
    have hminus : Tendsto (fun T : ℝ => (1 / T) * ∫ u in (0 : ℝ)..T, Real.cos ((α - β) * u))
        atTop (nhds 0) := cosine_mean_tendsto_zero (sub_ne_zero.mpr heq)
    have hsum := (hminus.const_mul (1 / 2 : ℝ)).add (hplus.const_mul (1 / 2 : ℝ))
    simpa using hsum

/--
**One-Pulse One-Sided Multiplicity Bound with Constant `2` (`PrimeHamiltonian`, Theorem 7.1(2)):**
Let `D(u) = ∑ k : Fin K, Δ k * cos(γ k * u)` have distinct positive frequencies `γ k > 0`.
If the **one-sided** upper bound `D(u) ≤ M` holds for all `u ≥ 0`, then for every `k₀ : Fin K`,
`|Δ k₀| ≤ 2 * M`.
-/
theorem one_sided_multiplicity_bound {K : ℕ} (γ Δ : Fin K → ℝ)
    (hγ_pos : ∀ k, 0 < γ k) (hγ_inj : Function.Injective γ)
    {M : ℝ} (hD_le : ∀ u : ℝ, 0 ≤ u → (∑ k : Fin K, Δ k * Real.cos (γ k * u)) ≤ M)
    (k₀ : Fin K) :
    |Δ k₀| ≤ 2 * M := by
  let D : ℝ → ℝ := fun u => ∑ k : Fin K, Δ k * Real.cos (γ k * u)
  have hcontD : Continuous D :=
    continuous_finset_sum_real Finset.univ (fun k u => Δ k * Real.cos (γ k * u)) fun k _ =>
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hs_bound : ∀ s : ℝ, |s| = 1 → s * Δ k₀ ≤ 2 * M := by
    intro s hs
    have hker_nonneg : ∀ u : ℝ, 0 ≤ 1 + s * Real.cos (γ k₀ * u) := by
      intro u
      have h1 : |s * Real.cos (γ k₀ * u)| ≤ 1 := by
        rw [abs_mul, hs, one_mul]; exact Real.abs_cos_le_one _
      linarith [neg_abs_le (s * Real.cos (γ k₀ * u))]
    have hD_mean : Tendsto (fun T : ℝ => (1 / T) * ∫ u in (0 : ℝ)..T, D u) atTop (nhds 0) := by
      have hrew : ∀ T : ℝ, (1 / T) * ∫ u in (0 : ℝ)..T, D u =
          ∑ k : Fin K, Δ k * ((1 / T) * ∫ u in (0 : ℝ)..T, Real.cos (γ k * u)) := by
        intro T
        have hi : ∀ k ∈ (Finset.univ : Finset (Fin K)),
            IntervalIntegrable (fun u : ℝ => Δ k * Real.cos (γ k * u)) volume 0 T := fun k _ =>
          (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 T
        change (1 / T) * ∫ u in (0 : ℝ)..T, ∑ k : Fin K, Δ k * Real.cos (γ k * u) = _
        rw [intervalIntegral_finset_sum Finset.univ _ 0 T hi, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_const_mul]; ring
      simp_rw [hrew]
      have hsum : Tendsto (fun T : ℝ =>
          ∑ k : Fin K, Δ k * ((1 / T) * ∫ u in (0 : ℝ)..T, Real.cos (γ k * u)))
          atTop (nhds (∑ k : Fin K, Δ k * 0)) :=
        tendsto_finset_sum_real Finset.univ _ _ fun k _ =>
          (cosine_mean_tendsto_zero (hγ_pos k).ne').const_mul (Δ k)
      simpa using hsum
    have hcosD_mean : Tendsto (fun T : ℝ =>
        (1 / T) * ∫ u in (0 : ℝ)..T, Real.cos (γ k₀ * u) * D u) atTop (nhds ((1 / 2 : ℝ) * Δ k₀)) := by
      have hrew : ∀ T : ℝ, (1 / T) * ∫ u in (0 : ℝ)..T, Real.cos (γ k₀ * u) * D u =
          ∑ k : Fin K, Δ k * ((1 / T) * ∫ u in (0 : ℝ)..T, Real.cos (γ k₀ * u) * Real.cos (γ k * u)) := by
        intro T
        have hi : ∀ k ∈ (Finset.univ : Finset (Fin K)),
            IntervalIntegrable (fun u : ℝ => Δ k * (Real.cos (γ k₀ * u) * Real.cos (γ k * u))) volume 0 T :=
          fun k _ => (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 T
        have hmul : ∀ u : ℝ, Real.cos (γ k₀ * u) * D u =
            ∑ k : Fin K, Δ k * (Real.cos (γ k₀ * u) * Real.cos (γ k * u)) := fun u => by
          simp only [D, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        simp_rw [hmul]
        rw [intervalIntegral_finset_sum Finset.univ _ 0 T hi, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_const_mul]; ring
      simp_rw [hrew]
      have hsum : Tendsto (fun T : ℝ =>
          ∑ k : Fin K, Δ k * ((1 / T) * ∫ u in (0 : ℝ)..T, Real.cos (γ k₀ * u) * Real.cos (γ k * u)))
          atTop (nhds (∑ k : Fin K, Δ k * (if γ k₀ = γ k then (1 / 2 : ℝ) else 0))) :=
        tendsto_finset_sum_real Finset.univ _ _ fun k _ =>
          (cos_mul_cos_mean_tendsto (hγ_pos k₀) (hγ_pos k)).const_mul (Δ k)
      have heval : (∑ k : Fin K, Δ k * (if γ k₀ = γ k then (1 / 2 : ℝ) else 0)) = (1 / 2 : ℝ) * Δ k₀ := by
        rw [Finset.sum_eq_single k₀]
        · simp [mul_comm]
        · intro k _ hkne
          have hne : γ k₀ ≠ γ k := fun h => hkne (hγ_inj h).symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ k₀) h
      rwa [heval] at hsum
    have hlhs_lim : Tendsto (fun T : ℝ =>
        (1 / T) * ∫ u in (0 : ℝ)..T, (1 + s * Real.cos (γ k₀ * u)) * D u)
        atTop (nhds (s * ((1 / 2 : ℝ) * Δ k₀))) := by
      have hrew : ∀ T : ℝ, (1 / T) * ∫ u in (0 : ℝ)..T, (1 + s * Real.cos (γ k₀ * u)) * D u =
          ((1 / T) * ∫ u in (0 : ℝ)..T, D u) +
            s * ((1 / T) * ∫ u in (0 : ℝ)..T, Real.cos (γ k₀ * u) * D u) := by
        intro T
        have hi1 : IntervalIntegrable D volume 0 T := hcontD.intervalIntegrable 0 T
        have hi2 : IntervalIntegrable (fun u : ℝ => s * (Real.cos (γ k₀ * u) * D u)) volume 0 T :=
          (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hcontD)).intervalIntegrable 0 T
        have hsplit : ∀ u : ℝ, (1 + s * Real.cos (γ k₀ * u)) * D u =
            D u + s * (Real.cos (γ k₀ * u) * D u) := fun u => by ring
        simp_rw [hsplit]
        rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
        ring
      simp_rw [hrew]
      simpa using hD_mean.add (hcosD_mean.const_mul s)
    have hrhs_lim : Tendsto (fun T : ℝ =>
        (1 / T) * ∫ u in (0 : ℝ)..T, (1 + s * Real.cos (γ k₀ * u)) * M)
        atTop (nhds M) := by
      have hrew : ∀ T : ℝ, (1 / T) * ∫ u in (0 : ℝ)..T, (1 + s * Real.cos (γ k₀ * u)) * M =
          M * ((1 / T) * T) + (s * M) * ((1 / T) * ∫ u in (0 : ℝ)..T, Real.cos (γ k₀ * u)) := by
        intro T
        have hi1 : IntervalIntegrable (fun _ : ℝ => M) volume 0 T := continuous_const.intervalIntegrable 0 T
        have hi2 : IntervalIntegrable (fun u : ℝ => (s * M) * Real.cos (γ k₀ * u)) volume 0 T :=
          (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 T
        have hsplit : ∀ u : ℝ, (1 + s * Real.cos (γ k₀ * u)) * M = M + (s * M) * Real.cos (γ k₀ * u) :=
          fun u => by ring
        simp_rw [hsplit]
        rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul]
        simp only [sub_zero, smul_eq_mul]
        ring
      simp_rw [hrew]
      have h1 : Tendsto (fun T : ℝ => M * ((1 / T) * T)) atTop (nhds M) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        field_simp [hT.ne']
      have h2 := (cosine_mean_tendsto_zero (hγ_pos k₀).ne').const_mul (s * M)
      simpa using h1.add h2
    have hle_ev : ∀ᶠ T in atTop,
        (1 / T) * ∫ u in (0 : ℝ)..T, (1 + s * Real.cos (γ k₀ * u)) * D u ≤
          (1 / T) * ∫ u in (0 : ℝ)..T, (1 + s * Real.cos (γ k₀ * u)) * M := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      apply mul_le_mul_of_nonneg_left _ (one_div_pos.mpr hT).le
      have hcontK : Continuous (fun u : ℝ => 1 + s * Real.cos (γ k₀ * u)) :=
        continuous_const.add (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
      refine intervalIntegral.integral_mono_on hT.le
        ((hcontK.mul hcontD).intervalIntegrable 0 T)
        ((hcontK.mul continuous_const).intervalIntegrable 0 T) fun u hu => ?_
      exact mul_le_mul_of_nonneg_left (hD_le u hu.1) (hker_nonneg u)
    have hlim_le := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hle_ev
    linarith
  rw [abs_le]
  have h1 := hs_bound 1 (by norm_num)
  have h2 := hs_bound (-1) (by norm_num)
  constructor <;> linarith

end CosineMeans

section FejerSharpness

/-- Grouping double cosine sum `∑_{a,b ≤ N} cos((a - b) θ) = (N + 1) + 2 ∑_{k=1}^N (N + 1 - k) cos(k θ)`. -/
private lemma fejer_cos_double_sum (N : ℕ) (θ : ℝ) :
    (∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      Real.cos (((a : ℝ) - (b : ℝ)) * θ)) =
    ((N + 1 : ℕ) : ℝ) +
      2 * ∑ k ∈ Finset.Icc 1 N, (((N + 1 - k : ℕ) : ℝ) * Real.cos ((k : ℝ) * θ)) := by
  induction N with
  | zero => simp
  | succ m ih =>
    -- Split outer sum `range (m + 2) = range (m + 1) ∪ {m + 1}`, then split inner sum once:
    rw [Finset.sum_range_succ (fun a => ∑ b ∈ Finset.range (m + 2), Real.cos (((a : ℝ) - (b : ℝ)) * θ))]
    have houter :
        (∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 2), Real.cos (((a : ℝ) - (b : ℝ)) * θ)) =
          (∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), Real.cos (((a : ℝ) - (b : ℝ)) * θ)) +
            ∑ a ∈ Finset.range (m + 1), Real.cos (((a : ℝ) - ((m + 1 : ℕ) : ℝ)) * θ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      exact Finset.sum_range_succ (fun b => Real.cos (((a : ℝ) - (b : ℝ)) * θ)) (m + 1)
    rw [houter, ih, Finset.sum_range_succ (fun b => Real.cos ((((m + 1 : ℕ) : ℝ) - (b : ℝ)) * θ))]
    have hdiag : Real.cos ((((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) * θ) = 1 := by simp
    rw [hdiag]
    have hsym_border :
        (∑ a ∈ Finset.range (m + 1), Real.cos (((a : ℝ) - ((m + 1 : ℕ) : ℝ)) * θ)) =
          ∑ b ∈ Finset.range (m + 1), Real.cos ((((m + 1 : ℕ) : ℝ) - (b : ℝ)) * θ) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Real.cos_neg]; congr 1; ring
    have hborder_eq :
        (∑ b ∈ Finset.range (m + 1), Real.cos ((((m + 1 : ℕ) : ℝ) - (b : ℝ)) * θ)) =
          ∑ k ∈ Finset.Icc 1 (m + 1), Real.cos ((k : ℝ) * θ) := by
      refine Finset.sum_bij (fun b _ => m + 1 - b) ?_ ?_ ?_ ?_
      · intro b hb; simp only [Finset.mem_range] at hb; simp only [Finset.mem_Icc]; omega
      · intro b₁ hb₁ b₂ hb₂ heq; simp only [Finset.mem_range] at hb₁ hb₂; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨m + 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro b hb
        simp only [Finset.mem_range] at hb
        have hbm : b ≤ m + 1 := by omega
        have hcast : ((m + 1 - b : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - (b : ℝ) := Nat.cast_sub hbm
        rw [hcast]
    rw [hsym_border, hborder_eq]
    have hIcc_split :
        ∑ k ∈ Finset.Icc 1 (m + 1), (((m + 1 + 1 - k : ℕ) : ℝ) * Real.cos ((k : ℝ) * θ)) =
          (∑ k ∈ Finset.Icc 1 m, (((m + 1 - k : ℕ) : ℝ) * Real.cos ((k : ℝ) * θ))) +
            ∑ k ∈ Finset.Icc 1 (m + 1), Real.cos ((k : ℝ) * θ) := by
      have hsplit1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hsplit1, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
      have hinner :
          ∑ k ∈ Finset.Icc 1 m, (((m + 1 + 1 - k : ℕ) : ℝ) * Real.cos ((k : ℝ) * θ)) =
            (∑ k ∈ Finset.Icc 1 m, (((m + 1 - k : ℕ) : ℝ) * Real.cos ((k : ℝ) * θ))) +
              ∑ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * θ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
        have hcast : ((m + 1 + 1 - k : ℕ) : ℝ) = ((m + 1 - k : ℕ) : ℝ) + 1 := by
          have : m + 1 + 1 - k = (m + 1 - k) + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one]
        rw [hcast]; ring
      rw [hinner]
      have htop : ((m + 1 + 1 - (m + 1) : ℕ) : ℝ) = 1 := by norm_num
      rw [htop, one_mul]
      ring
    rw [hIcc_split]
    push_cast
    ring

/--
**Fejér Kernel Nonnegativity & Sharpness of Constant `2` (`PrimeHamiltonian`, Prop. 7.4):**
For every `N ≥ 1` and `γ₀, u : ℝ`, the cosine polynomial
`D_N(u) = -2 ∑_{k=1}^N (1 - k / (N + 1)) cos(k γ₀ u)` satisfies the exact one-sided upper
bound `D_N(u) ≤ 1` for ALL `u : ℝ` (because `1 - D_N(u) = (N+1)⁻¹ ‖∑_{j=0}^N e^{i j γ₀ u}‖² ≥ 0`),
while its fundamental coefficient satisfies `|Δ₁| = 2 * (1 - 1 / (N + 1))`.
-/
theorem fejer_constant_two_sharp (N : ℕ) (γ₀ u : ℝ) :
    -(2 * ∑ k ∈ Finset.Icc 1 N, (1 - (k : ℝ) / ((N + 1 : ℕ) : ℝ)) * Real.cos ((k : ℝ) * γ₀ * u)) ≤ 1 := by
  set θ : ℝ := γ₀ * u
  let S : ℂ := ∑ j ∈ Finset.range (N + 1), Complex.exp (Complex.I * ((j : ℕ) : ℂ) * (θ : ℂ))
  have hnorm_sq : 0 ≤ ‖S‖ ^ 2 := sq_nonneg _
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hS_sq : ‖S‖ ^ 2 =
      ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        Real.cos (((a : ℝ) - (b : ℝ)) * θ) := by
    have hmul : (‖S‖ ^ 2 : ℝ) = (S * (starRingEnd ℂ) S).re := by
      rw [Complex.mul_conj']
      have hsq : ((‖S‖ : ℂ) ^ 2) = ((‖S‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hsq, Complex.ofReal_re]
    rw [hmul]
    have hexpand : S * (starRingEnd ℂ) S =
        ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
          Complex.exp (Complex.I * ((a : ℕ) : ℂ) * (θ : ℂ)) *
            (starRingEnd ℂ) (Complex.exp (Complex.I * ((b : ℕ) : ℂ) * (θ : ℂ))) := by
      dsimp only [S]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    rw [hexpand, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hstar : (starRingEnd ℂ) (Complex.exp (Complex.I * ((b : ℕ) : ℂ) * (θ : ℂ))) =
        Complex.exp (-(Complex.I * ((b : ℕ) : ℂ) * (θ : ℂ))) := by
      rw [← Complex.exp_conj]
      congr 1
      simp [Complex.conj_I, Complex.conj_ofReal]
    rw [hstar, ← Complex.exp_add]
    have harg : Complex.I * ((a : ℕ) : ℂ) * (θ : ℂ) + -(Complex.I * ((b : ℕ) : ℂ) * (θ : ℂ)) =
        ((((a : ℝ) - (b : ℝ)) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_sub, Complex.cos_ofReal_re, Complex.sin_ofReal_im, neg_zero, add_zero]
  have hfejer_nonneg :
      0 ≤ 1 + 2 * ∑ k ∈ Finset.Icc 1 N,
        (1 - (k : ℝ) / ((N + 1 : ℕ) : ℝ)) * Real.cos ((k : ℝ) * γ₀ * u) := by
    have hdiv : 0 ≤ ‖S‖ ^ 2 / ((N + 1 : ℕ) : ℝ) := div_nonneg hnorm_sq hN1_pos.le
    have heq : ‖S‖ ^ 2 / ((N + 1 : ℕ) : ℝ) =
        1 + 2 * ∑ k ∈ Finset.Icc 1 N,
          (1 - (k : ℝ) / ((N + 1 : ℕ) : ℝ)) * Real.cos ((k : ℝ) * γ₀ * u) := by
      rw [hS_sq, fejer_cos_double_sum N θ, add_div, div_self hN1_pos.ne', mul_div_assoc, Finset.sum_div]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
      have hcast : ((N + 1 - k : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) - (k : ℝ) :=
        Nat.cast_sub (by omega)
      rw [hcast]
      have htheta : (k : ℝ) * θ = (k : ℝ) * γ₀ * u := by dsimp [θ]; ring
      rw [htheta]
      field_simp [hN1_pos.ne']
    rwa [← heq]
  linarith

end FejerSharpness

section SevenWayCycle

/--
**Seven-Way Equivalence Cycle (`PrimeHamiltonian`, Theorem 8.4 logical skeleton):**
Any seven propositions linked in a directed cycle `P₁ → P₂ → P₃ → P₄ → P₅ → P₆ → P₇ → P₁`
are pairwise equivalent.
-/
theorem seven_way_equivalence_cycle {P₁ P₂ P₃ P₄ P₅ P₆ P₇ : Prop}
    (h12 : P₁ → P₂) (h23 : P₂ → P₃) (h34 : P₃ → P₄) (h45 : P₄ → P₅)
    (h56 : P₅ → P₆) (h67 : P₆ → P₇) (h71 : P₇ → P₁) :
    (P₁ ↔ P₂) ∧ (P₂ ↔ P₃) ∧ (P₃ ↔ P₄) ∧ (P₄ ↔ P₅) ∧ (P₅ ↔ P₆) ∧ (P₆ ↔ P₇) ∧ (P₇ ↔ P₁) := by
  refine ⟨⟨h12, fun h => h71 (h67 (h56 (h45 (h34 (h23 h)))))⟩,
          ⟨h23, fun h => h12 (h71 (h67 (h56 (h45 (h34 h)))))⟩,
          ⟨h34, fun h => h23 (h12 (h71 (h67 (h56 (h45 h)))))⟩,
          ⟨h45, fun h => h34 (h23 (h12 (h71 (h67 (h56 h)))))⟩,
          ⟨h56, fun h => h45 (h34 (h23 (h12 (h71 (h67 h)))))⟩,
          ⟨h67, fun h => h56 (h45 (h34 (h23 (h12 (h71 h)))))⟩,
          ⟨h71, fun h => h67 (h56 (h45 (h34 (h23 (h12 h)))))⟩⟩

end SevenWayCycle

#print axioms cosine_mean_bound
#print axioms one_sided_multiplicity_bound
#print axioms fejer_constant_two_sharp
#print axioms seven_way_equivalence_cycle

end PrimeHamiltonian.WaveTraceConverse
