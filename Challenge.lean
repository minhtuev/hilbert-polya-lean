/-
-- DRAFT (uncompiled locally; Mathlib v4.36.0 / fc4f59e5)
Written without a local Lean toolchain; Mathlib names were checked against Mathlib v4.36.0
(`fc4f59e5`) source where noted; unproved target assertions remain clearly isolated.

Hilbert–Pólya target statements, importing only Mathlib (Comparator-style, like
leanprover-community/riemann-hypothesis/src/Challenge.lean).
-/
import Mathlib

open Complex MeasureTheory
open scoped Topology

namespace HilbertPolya

/-- Nontrivial zeros of ζ: zeros in the open critical strip. -/
def IsNontrivialZero (ρ : ℂ) : Prop :=
  riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

/-- Order of vanishing of ζ at ρ, as a natural number. -- VERIFY name: `analyticOrderNatAt` -/
noncomputable def zeroOrder (ρ : ℂ) : ℕ :=
  analyticOrderNatAt riemannZeta ρ

/-- The value μ(ρ) = 1 / (ρ (1 - ρ)). On the critical line ρ = 1/2 + iγ this is 1 / (1/4 + γ²);
it is real exactly when ρ is on the line or ρ is real. -/
noncomputable def mu (ρ : ℂ) : ℂ := 1 / (ρ * (1 - ρ))

/-- **Compact (resolvent) form.** `K` plays the role of (H² + 1/4)⁻¹: a compact self-adjoint,
injective operator whose nonzero eigenvalues are exactly the μ(ρ) over nontrivial zeros ρ, with
eigenspace dimension equal to the summed orders of the zeros mapping to that eigenvalue.
Because self-adjoint eigenvalues are real, any K satisfying this implies RH. -/
def IsHilbertPolyaCompact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (K : E →L[ℂ] E) : Prop :=
  IsCompactOperator K ∧ IsSelfAdjoint K ∧ LinearMap.ker (K : E →ₗ[ℂ] E) = ⊥ ∧
  ∀ μ : ℂ,
    (Module.End.HasEigenvalue (K : E →ₗ[ℂ] E) μ ↔ ∃ ρ, IsNontrivialZero ρ ∧ mu ρ = μ) ∧
    Module.finrank ℂ (Module.End.eigenspace (K : E →ₗ[ℂ] E) μ) =
      ∑ᶠ (ρ : ℂ) (_ : IsNontrivialZero ρ ∧ mu ρ = μ), zeroOrder ρ

/-- **Reduced compact (resolvent) form.** Same spectral set requirement as `IsHilbertPolyaCompact`
without the `finrank = ∑ᶠ zeroOrder` multiplicity clause, decoupling RH from the Simple Zeros
Conjecture (Obstruction O3b) for cyclic GNS-type operators. -/
def IsHilbertPolyaCompactReduced {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (K : E →L[ℂ] E) : Prop :=
  IsCompactOperator K ∧ IsSelfAdjoint K ∧ LinearMap.ker (K : E →ₗ[ℂ] E) = ⊥ ∧
  ∀ μ : ℂ,
    Module.End.HasEigenvalue (K : E →ₗ[ℂ] E) μ ↔ ∃ ρ, IsNontrivialZero ρ ∧ mu ρ = μ

theorem isHilbertPolyaCompactReduced_of_compact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {K : E →L[ℂ] E}
    (hK : IsHilbertPolyaCompact K) : IsHilbertPolyaCompactReduced K :=
  ⟨hK.1, hK.2.1, hK.2.2.1, fun μ => (hK.2.2.2 μ).1⟩

/-- **Unbounded point form.** `H` is a self-adjoint (H† = H, Mathlib `LinearPMap`) operator whose
eigenvalues are exactly the γ with 1/2 + iγ a nontrivial zero, with matching multiplicities, and whose
eigenvectors span a dense subspace (so there is no continuous spectrum). Mathlib has no `spectrum` for
`LinearPMap`, so point spectrum and completeness are stated directly. -/
def IsHilbertPolyaUnbounded {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (H : E →ₗ.[ℂ] E) : Prop :=
  IsSelfAdjoint H ∧
  (∀ γ : ℂ,
    (∃ x : H.domain, x ≠ 0 ∧ H x = γ • (x : E)) ↔ IsNontrivialZero (1 / 2 + γ * I)) ∧
  (∀ γ : ℂ,
    Module.finrank ℂ (LinearMap.ker (H.toFun - γ • H.domain.subtype)) =
      zeroOrder (1 / 2 + γ * I)) ∧
  Dense ((Submodule.span ℂ
    {v : E | ∃ (x : H.domain) (γ : ℂ), (x : E) = v ∧ v ≠ 0 ∧ H x = γ • v} : Submodule ℂ E)
    : Set E)

/-- M3 — the "cheat" theorem: SOME operator satisfies the compact form (a diagonal operator on ℓ²
built from the zeros). Expected proof ingredients: RH (riemann-hypothesis repo),
`IsCompact.inter_riemannZetaZeros_finite`, finiteness of zero orders. It is satisfiable, which is
why the naturality linter is required. -/
theorem exists_hilbertPolyaCompact :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (K : E →L[ℂ] E), IsHilbertPolyaCompact K := by
  sorry

private lemma tsum_alt_one_div_nat_add_one_cpow {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, (-1 : ℂ) ^ n / (n + 1 : ℂ) ^ s) = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  have hu : Summable fun n : ℕ => (1 : ℂ) / (n + 1 : ℂ) ^ s := by
    have h0 : Summable fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ s :=
      Complex.summable_one_div_nat_cpow.mpr hs
    exact (h0.comp_injective fun _ _ h => Nat.succ.inj h).congr fun n => by simp
  have hu_even : Summable fun k : ℕ => (1 : ℂ) / ((2 * k : ℕ) + 1 : ℂ) ^ s :=
    hu.comp_injective fun _ _ h => by omega
  have hu_odd : Summable fun k : ℕ => (1 : ℂ) / ((2 * k + 1 : ℕ) + 1 : ℂ) ^ s :=
    hu.comp_injective fun _ _ h => by omega
  have h_even_neg : ∀ k : ℕ, (-1 : ℂ) ^ (2 * k) = 1 := fun k => by
    rw [pow_mul, neg_one_sq, one_pow]
  have h_odd_neg : ∀ k : ℕ, (-1 : ℂ) ^ (2 * k + 1) = -1 := fun k => by
    rw [pow_succ, h_even_neg, one_mul]
  have h_alt_even : Summable fun k : ℕ => (-1 : ℂ) ^ (2 * k) / ((2 * k : ℕ) + 1 : ℂ) ^ s :=
    hu_even.congr fun k => by rw [h_even_neg]
  have h_alt_odd : Summable fun k : ℕ => (-1 : ℂ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) + 1 : ℂ) ^ s :=
    hu_odd.neg.congr fun k => by rw [h_odd_neg, neg_div]
  have h_split_alt :
      (∑' n : ℕ, (-1 : ℂ) ^ n / (n + 1 : ℂ) ^ s) =
        (∑' k : ℕ, (1 : ℂ) / ((2 * k : ℕ) + 1 : ℂ) ^ s) -
          ∑' k : ℕ, (1 : ℂ) / ((2 * k + 1 : ℕ) + 1 : ℂ) ^ s := by
    rw [← tsum_even_add_odd (f := fun n : ℕ => (-1 : ℂ) ^ n / (n + 1 : ℂ) ^ s)
        h_alt_even h_alt_odd, sub_eq_add_neg, ← tsum_neg]
    congr 1
    · exact tsum_congr fun k => by rw [h_even_neg]
    · exact tsum_congr fun k => by rw [h_odd_neg, neg_div]
  have h_split_u :
      (∑' n : ℕ, (1 : ℂ) / (n + 1 : ℂ) ^ s) =
        (∑' k : ℕ, (1 : ℂ) / ((2 * k : ℕ) + 1 : ℂ) ^ s) +
          ∑' k : ℕ, (1 : ℂ) / ((2 * k + 1 : ℕ) + 1 : ℂ) ^ s :=
    (tsum_even_add_odd (f := fun n : ℕ => (1 : ℂ) / (n + 1 : ℂ) ^ s) hu_even hu_odd).symm
  have h_odd_eq : ∀ k : ℕ,
      (1 : ℂ) / ((2 * k + 1 : ℕ) + 1 : ℂ) ^ s = (2 : ℂ) ^ (-s) * ((1 : ℂ) / (k + 1 : ℂ) ^ s) := by
    intro k
    have hcast : ((2 * k + 1 : ℕ) + 1 : ℂ) = ((2 : ℝ) : ℂ) * (((k + 1 : ℕ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
    push_cast
    rw [Complex.cpow_neg]
    ring
  have h_tsum_odd :
      (∑' k : ℕ, (1 : ℂ) / ((2 * k + 1 : ℕ) + 1 : ℂ) ^ s) =
        (2 : ℂ) ^ (-s) * ∑' k : ℕ, (1 : ℂ) / (k + 1 : ℂ) ^ s := by
    rw [← tsum_mul_left]
    exact tsum_congr h_odd_eq
  have h_two_pow : (2 : ℂ) * (2 : ℂ) ^ (-s) = (2 : ℂ) ^ (1 - s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one]
  have h_zeta : (∑' n : ℕ, (1 : ℂ) / (n + 1 : ℂ) ^ s) = riemannZeta s :=
    (zeta_eq_tsum_one_div_nat_add_one_cpow hs).symm
  rw [h_split_alt]
  have h_alg :
      (∑' k : ℕ, (1 : ℂ) / ((2 * k : ℕ) + 1 : ℂ) ^ s) -
          (∑' k : ℕ, (1 : ℂ) / ((2 * k + 1 : ℕ) + 1 : ℂ) ^ s) =
        (∑' n : ℕ, (1 : ℂ) / (n + 1 : ℂ) ^ s) -
          2 * ∑' k : ℕ, (1 : ℂ) / ((2 * k + 1 : ℕ) + 1 : ℂ) ^ s := by
    rw [h_split_u]; ring
  rw [h_alg, h_tsum_odd, ← mul_assoc, h_two_pow, h_zeta]
  ring

private lemma mellin_inv_exp_add_one_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t : ℝ => (((Real.exp t + 1)⁻¹ : ℝ) : ℂ)) s =
      Complex.Gamma s * (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  have hF_sum : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasSum (fun n : ℕ => (-1 : ℂ) ^ n * (Real.exp (-((n + 1 : ℕ) : ℝ) * t) : ℝ))
        (((Real.exp t + 1)⁻¹ : ℝ) : ℂ) := by
    intro t ht
    have hr_lt : ‖(-(Real.exp (-t) : ℂ))‖ < 1 := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    have hgeom := (hasSum_geometric_of_norm_lt_one hr_lt).mul_left (Real.exp (-t) : ℂ)
    have hterm : (fun n : ℕ => (Real.exp (-t) : ℂ) * (-(Real.exp (-t) : ℂ)) ^ n) =
        fun n : ℕ => (-1 : ℂ) ^ n * (Real.exp (-((n + 1 : ℕ) : ℝ) * t) : ℝ) := by
      funext n
      rw [neg_eq_neg_one_mul (Real.exp (-t) : ℂ), mul_pow, ← mul_assoc,
        mul_comm (Real.exp (-t) : ℂ), mul_assoc, ← pow_succ']
      congr 1
      norm_cast
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hlim : (Real.exp (-t) : ℂ) * (1 - -(Real.exp (-t) : ℂ))⁻¹ =
        (((Real.exp t + 1)⁻¹ : ℝ) : ℂ) := by
      rw [sub_neg_eq_add]
      have hreal : Real.exp (-t) * (1 + Real.exp (-t))⁻¹ = (Real.exp t + 1)⁻¹ := by
        rw [Real.exp_neg]
        have hexp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
        have h1 : 1 + (Real.exp t)⁻¹ ≠ 0 := by positivity
        have h2 : Real.exp t + 1 ≠ 0 := by positivity
        field_simp [hexp, h1, h2]
      exact_mod_cast hreal
    rwa [hterm, hlim] at hgeom
  have h_norm_sum : Summable fun n : ℕ => ‖(-1 : ℂ) ^ n‖ / ((n + 1 : ℕ) : ℝ) ^ s.re := by
    simp only [norm_pow, norm_neg, norm_one, one_pow, one_div]
    exact (Real.summable_nat_rpow_inv.mpr hs).comp_injective fun _ _ h => Nat.succ.inj h
  have h_mellin := hasSum_mellin (a := fun n : ℕ => (-1 : ℂ) ^ n)
    (p := fun n : ℕ => ((n + 1 : ℕ) : ℝ))
    (fun n => Or.inr (by positivity)) (by linarith) hF_sum h_norm_sum
  have h_tsum : mellin (fun t : ℝ => (((Real.exp t + 1)⁻¹ : ℝ) : ℂ)) s =
      Complex.Gamma s * ∑' n : ℕ, (-1 : ℂ) ^ n / (n + 1 : ℂ) ^ s := by
    rw [← h_mellin.tsum_eq, ← tsum_mul_left]
    congr 1 with n
    push_cast
    ring
  rw [h_tsum, tsum_alt_one_div_nat_add_one_cpow hs, mul_assoc]

/-- Non-vanishing of ζ on the open real unit interval `(0, 1)` (missing from Mathlib's
`Nonvanishing`, which covers `Re s ≥ 1`). Explicit dependency for
`riemannHypothesis_of_hilbertPolyaCompactReduced` and `riemannHypothesis_of_hilbertPolyaCompact`:
self-adjointness yields `(mu ρ).im = 0`, which gives `ρ.re = 1 / 2 ∨ ρ.im = 0`, and this lemma
rules out `ρ.im = 0` inside `0 < ρ.re < 1`. -/
theorem zeta_ne_zero_real_unit_interval (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 := by
  let F : ℝ → ℂ := fun t => (((Real.exp t + 1)⁻¹ : ℝ) : ℂ)
  have hF_pos : ∀ t : ℝ, 0 < Real.exp t + 1 := fun t => by positivity
  have hFc : LocallyIntegrableOn F (Set.Ioi 0) := by
    have hcont : Continuous F :=
      Complex.continuous_ofReal.comp ((Real.continuous_exp.add continuous_const).inv₀
        fun t => (hF_pos t).ne')
    exact hcont.locallyIntegrable.locallyIntegrableOn _
  have hF_top : F =O[Filter.atTop] fun t => Real.exp (-1 * t) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun t => ?_)
    rw [one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_one_mul, Real.exp_neg]
    simp only [F, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hF_pos t))]
    exact inv_anti₀ (Real.exp_pos t) (by linarith)
  have hF_bot : F =O[𝓝[>] (0 : ℝ)] fun t => t ^ (-(0 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 (eventually_nhdsWithin_of_forall fun t _ => ?_)
    simp only [F, neg_zero, Real.rpow_zero, norm_one, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hF_pos t))]
    exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos t])
  -- Analytic continuation on `U = {s : ℂ | 0 < s.re}` using `riemannZeta₁`.
  let U : Set ℂ := {s : ℂ | 0 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
    have hx' : 0 < x.re := hx
    have hy' : 0 < y.re := hy
    change 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp at hab; subst hab; simpa using hy'
    · nlinarith
  let g₁ : ℂ → ℂ := fun s => (s - 1) * mellin F s
  let g₂ : ℂ → ℂ := fun s => Complex.Gamma s * (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta₁ s
  have hg₁ : AnalyticOnNhd ℂ g₁ U := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hU_open
    have hm : DifferentiableAt ℂ (mellin F) s :=
      mellin_differentiableAt_of_isBigO_rpow_exp zero_lt_one hFc hF_top hF_bot hs
    exact ((differentiableAt_id.sub (differentiableAt_const 1)).mul hm).differentiableWithinAt
  have hg₂ : AnalyticOnNhd ℂ g₂ U := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hU_open
    have hs' : 0 < s.re := hs
    have hΓ : DifferentiableAt ℂ Complex.Gamma s := by
      refine Complex.differentiableAt_Gamma s fun m hm => ?_
      have hre : s.re = -(m : ℝ) := by simpa using congrArg Complex.re hm
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hpow : DifferentiableAt ℂ (fun z : ℂ => (1 : ℂ) - (2 : ℂ) ^ (1 - z)) s := by
      have h2 : (2 : ℂ) ≠ 0 := by norm_num
      have hcpow : DifferentiableAt ℂ (fun z : ℂ => (2 : ℂ) ^ (1 - z)) s :=
        (differentiableAt_const (1 : ℂ) |>.sub differentiableAt_id).const_cpow (Or.inl h2)
      exact (differentiableAt_const 1).sub hcpow
    exact ((hΓ.mul hpow).mul (differentiable_riemannZeta₁ s)).differentiableWithinAt
  have h_ev : g₁ =ᶠ[𝓝 (2 : ℂ)] g₂ := by
    have hV : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    refine Filter.eventually_of_mem hV fun s hs => ?_
    have hs1 : s ≠ 1 := fun h => by simp [h] at hs
    simp only [g₁, g₂, F]
    rw [mellin_inv_exp_add_one_eq_of_one_lt_re hs, riemannZeta_eq_inv_sub_mul hs1]
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hsub]
  have h_eqOn : Set.EqOn g₁ g₂ U :=
    hg₁.eqOn_of_preconnected_of_eventuallyEq hg₂ hU_pre (by simp [U] : (2 : ℂ) ∈ U) h_ev
  -- Evaluate at `s = (σ : ℂ)` and rule out `riemannZeta (σ : ℂ) = 0`.
  intro hζ
  have hσ_mem : (σ : ℂ) ∈ U := by simpa [U] using h0
  have hσ_ne1 : (σ : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hζ₁ : riemannZeta₁ (σ : ℂ) = 0 := by
    have h := riemannZeta_eq_inv_sub_mul hσ_ne1
    rw [hζ] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (sub_ne_zero.mpr hσ_ne1))
  have hm_zero : mellin F (σ : ℂ) = 0 := by
    have h := h_eqOn hσ_mem
    simp only [g₁, g₂, hζ₁, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hσ_ne1)
  -- Show `(mellin F (σ : ℂ)).re > 0`, contradiction!
  let fℝ : ℝ → ℝ := fun t => t ^ (σ - 1) * (Real.exp t + 1)⁻¹
  have hconv : MellinConvergent F (σ : ℂ) :=
    mellinConvergent_of_isBigO_rpow_exp zero_lt_one hFc hF_top hF_bot (by simpa using h0)
  have h_ptwise : ∀ t ∈ Set.Ioi (0 : ℝ), ((t : ℂ) ^ ((σ : ℂ) - 1) • F t).re = fℝ t := by
    intro t (ht : 0 < t)
    simp only [F, fℝ, smul_eq_mul]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht.le,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hfℝ_int : IntegrableOn fℝ (Set.Ioi 0) :=
    hconv.re.congr_fun h_ptwise measurableSet_Ioi
  have h_re : (mellin F (σ : ℂ)).re = ∫ t in Set.Ioi (0 : ℝ), fℝ t := by
    rw [mellin]
    change Complex.reCLM (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((σ : ℂ) - 1) • F t) =
      ∫ t in Set.Ioi (0 : ℝ), fℝ t
    rw [← Complex.reCLM.integral_comp_comm hconv]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => h_ptwise t ht
  let c : ℝ := (2 : ℝ) ^ (σ - 1) * (Real.exp 2 + 1)⁻¹
  have hc_pos : 0 < c := by positivity
  have h_int_pos : 0 < ∫ t in Set.Ioi (0 : ℝ), fℝ t := by
    have h_sub : Set.Ioo (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun t ht => lt_trans zero_lt_one ht.1
    have h1_le : ∫ t in Set.Ioo (1 : ℝ) 2, c ≤ ∫ t in Set.Ioo (1 : ℝ) 2, fℝ t := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) (hfℝ_int.mono_set h_sub)
        measurableSet_Ioo fun t ht => ?_
      have ht0 : 0 < t := lt_trans zero_lt_one ht.1
      have hpow : (2 : ℝ) ^ (σ - 1) ≤ t ^ (σ - 1) :=
        Real.rpow_le_rpow_of_nonpos ht0 ht.2.le (by linarith)
      have hexp : (Real.exp 2 + 1)⁻¹ ≤ (Real.exp t + 1)⁻¹ :=
        inv_anti₀ (hF_pos t) (by linarith [Real.exp_le_exp.mpr ht.2.le])
      exact mul_le_mul hpow hexp (by positivity) (by positivity)
    have h2_le : ∫ t in Set.Ioo (1 : ℝ) 2, fℝ t ≤ ∫ t in Set.Ioi (0 : ℝ), fℝ t := by
      refine setIntegral_mono_set hfℝ_int ?_ h_sub.eventuallySubset
      exact (ae_restrict_iff' measurableSet_Ioi).mpr <| Filter.Eventually.of_forall fun t ht =>
        mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (inv_nonneg.mpr (hF_pos t).le)
    have h_const : ∫ _ in Set.Ioo (1 : ℝ) 2, c = c := by
      simp
      ring
    linarith
  rw [hm_zero, Complex.zero_re] at h_re
  linarith

/-- Sanity check: the reduced compact form implies RH for zeros in the strip,
combining real self-adjoint eigenvalues with `zeta_ne_zero_real_unit_interval`. -/
theorem riemannHypothesis_of_hilbertPolyaCompactReduced {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (K : E →L[ℂ] E)
    (hK : IsHilbertPolyaCompactReduced K) (ρ : ℂ) (hρ : IsNontrivialZero ρ) :
    ρ.re = 1 / 2 := by
  have h_eig : Module.End.HasEigenvalue (K : E →ₗ[ℂ] E) (mu ρ) :=
    (hK.2.2.2 (mu ρ)).2 ⟨ρ, hρ, rfl⟩
  have h_alt : ρ.re = 1 / 2 ∨ ρ.im = 0 := by
    obtain ⟨v, hv⟩ := h_eig.exists_hasEigenvector
    have hKv : K v = mu ρ • v := hv.apply_eq_smul
    have hsym : (K : E →ₗ[ℂ] E).IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hK.2.1
    have hinner : inner ℂ (K v) v = inner ℂ v (K v) := hsym v v
    rw [hKv, inner_smul_left, inner_smul_right] at hinner
    have hv0 : inner ℂ v v ≠ (0 : ℂ) := fun h => hv.2 (inner_self_eq_zero.mp h)
    have hconj : starRingEnd ℂ (mu ρ) = mu ρ := mul_right_cancel₀ hv0 hinner
    have hmu_im : (mu ρ).im = 0 := Complex.conj_eq_iff_im.mp hconj
    have hprod_ne : ρ * (1 - ρ) ≠ 0 := by
      refine mul_ne_zero ?_ ?_
      · intro h0; have := congrArg Complex.re h0; simp at this; linarith [hρ.2.1]
      · intro h1; have := congrArg Complex.re (sub_eq_zero.mp h1); simp at this; linarith [hρ.2.2]
    have hprod_im : (ρ * (1 - ρ)).im = 0 := by
      have hinv : (mu ρ)⁻¹ = ρ * (1 - ρ) := by simp [mu]
      rw [← hinv, Complex.inv_im, hmu_im, neg_zero, zero_div]
    have hfac : ρ.im * (1 - 2 * ρ.re) = 0 := by
      have hcalc : (ρ * (1 - ρ)).im = ρ.im * (1 - 2 * ρ.re) := by
        simp [Complex.mul_im, Complex.sub_re, Complex.sub_im]; ring
      linarith
    rcases mul_eq_zero.mp hfac with him | hre
    · exact Or.inr him
    · exact Or.inl (by linarith)
  rcases h_alt with hre | him
  · exact hre
  · exfalso
    have hρ_real : ρ = (ρ.re : ℂ) := Complex.ext (by simp) (by simpa using him)
    exact zeta_ne_zero_real_unit_interval ρ.re hρ.2.1 hρ.2.2 (hρ_real ▸ hρ.1)

/-- Sanity check: the compact form implies RH for zeros in the strip
(depends on `zeta_ne_zero_real_unit_interval` via `riemannHypothesis_of_hilbertPolyaCompactReduced`). -/
theorem riemannHypothesis_of_hilbertPolyaCompact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (K : E →L[ℂ] E) (hK : IsHilbertPolyaCompact K)
    (ρ : ℂ) (hρ : IsNontrivialZero ρ) : ρ.re = 1 / 2 :=
  riemannHypothesis_of_hilbertPolyaCompactReduced K (isHilbertPolyaCompactReduced_of_compact hK) ρ hρ

end HilbertPolya
