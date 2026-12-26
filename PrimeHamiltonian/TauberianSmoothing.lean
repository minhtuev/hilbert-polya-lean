import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Second-Order Poisson Tauberian Kernel & Asymptotic Inversion (`PrimeHamiltonian`, Prop. 5.6)

This module formalizes the Tauberian smoothing-removal kernel and Riemann–von Mangoldt
derivative inversion from Proposition 5.6 of
*A Banded Prime-Form Hilbert–Pólya Operator as a Spectral Corollary of the Riemann Hypothesis*:

1. **Second-Order Kernel Identity:** For the Poisson kernel `P_σ(v) = σ / (π (σ² + v²))`,
   `2 P₁(v) - P₂(v) = 6 / (π (1 + v²) (4 + v²)) > 0` (even and strictly positive).
2. **Cumulative Error Kernel `L(u)`:** Defined explicitly via `Real.arctan`:
   `L(u) = (if 0 < u then 1 else if u = 0 then 1/2 else 0) - (1/2 + (2/π) arctan u - (1/π) arctan (u/2))`.
   - `L` is **strictly odd**: `L(-u) = -L(u)` for all `u : ℝ` (so `-L(-v)` sums to `0` against
     any symmetric spectral measure `∑ (δ_λ + δ_{-λ})`).
   - Exact derivative on `u > 0`: `L'(u) = -(2 P₁(u) - P₂(u)) = -6 / (π (1 + u²)(4 + u²))`.
   - **Cubic tail decay:** For all `u > 0`, `0 ≤ L(u) ≤ 2 / (π u³)`.
3. **Asymptotic Counting Derivative (`Ψ₀`):** For `Ψ₀(T) = (T / (2π)) log (T / (2π e))`,
   `HasDerivAt Ψ₀ ((1 / (2π)) * log (T / (2π))) T` for every `T > 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology

namespace PrimeHamiltonian.TauberianSmoothing

/-- Poisson kernel `P_σ(v) = σ / (π (σ² + v²))`. -/
noncomputable def poissonKernel (σ v : ℝ) : ℝ :=
  σ / (Real.pi * (σ ^ 2 + v ^ 2))

/-- Second-order smoothing kernel `P(v) = 2 P₁(v) - P₂(v)`. -/
noncomputable def secondOrderKernel (v : ℝ) : ℝ :=
  2 * poissonKernel 1 v - poissonKernel 2 v

/--
**Exact Second-Order Kernel Identity (`PrimeHamiltonian`, Prop. 5.6):**
`2 P₁(v) - P₂(v) = 6 / (π (1 + v²) (4 + v²))`.
-/
theorem secondOrderKernel_eq (v : ℝ) :
    secondOrderKernel v = 6 / (Real.pi * (1 + v ^ 2) * (4 + v ^ 2)) := by
  unfold secondOrderKernel poissonKernel
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h1 : (1 : ℝ) ^ 2 + v ^ 2 ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ 2 + v ^ 2 ≠ 0 := by positivity
  have h1' : (1 : ℝ) + v ^ 2 ≠ 0 := by positivity
  have h4' : (4 : ℝ) + v ^ 2 ≠ 0 := by positivity
  field_simp [hpi, h1, h2, h1', h4']
  ring

lemma secondOrderKernel_pos (v : ℝ) : 0 < secondOrderKernel v := by
  rw [secondOrderKernel_eq]
  have hpi := Real.pi_pos
  positivity

/-- Cumulative Tauberian error kernel `L(u)` (`PrimeHamiltonian`, Prop. 5.6). -/
noncomputable def tauberianErrorL (u : ℝ) : ℝ :=
  (if 0 < u then (1 : ℝ) else if u = 0 then (1 / 2 : ℝ) else 0) -
    (1 / 2 + (2 / Real.pi) * Real.arctan u - (1 / Real.pi) * Real.arctan (u / 2))

/-- **Exact Oddness of `L` (`PrimeHamiltonian`, Prop. 5.6):** `L(-u) = -L(u)` for all `u : ℝ`. -/
theorem tauberianErrorL_neg (u : ℝ) : tauberianErrorL (-u) = -tauberianErrorL u := by
  unfold tauberianErrorL
  have hneg_div : (-u) / 2 = -(u / 2) := neg_div 2 u
  rw [hneg_div, Real.arctan_neg, Real.arctan_neg]
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · have hpos : 0 < -u := neg_pos.mpr hlt
    have hnot1 : ¬ (0 < u) := not_lt.mpr hlt.le
    have hne : u ≠ 0 := hlt.ne
    simp only [hpos, hnot1, hne, ite_true, ite_false]
    ring
  · simp
  · have hnot1 : ¬ (0 < -u) := by linarith
    have hne : -u ≠ 0 := by linarith
    simp only [hgt, hnot1, hne, ite_true, ite_false]
    ring

/-- Symmetric spectral cancellation: `L(-λ) + L(λ) = 0`. -/
theorem symmetric_measure_cancellation (lam : ℝ) :
    tauberianErrorL (-lam) + tauberianErrorL lam = 0 := by
  rw [tauberianErrorL_neg]; ring

/-- Closed-form expression for `L(u)` on `u > 0`. -/
lemma tauberianErrorL_of_pos {u : ℝ} (hu : 0 < u) :
    tauberianErrorL u = 1 / 2 - (2 / Real.pi) * Real.arctan u + (1 / Real.pi) * Real.arctan (u / 2) := by
  unfold tauberianErrorL
  simp only [hu, ite_true]
  ring

/-- Limit `L(u) → 0` as `u → +∞`. -/
lemma tauberianErrorL_tendsto_zero : Tendsto tauberianErrorL atTop (nhds 0) := by
  have hhalf : Tendsto (fun u : ℝ => u / 2) atTop atTop :=
    Filter.Tendsto.atTop_div_const (by norm_num) tendsto_id
  have h1 : Tendsto (fun u : ℝ => Real.arctan u) atTop (nhds (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have h2 : Tendsto (fun u : ℝ => Real.arctan (u / 2)) atTop (nhds (Real.pi / 2)) :=
    h1.comp hhalf
  have hcomb :
      Tendsto (fun u : ℝ => 1 / 2 - (2 / Real.pi) * Real.arctan u + (1 / Real.pi) * Real.arctan (u / 2))
        atTop (nhds (1 / 2 - (2 / Real.pi) * (Real.pi / 2) + (1 / Real.pi) * (Real.pi / 2))) :=
    ((tendsto_const_nhds.sub (tendsto_const_nhds.mul h1)).add (tendsto_const_nhds.mul h2))
  have hval : 1 / 2 - (2 / Real.pi) * (Real.pi / 2) + (1 / Real.pi) * (Real.pi / 2) = 0 := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
    ring
  rw [hval] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  exact (tauberianErrorL_of_pos hu).symm

/-- Exact derivative of `L(u)` on `u > 0`: `L'(u) = -secondOrderKernel u`. -/
lemma hasDerivAt_tauberianErrorL_of_pos {u : ℝ} (hu : 0 < u) :
    HasDerivAt tauberianErrorL (-secondOrderKernel u) u := by
  have hd1 : HasDerivAt (fun x : ℝ => Real.arctan x) (1 / (1 + u ^ 2)) u :=
    Real.hasDerivAt_arctan u
  have hd2 : HasDerivAt (fun x : ℝ => Real.arctan (x / 2))
      ((1 / (1 + (u / 2) ^ 2)) * (1 / 2)) u := by
    have hdiv : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) u := by
      simpa using (hasDerivAt_id u).div_const (2 : ℝ)
    exact (Real.hasDerivAt_arctan (u / 2)).comp u hdiv
  have hd : HasDerivAt
      (fun x : ℝ => 1 / 2 - (2 / Real.pi) * Real.arctan x + (1 / Real.pi) * Real.arctan (x / 2))
      (0 - (2 / Real.pi) * (1 / (1 + u ^ 2)) + (1 / Real.pi) * ((1 / (1 + (u / 2) ^ 2)) * (1 / 2))) u :=
    ((hasDerivAt_const u (1 / 2 : ℝ)).sub (hd1.const_mul (2 / Real.pi))).add
      (hd2.const_mul (1 / Real.pi))
  have heq_deriv :
      0 - (2 / Real.pi) * (1 / (1 + u ^ 2)) + (1 / Real.pi) * ((1 / (1 + (u / 2) ^ 2)) * (1 / 2)) =
        -secondOrderKernel u := by
    rw [secondOrderKernel_eq]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have h1 : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
    have h4 : (4 : ℝ) + u ^ 2 ≠ 0 := by positivity
    have h2 : (1 : ℝ) + (u / 2) ^ 2 ≠ 0 := by positivity
    field_simp [hpi, h1, h4, h2]
    ring
  rw [heq_deriv] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_nhds_iff.mpr ⟨Set.Ioi 0, fun x hx => tauberianErrorL_of_pos hx,
    isOpen_Ioi, hu⟩] with x hx
  exact hx

/--
**Cubic Tail Decay of `L(u)` (`PrimeHamiltonian`, Prop. 5.6):**
For every `u > 0`, `0 ≤ L(u) ≤ 2 / (π u³)`.
-/
theorem tauberianErrorL_cubic_tail {u : ℝ} (hu : 0 < u) :
    0 ≤ tauberianErrorL u ∧ tauberianErrorL u ≤ 2 / (Real.pi * u ^ 3) := by
  have hL_anti : AntitoneOn tauberianErrorL (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact fun x hx => (hasDerivAt_tauberianErrorL_of_pos hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      exact (hasDerivAt_tauberianErrorL_of_pos hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hasDerivAt_tauberianErrorL_of_pos hx).deriv]
      linarith [secondOrderKernel_pos x]
  have hL_nonneg : 0 ≤ tauberianErrorL u := by
    have hlt : ∀ᶠ x in atTop, tauberianErrorL x ≤ tauberianErrorL u := by
      filter_upwards [eventually_ge_atTop u] with x hx
      exact hL_anti hu (lt_of_lt_of_le hu hx) hx
    exact le_of_tendsto tauberianErrorL_tendsto_zero hlt
  let g : ℝ → ℝ := fun x => 2 / (Real.pi * x ^ 3) - tauberianErrorL x
  have hg_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt g (-(6 / (Real.pi * x ^ 4)) + secondOrderKernel x) x := by
    intro x hx
    have hpow : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    have hden : HasDerivAt (fun t : ℝ => Real.pi * t ^ 3) (Real.pi * (3 * x ^ 2)) x :=
      hpow.const_mul Real.pi
    have hne : Real.pi * x ^ 3 ≠ 0 := by have := Real.pi_pos; positivity
    have hinv0 : HasDerivAt (fun t : ℝ => 2 / (Real.pi * t ^ 3))
        ((0 * (Real.pi * x ^ 3) - 2 * (Real.pi * (3 * x ^ 2))) / (Real.pi * x ^ 3) ^ 2) x :=
      (hasDerivAt_const x (2 : ℝ)).div hden hne
    have hsimp : (0 * (Real.pi * x ^ 3) - 2 * (Real.pi * (3 * x ^ 2))) / (Real.pi * x ^ 3) ^ 2 =
        -(6 / (Real.pi * x ^ 4)) := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hxne : x ≠ 0 := hx.ne'
      field_simp [hpi, hxne]
      ring
    have hinv : HasDerivAt (fun t : ℝ => 2 / (Real.pi * t ^ 3)) (-(6 / (Real.pi * x ^ 4))) x :=
      hinv0.congr_deriv hsimp
    have hsub := hinv.sub (hasDerivAt_tauberianErrorL_of_pos hx)
    exact hsub.congr_deriv (by ring)
  have hg_anti : AntitoneOn g (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      exact (hg_deriv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      have hx0 : 0 < x := hx
      rw [(hg_deriv x hx0).deriv, secondOrderKernel_eq]
      have hpi := Real.pi_pos
      have hlt : Real.pi * x ^ 4 ≤ Real.pi * (1 + x ^ 2) * (4 + x ^ 2) := by
        nlinarith [sq_nonneg x]
      have hdiv : 6 / (Real.pi * (1 + x ^ 2) * (4 + x ^ 2)) ≤ 6 / (Real.pi * x ^ 4) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hlt
      linarith
  have hg_tendsto : Tendsto g atTop (nhds 0) := by
    have hcub : Tendsto (fun x : ℝ => 2 / (Real.pi * x ^ 3)) atTop (nhds 0) := by
      have hx3 : Tendsto (fun x : ℝ => Real.pi * x ^ 3) atTop atTop :=
        Filter.Tendsto.const_mul_atTop Real.pi_pos (tendsto_pow_atTop (by norm_num))
      exact tendsto_const_nhds.div_atTop hx3
    simpa [g] using hcub.sub tauberianErrorL_tendsto_zero
  have hg_nonneg : 0 ≤ g u := by
    have hlt : ∀ᶠ x in atTop, g x ≤ g u := by
      filter_upwards [eventually_ge_atTop u] with x hx
      exact hg_anti hu (lt_of_lt_of_le hu hx) hx
    exact le_of_tendsto hg_tendsto hlt
  exact ⟨hL_nonneg, by dsimp [g] at hg_nonneg; linarith⟩

/-- Main Riemann–von Mangoldt smooth counting term `Ψ₀(T) = (T / (2π)) log (T / (2π e))`. -/
noncomputable def rvmMainTerm (T : ℝ) : ℝ :=
  (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1))

/--
**Derivative of `Ψ₀(T)` (`PrimeHamiltonian`, Prop. 5.6):**
For every `T > 0`, `HasDerivAt rvmMainTerm ((1 / (2π)) * log (T / (2π))) T`.
-/
theorem hasDerivAt_rvmMainTerm {T : ℝ} (hT : 0 < T) :
    HasDerivAt rvmMainTerm ((1 / (2 * Real.pi)) * Real.log (T / (2 * Real.pi))) T := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have harg : T / (2 * Real.pi * Real.exp 1) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t / (2 * Real.pi)) (1 / (2 * Real.pi)) T := by
    simpa using (hasDerivAt_id T).div_const (2 * Real.pi)
  have h2 : HasDerivAt (fun t : ℝ => t / (2 * Real.pi * Real.exp 1))
      (1 / (2 * Real.pi * Real.exp 1)) T := by
    simpa using (hasDerivAt_id T).div_const (2 * Real.pi * Real.exp 1)
  have hlog : HasDerivAt (fun t : ℝ => Real.log (t / (2 * Real.pi * Real.exp 1)))
      ((1 / (2 * Real.pi * Real.exp 1)) / (T / (2 * Real.pi * Real.exp 1))) T :=
    h2.log harg
  have hprod := h1.mul hlog
  have hlog_eq : Real.log (T / (2 * Real.pi * Real.exp 1)) = Real.log (T / (2 * Real.pi)) - 1 := by
    have hdiv : T / (2 * Real.pi * Real.exp 1) = (T / (2 * Real.pi)) / Real.exp 1 := by ring
    rw [hdiv, Real.log_div (by positivity) he.ne', Real.log_exp]
  have hsimp :
      1 / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) +
        T / (2 * Real.pi) * ((1 / (2 * Real.pi * Real.exp 1)) / (T / (2 * Real.pi * Real.exp 1))) =
      (1 / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) := by
    rw [hlog_eq]
    field_simp [hpi.ne', he.ne', hT.ne']
    ring
  exact hprod.congr_deriv hsimp

#print axioms secondOrderKernel_eq
#print axioms tauberianErrorL_neg
#print axioms tauberianErrorL_cubic_tail
#print axioms hasDerivAt_rvmMainTerm

end PrimeHamiltonian.TauberianSmoothing
