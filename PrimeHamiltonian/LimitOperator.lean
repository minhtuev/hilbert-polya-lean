import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic

/-!
# Infinite-Dimensional Limit Operator, Bandwidth Preservation & Finite-Section Rule (`PrimeHamiltonian`, §5)

This module formalizes the infinite-dimensional limit operator properties from Section 5
(Propositions 5.1, 5.2, and 5.4) of *A Banded Prime-Form Hilbert–Pólya Operator as a Spectral
Corollary of the Riemann Hypothesis*:

1. **Summable Cauchy Limit of Banded Positive Contractions (Prop. 5.1):**
   On `HalfLine := lp (fun _ : ℕ => ℂ) 2`, if a sequence of operators `X : ℕ → HalfLine →L[ℂ] HalfLine`
   satisfies `IsSelfAdjoint (X n)`, positivity `0 ≤ (⟪u, X n u⟫_ℂ).re`, contraction `‖X n‖ ≤ 1`,
   uniform bandwidth `≤ 4` (`|i - j| > 4 → ⟪e_i, X n e_j⟫_ℂ = 0`), and summable increments
   `‖X (n+1) - X n‖ ≤ v n` (`Summable v`), then `X n` converges in operator norm to a unique
   limit `X_∞ : HalfLine →L[ℂ] HalfLine` that is self-adjoint, positive, a contraction, and
   retains exact **bandwidth `≤ 4`**.
2. **Exact Finite-Section Eigenvalue Rule (Prop. 5.4):**
   For a symmetric operator `A` on an inner product space with an orthogonal projection `P_W`
   onto a subspace `W` (representing `ran P_{m+4}`) and an `A`-invariant subspace `L ⊆ W`:
   - Every eigenvector `v ∈ L` of `A` with eigenvalue `λ` is an exact eigenvector of the
     finite compression `P_W A P_W` with the identical eigenvalue `λ`.
   - Conversely, if every `w ∈ W` orthogonal to `L` satisfies the Rayleigh lower bound
     `u * ‖w‖² ≤ (⟪w, A w⟫_ℂ).re`, then EVERY eigenvector `x ∈ W` of `P_W A P_W` with
     eigenvalue `λ < u` automatically lies in `L` and is an exact eigenvector of `A`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology
open scoped InnerProductSpace ENNReal

namespace PrimeHamiltonian.LimitOperator

section BandedLimit

/-- Standard Hilbert space `ℓ²(ℕ, ℂ)`. -/
noncomputable abbrev HalfLine := lp (fun _ : ℕ => ℂ) 2

/-- Standard orthonormal basis vector `e_k` in `HalfLine`. -/
noncomputable def stdBasis (k : ℕ) : HalfLine :=
  lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ)

/-- Any sequence in a complete normed space with summable increments `‖x(n+1) - x n‖ ≤ v n`
is Cauchy and converges to a limit. -/
lemma tendsto_of_summable_increments {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    (x : ℕ → X) (v : ℕ → ℝ) (hv : Summable v)
    (hstep : ∀ n : ℕ, ‖x (n + 1) - x n‖ ≤ v n) :
    ∃ x_inf : X, Tendsto x atTop (nhds x_inf) := by
  have hdist : ∀ n : ℕ, dist (x n) (x (n + 1)) ≤ v n := by
    intro n
    rw [dist_comm, dist_eq_norm]
    exact hstep n
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable v hdist hv)

/--
**Infinite-Dimensional Banded Positive Contraction Limit (`PrimeHamiltonian`, Prop. 5.1):**
If `X : ℕ → HalfLine →L[ℂ] HalfLine` is a sequence of self-adjoint positive contractions of
uniform bandwidth `≤ 4` with summable operator-norm increments, then `X n` converges in
operator norm to a limit `X_inf` which is self-adjoint, positive, contractive (`‖X_inf‖ ≤ 1`),
and preserves exact bandwidth `≤ 4`.
-/
theorem limit_operator_of_banded_cauchy (X : ℕ → HalfLine →L[ℂ] HalfLine)
    (v : ℕ → ℝ) (hv : Summable v)
    (hstep : ∀ n : ℕ, ‖X (n + 1) - X n‖ ≤ v n)
    (hsa : ∀ n : ℕ, IsSelfAdjoint (X n))
    (hpos : ∀ n : ℕ, ∀ u : HalfLine, 0 ≤ (⟪u, X n u⟫_ℂ).re)
    (hnorm : ∀ n : ℕ, ‖X n‖ ≤ 1)
    (hband : ∀ n i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, X n (stdBasis j)⟫_ℂ = 0) :
    ∃ X_inf : HalfLine →L[ℂ] HalfLine,
      Tendsto X atTop (nhds X_inf) ∧
      IsSelfAdjoint X_inf ∧
      (∀ u : HalfLine, 0 ≤ (⟪u, X_inf u⟫_ℂ).re) ∧
      ‖X_inf‖ ≤ 1 ∧
      (∀ i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
        ⟪stdBasis i, X_inf (stdBasis j)⟫_ℂ = 0) := by
  obtain ⟨X_inf, hlim⟩ := tendsto_of_summable_increments X v hv hstep
  have heval : ∀ u : HalfLine, Tendsto (fun n => X n u) atTop (nhds (X_inf u)) :=
    fun u => ((ContinuousLinearMap.apply ℂ HalfLine u).continuous.tendsto X_inf).comp hlim
  have hinner_lim : ∀ u w : HalfLine,
      Tendsto (fun n => ⟪u, X n w⟫_ℂ) atTop (nhds ⟪u, X_inf w⟫_ℂ) :=
    fun u w => (continuous_const.inner continuous_id).continuousAt.tendsto.comp (heval w)
  have hinner_lim_left : ∀ u w : HalfLine,
      Tendsto (fun n => ⟪X n u, w⟫_ℂ) atTop (nhds ⟪X_inf u, w⟫_ℂ) :=
    fun u w => (continuous_id.inner continuous_const).continuousAt.tendsto.comp (heval u)
  refine ⟨X_inf, hlim, ?_, ?_, ?_, ?_⟩
  · -- Self-adjointness preserved in norm limit
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u w
    have hsym_n : ∀ n : ℕ, ⟪X n u, w⟫_ℂ = ⟪u, X n w⟫_ℂ := fun n =>
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hsa n)) u w
    have h1 := hinner_lim_left u w
    have h2 := hinner_lim u w
    exact tendsto_nhds_unique h1 (h2.congr fun n => (hsym_n n).symm)
  · -- Positivity preserved in norm limit
    intro u
    have hre : Tendsto (fun n => (⟪u, X n u⟫_ℂ).re) atTop (nhds (⟪u, X_inf u⟫_ℂ).re) :=
      (Complex.continuous_re.tendsto _).comp (hinner_lim u u)
    exact ge_of_tendsto' hre fun n => hpos n u
  · -- Contraction bound `‖X_inf‖ ≤ 1`
    have hn : Tendsto (fun n => ‖X n‖) atTop (nhds ‖X_inf‖) :=
      (continuous_norm.tendsto X_inf).comp hlim
    exact le_of_tendsto' hn hnorm
  · -- Bandwidth `≤ 4` preserved in norm limit
    intro i j hij
    have h1 := hinner_lim (stdBasis i) (stdBasis j)
    have hzero : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (nhds 0) := tendsto_const_nhds
    exact tendsto_nhds_unique h1 (hzero.congr fun n => (hband n i j hij).symm)

end BandedLimit

section FiniteSectionRule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/--
**Exact Finite-Section Eigenvalue Inclusion (`PrimeHamiltonian`, Prop. 5.4, Part 1):**
If `P : H →L[ℂ] H` is a projection onto `W` (`∀ w ∈ L, P w = w`) and `L` is `A`-invariant
(`∀ v ∈ L, A v ∈ L`), then every eigenvector `v ∈ L` of `A` with eigenvalue `λ` is an exact
eigenvector of the compressed finite section `P * A * P` with the exact same eigenvalue `λ`.
-/
theorem finite_section_preserves_reducing_eigenvector (A P : H →L[ℂ] H)
    (L : Submodule ℂ H) (hPL : ∀ v ∈ L, P v = v)
    {v : H} (hvL : v ∈ L) {lam : ℂ} (heig : A v = lam • v) :
    (P * A * P) v = lam • v := by
  change P (A (P v)) = lam • v
  rw [hPL v hvL, heig, map_smul, hPL v hvL]

/--
**Exact Finite-Section Converse Below the Tail Gap (`PrimeHamiltonian`, Prop. 5.4, Part 2):**
Suppose `P` is a self-adjoint operator, `L` is an `A`-invariant subspace fixed by `P`
(`∀ v ∈ L, P v = v`), and on `ran P ∩ L⊥` the real quadratic form of `A` is bounded below by `u`:
`∀ w, P w = w → (∀ v ∈ L, ⟪v, w⟫_ℂ = 0) → u * ‖w‖² ≤ (⟪w, A w⟫_ℂ).re`.
If `x = x_L + x_perp` lies in `ran P` with `x_L ∈ L`, `x_perp ∈ ran P ∩ L⊥`, and `(P * A * P) x = λ • x`
for a real eigenvalue `λ < u`, then `x_perp = 0`, so `x = x_L ∈ L` and `A x = λ • x`!
-/
theorem finite_section_eigenvector_below_gap (A P : H →L[ℂ] H)
    (hPsym : ∀ x y : H, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ)
    (L : Submodule ℂ H) (hPL : ∀ v ∈ L, P v = v) (hAL : ∀ v ∈ L, A v ∈ L)
    {u lam : ℝ} (hlam : lam < u)
    (hgap : ∀ w : H, P w = w → (∀ v ∈ L, ⟪v, w⟫_ℂ = 0) →
      u * ‖w‖ ^ 2 ≤ (⟪w, A w⟫_ℂ).re)
    {x xL xP : H} (hx : x = xL + xP) (hxL : xL ∈ L)
    (hxP_ran : P xP = xP) (hxP_orth : ∀ v ∈ L, ⟪v, xP⟫_ℂ = 0)
    (heig : (P * A * P) x = (lam : ℂ) • x) :
    xP = 0 ∧ x ∈ L ∧ A x = (lam : ℂ) • x := by
  have hPx : P x = x := by
    rw [hx, map_add, hPL xL hxL, hxP_ran]
  have hinner_eq : ⟪xP, A xP⟫_ℂ = (lam : ℂ) * ⟪xP, xP⟫_ℂ := by
    have h1 : ⟪xP, (P * A * P) x⟫_ℂ = (lam : ℂ) * ⟪xP, x⟫_ℂ := by
      rw [heig, inner_smul_right]
    have h2 : ⟪xP, (P * A * P) x⟫_ℂ = ⟪xP, A x⟫_ℂ := by
      change ⟪xP, P (A (P x))⟫_ℂ = ⟪xP, A x⟫_ℂ
      rw [← hPsym xP (A (P x)), hxP_ran, hPx]
    have h3 : ⟪xP, A xL⟫_ℂ = 0 := by
      have h0 := hxP_orth (A xL) (hAL xL hxL)
      have := congrArg star h0
      simpa [inner_conj_symm] using this
    have h4 : ⟪xP, xL⟫_ℂ = 0 := by
      have h0 := hxP_orth xL hxL
      have := congrArg star h0
      simpa [inner_conj_symm] using this
    have hAx : ⟪xP, A x⟫_ℂ = ⟪xP, A xP⟫_ℂ := by
      rw [hx, map_add, inner_add_right, h3, zero_add]
    have hxx : ⟪xP, x⟫_ℂ = ⟪xP, xP⟫_ℂ := by
      rw [hx, inner_add_right, h4, zero_add]
    rw [← hAx, ← h2, h1, hxx]
  have hre : (⟪xP, A xP⟫_ℂ).re = lam * ‖xP‖ ^ 2 := by
    have hnorm : (⟪xP, xP⟫_ℂ).re = ‖xP‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) xP
    rw [hinner_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hnorm]
  have hge := hgap xP hxP_ran hxP_orth
  have hnorm0 : ‖xP‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖xP‖]
  have hxP0 : xP = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have hx_eq : x = xL := by rw [hx, hxP0, add_zero]
  refine ⟨hxP0, hx_eq ▸ hxL, ?_⟩
  have hAx_L : A x ∈ L := hx_eq ▸ hAL xL hxL
  have hPAx : P (A x) = A x := hPL (A x) hAx_L
  have heig' : P (A (P x)) = (lam : ℂ) • x := heig
  rwa [hPx, hPAx] at heig'

end FiniteSectionRule

#print axioms limit_operator_of_banded_cauchy
#print axioms finite_section_preserves_reducing_eigenvector
#print axioms finite_section_eigenvector_below_gap

end PrimeHamiltonian.LimitOperator
