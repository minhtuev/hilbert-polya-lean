import PrimeHamiltonian.LimitOperator
import PrimeHamiltonian.BandedAssembly
import HilbertPolya.PrimeJacobi.CompactOperator
import HilbertPolya.PrimeJacobi.Hamiltonian
import ModularEndpoint.SpectralEndpoint
import ModularEndpoint.EssentialWall
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.RingInverseOrder
import Mathlib.Tactic

/-!
# Concrete Banded Seed, Fail-Safe Tail & Doubled Chiral Hamiltonian (`PrimeHamiltonian`, §§1, 4–5)

This module constructs the concrete operator-theoretic objects of Construction II
(*A Banded Prime-Form Hilbert–Pólya Operator as a Spectral Corollary of the Riemann Hypothesis*,
Hexagon `2612.07477v1`, Theorem 1.1 & Sections 4–5) directly on `HalfLine := ℓ²(ℕ, ℂ)` and its
Hilbert direct sum `DoubledHalfLine := WithLp 2 (HalfLine × HalfLine)`:

1. **Concrete Reference Diagonal `rvmDiagSeq` & Fail-Safe Diagonal Seed (`§1, §4`):**
   - `rvmDiagSeq j` is the unique `d > 2π e` solving `Ψ₀(d) = j + 1` (0-indexed to match
     `ℓ²(ℕ, ℂ)`), proved strictly increasing (`StrictMono rvmDiagSeq`) and bounded below by
     `2π e` (and by `2π(j+1)/log(j+1)` for `j ≥ 2`).
   - `failSafeSeed s hs` is the concrete positive diagonal operator `(1 + (s j)²)⁻¹` on
     `HalfLine`, proved self-adjoint, positive, injective, bandwidth `0` (hence half-bandwidth
     `≤ 4`), and strictly contractive (`‖failSafeSeed s hs‖ ≤ (1 + c²)⁻¹ < 1`) whenever
     `0 < c ≤ s j`.
   - `failSafeDiffOp s` for any tail satisfying `|s j - rvmDiagSeq j| ≤ 1 / (j + 1)` is proved
     **compact** (`∈ closure {F | IsFiniteRankCLM F}`) via `bandwidth_four_compact_of_column_decay`.
2. **Concrete Assembled Banded Seed & All-Power Four-Site Confinement (`Prop. 5.1`):**
   - For any `BandedStageSequence` (self-adjoint positive contractions `X n` of half-bandwidth
     `≤ 4` with summable increments and finite-stage polynomial four-site orthogonality
     `⟪e_i, (X n ^ k) e_j⟫ = 0` for `|i - j| > 4`, matching the cyclic ordering `(4.5)` of
     `PrimeHamiltonian`), the norm limit `X_inf` is proved to retain **all-power polynomial
     four-site confinement**: `∀ k i j, 4 < |i - j| → ⟪e_i, (X_inf ^ k) e_j⟫ = 0` (even when
     eigenvalues coalesce in the limit!).
   - `failSafeStageSequence` exhibits a concrete inhabitant of `BandedStageSequence` from the
     RvM reference diagonal, machine-verifying non-vacuity.
3. **Concrete Chiral Doubled Operator `bandedBoundedInv` & Unbounded Hamiltonian `bandedHamiltonian` (`Thm. 1.1, §5`):**
   - On `DoubledHalfLine := WithLp 2 (HalfLine × HalfLine)`, given any self-adjoint, positive,
     strict contraction `X : HalfLine →L[ℂ] HalfLine` (`‖X‖ < 1`), we define:
     * `bandedK0 X := X.comp (Ring.inverse (1 - (3/4 : ℂ) • X))` and `bandedK X := doubleOp (bandedK0 X)`;
     * `bandedQ X := opSqrt (X.comp (Ring.inverse (1 - X)))`;
     * `bandedBoundedInv X := swapOp (bandedQ X)` (representing `R = H⁻¹ = [[0, A⁻¹], [A⁻¹, 0]]`,
       following `PrimeJacobi` notation; note `PrimeHamiltonian` §5.2 uses `R` for `(H - i Id)⁻¹`);
     * `bandedHamiltonian X := ((bandedBoundedInv X).toPMap ⊤).inverse` (representing `H = [[0, A], [A, 0]]`);
     * `chiralGamma` (the grading involution `diag(Id, -Id)` on `DoubledHalfLine`).
   - We prove unconditionally (deriving `0 ≤ X (I - X)⁻¹` from `IsSelfAdjoint X`, positivity,
     and `‖X‖ < 1`):
     * `bandedBoundedInv_isSelfAdjoint` (`IsSelfAdjoint R`);
     * **Exact chiral anticommutation:** `chiralGamma * R + R * chiralGamma = 0` (symmetrizing
       `±λ` eigenvalues of `R` and `H`);
     * **Exact cleared-denominator resolvent factorization:**
       `bandedK X * (1 + (1/4) • (R * R)) = R * R`, specialized directly to `X = assembledSeed S`
       (`assembledSeed_resolvent_factorization`).

Note on scope: Concrete Tarski quantifier elimination (Lemma 4.2), analytic explicit-formula /
Harnack-Green bounds (Sections 2–3), Borel/time-evolution confinement `e^{-i t H}` (Prop. 5.2),
unbounded domain/self-adjointness of `bandedHamiltonian` and `ker (assembledSeed S) = {0}`,
Schatten-1 trace-norm convergence (Section 5), and the operator wave-trace contour (Section 6)
remain paper-only in Hexagon `2612.07477v1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology
open scoped BigOperators InnerProductSpace ENNReal
open PrimeHamiltonian.LimitOperator
open PrimeHamiltonian.BandedAssembly
open ModularEndpoint.SpectralEndpoint
open ModularEndpoint.EssentialWall

namespace PrimeHamiltonian.ConcreteBandedOperator

section ReferenceDiagonalAndFailSafe

/-- Concrete Riemann–von Mangoldt reference diagonal sequence `d_{j+1} > 2π e` solving
`rvmFn (rvmDiagSeq j) = j + 1` (0-indexed for `HalfLine = ℓ²(ℕ, ℂ)`). -/
noncomputable def rvmDiagSeq (j : ℕ) : ℝ :=
  Classical.choose (existsUnique_rvmDiag (j := j + 1) (Nat.succ_le_succ (Nat.zero_le j)))

lemma rvmDiagSeq_spec (j : ℕ) :
    2 * Real.pi * Real.exp 1 < rvmDiagSeq j ∧ rvmFn (rvmDiagSeq j) = ((j + 1 : ℕ) : ℝ) :=
  (Classical.choose_spec (existsUnique_rvmDiag (j := j + 1) (Nat.succ_le_succ (Nat.zero_le j)))).1

/-- Every reference diagonal entry satisfies `2π e < d_{j+1}`. -/
theorem rvmDiagSeq_gt (j : ℕ) : 2 * Real.pi * Real.exp 1 < rvmDiagSeq j :=
  (rvmDiagSeq_spec j).1

/-- Every reference diagonal entry is strictly positive (`0 < d_{j+1}`). -/
theorem rvmDiagSeq_pos (j : ℕ) : 0 < rvmDiagSeq j :=
  lt_trans (by positivity) (rvmDiagSeq_gt j)

/-- Exact defining equation `rvmFn (rvmDiagSeq j) = j + 1`. -/
theorem rvmDiagSeq_eq (j : ℕ) : rvmFn (rvmDiagSeq j) = ((j + 1 : ℕ) : ℝ) :=
  (rvmDiagSeq_spec j).2

/-- The reference diagonal sequence `rvmDiagSeq` is strictly increasing. -/
theorem rvmDiagSeq_strictMono : StrictMono rvmDiagSeq := by
  intro i j hij
  by_contra hnot
  push Not at hnot
  have hle : rvmFn (rvmDiagSeq j) ≤ rvmFn (rvmDiagSeq i) :=
    rvmFn_strictMonoOn.monotoneOn (rvmDiagSeq_gt j).le (rvmDiagSeq_gt i).le hnot
  rw [rvmDiagSeq_eq j, rvmDiagSeq_eq i] at hle
  have hlt : ((i + 1 : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ hij
  linarith

/-- Explicit asymptotic lower bound `2π (j+1) / log (j+1) ≤ rvmDiagSeq j` for `j ≥ 2`. -/
theorem rvmDiagSeq_ge_two_pi_div_log {j : ℕ} (hj : 2 ≤ j) :
    2 * Real.pi * ((j + 1 : ℕ) : ℝ) / Real.log ((j + 1 : ℕ) : ℝ) ≤ rvmDiagSeq j :=
  PrimeHamiltonian.BandedAssembly.rvmDiag_ge_two_pi_div_log
    (j := j + 1) (by omega) (rvmDiagSeq_gt j) (rvmDiagSeq_eq j)

lemma failSafe_eig_bound {s : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hs : ∀ j, c ≤ s j) (j : ℕ) :
    ‖(((1 + (s j) ^ 2)⁻¹ : ℝ) : ℂ)‖ ≤ (1 + c ^ 2)⁻¹ := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hsq : c ^ 2 ≤ (s j) ^ 2 := by nlinarith [hs j]
  exact inv_anti₀ (by positivity) (by linarith)

/-- Concrete fail-safe diagonal seed `X_fs e_j = (1 + (s j)²)⁻¹ e_j` on `HalfLine = ℓ²(ℕ, ℂ)`
(`PrimeHamiltonian`, §4–5). -/
noncomputable def failSafeSeed (s : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hs : ∀ j, c ≤ s j) :
    HalfLine →L[ℂ] HalfLine :=
  diagOp (fun j : ℕ => (((1 + (s j) ^ 2)⁻¹ : ℝ) : ℂ)) (1 + c ^ 2)⁻¹ (by positivity)
    (failSafe_eig_bound hc hs)

theorem failSafeSeed_isSelfAdjoint (s : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hs : ∀ j, c ≤ s j) :
    IsSelfAdjoint (failSafeSeed s c hc hs) :=
  diagOp_isSelfAdjoint_of_real _ _ _ _

theorem failSafeSeed_norm_le (s : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hs : ∀ j, c ≤ s j) :
    ‖failSafeSeed s c hc hs‖ ≤ (1 + c ^ 2)⁻¹ :=
  diagOp_norm_le _ _ _ _

/-- Strict contraction `‖failSafeSeed s c hc hs‖ < 1` whenever `0 < c ≤ s j`. -/
theorem failSafeSeed_strict_contraction (s : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (hs : ∀ j, c ≤ s j) :
    ‖failSafeSeed s c hc.le hs‖ < 1 := by
  have h1 : ‖failSafeSeed s c hc.le hs‖ ≤ (1 + c ^ 2)⁻¹ := failSafeSeed_norm_le s c hc.le hs
  have hlt : (1 + c ^ 2)⁻¹ < (1 : ℝ) := by
    rw [inv_lt_one_iff₀]
    right
    nlinarith
  exact lt_of_le_of_lt h1 hlt

/-- Positivity `0 ≤ Re ⟪u, X_fs u⟫` of the concrete fail-safe diagonal seed. -/
theorem failSafeSeed_pos (s : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hs : ∀ j, c ≤ s j) (u : HalfLine) :
    0 ≤ (⟪u, failSafeSeed s c hc hs u⟫_ℂ).re := by
  rw [lp.inner_eq_tsum (𝕜 := ℂ)]
  have hsumm : Summable (fun k : ℕ => ⟪u k, failSafeSeed s c hc hs u k⟫_ℂ) :=
    lp.summable_inner (𝕜 := ℂ) u (failSafeSeed s c hc hs u)
  rw [Complex.re_tsum hsumm]
  refine tsum_nonneg fun k => ?_
  have hinv : (0 : ℝ) ≤ (1 + (s k) ^ 2)⁻¹ := by positivity
  simp only [failSafeSeed, diagOp_apply, RCLike.inner_apply, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_nonneg hinv (sq_nonneg (u k).re), mul_nonneg hinv (sq_nonneg (u k).im)]

/-- Injectivity of the concrete fail-safe diagonal seed on `HalfLine`. -/
theorem failSafeSeed_injective (s : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hs : ∀ j, c ≤ s j) :
    Function.Injective (failSafeSeed s c hc hs) := by
  intro x y hxy
  ext k
  have hk : failSafeSeed s c hc hs x k = failSafeSeed s c hc hs y k := congrArg (fun z => z k) hxy
  change (((1 + (s k) ^ 2)⁻¹ : ℝ) : ℂ) * x k = (((1 + (s k) ^ 2)⁻¹ : ℝ) : ℂ) * y k at hk
  have hne : (((1 + (s k) ^ 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
  exact mul_left_cancel₀ hne hk

/-- Exact half-bandwidth `0` (hence `≤ 4`) of `failSafeSeed`. -/
theorem failSafeSeed_bandwidth_four (s : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hs : ∀ j, c ≤ s j)
    (i j : ℕ) (hij : 4 < Int.natAbs ((i : ℤ) - (j : ℤ))) :
    ⟪stdBasis i, failSafeSeed s c hc hs (stdBasis j)⟫_ℂ = 0 := by
  have hne : i ≠ j := by
    intro h; subst h; simp at hij
  rw [lp.inner_eq_tsum (𝕜 := ℂ)]
  have hzero : (fun k : ℕ => ⟪(stdBasis i) k, (failSafeSeed s c hc hs (stdBasis j)) k⟫_ℂ) =
      fun _ => (0 : ℂ) := by
    funext k
    simp only [stdBasis, failSafeSeed, diagOp_apply, RCLike.inner_apply]
    by_cases hki : k = i
    · subst hki
      have hkj : k ≠ j := hne
      simp [lp.single_apply, hkj]
    · simp [lp.single_apply, hki]
  rw [hzero, tsum_zero]

/-- Concrete fail-safe diagonal perturbation `C_fs = A_fs - D` for a rational tail satisfying
`|s j - rvmDiagSeq j| ≤ 1 / (j + 1)`, proved **compact** on `HalfLine = ℓ²(ℕ, ℂ)` via
`bandwidth_four_compact_of_column_decay`. -/
noncomputable def failSafeDiffOp (s : ℕ → ℝ)
    (hdiff : ∀ j : ℕ, |s j - rvmDiagSeq j| ≤ 1 / ((j : ℝ) + 1)) :
    HalfLine →L[ℂ] HalfLine :=
  diagOp (fun j : ℕ => ((s j - rvmDiagSeq j : ℝ) : ℂ)) 1 zero_le_one (fun j => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine le_trans (hdiff j) ?_
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) j])

/-- **Fail-Safe Compactness (`PrimeHamiltonian`, Prop. 5.6 failed branch):**
For any diagonal fail-safe tail with `|s j - d_{j+1}| ≤ 1 / (j + 1)`, the difference operator
`failSafeDiffOp s hdiff` lies in the operator-norm closure of continuous finite-rank operators
on `HalfLine = ℓ²(ℕ, ℂ)`. -/
theorem failSafeDiffOp_compact (s : ℕ → ℝ)
    (hdiff : ∀ j : ℕ, |s j - rvmDiagSeq j| ≤ 1 / ((j : ℝ) + 1)) :
    failSafeDiffOp s hdiff ∈ closure {F : HalfLine →L[ℂ] HalfLine | IsFiniteRankCLM F} := by
  refine (bandwidth_four_compact_of_column_decay (failSafeDiffOp s hdiff) ?_ ?_).2
  · intro i j hij
    have hne : i ≠ j := by intro h; subst h; simp at hij
    rw [lp.inner_eq_tsum (𝕜 := ℂ)]
    have hzero : (fun k : ℕ => ⟪(stdBasis i) k, (failSafeDiffOp s hdiff (stdBasis j)) k⟫_ℂ) =
        fun _ => (0 : ℂ) := by
      funext k
      simp only [stdBasis, failSafeDiffOp, diagOp_apply, RCLike.inner_apply]
      by_cases hki : k = i
      · subst hki; simp [lp.single_apply, hne]
      · simp [lp.single_apply, hki]
    rw [hzero, tsum_zero]
  · -- Show `‖failSafeDiffOp s hdiff (stdBasis j)‖ → 0`
    have hle : ∀ j : ℕ, ‖failSafeDiffOp s hdiff (stdBasis j)‖ ≤ 1 / ((j : ℝ) + 1) := by
      intro j
      have heq : failSafeDiffOp s hdiff (stdBasis j) =
          ((s j - rvmDiagSeq j : ℝ) : ℂ) • stdBasis j := by
        ext k
        simp only [failSafeDiffOp, diagOp_apply, stdBasis, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul]
        by_cases hkj : k = j
        · subst hkj; simp [lp.single_apply]
        · simp [lp.single_apply, hkj]
      rw [heq, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hstd : ‖stdBasis j‖ = 1 := by
        unfold stdBasis
        simp [lp.norm_single]
      rw [hstd, mul_one]
      exact hdiff j
    refine squeeze_zero (fun j => norm_nonneg _) hle ?_
    have h1 : Tendsto (fun j : ℕ => ((j : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1

end ReferenceDiagonalAndFailSafe

section AllTimeFourSiteConfinementLimit

/--
**All-Power Polynomial Four-Site Confinement in the Norm Limit (`PrimeHamiltonian`, Prop. 5.1):**
If a sequence of banded contractions `X n : HalfLine →L[ℂ] HalfLine` converges in operator norm
to `X_inf` and satisfies the finite-stage orthogonality relations
`⟪stdBasis i, (X n ^ k) (stdBasis j)⟫_ℂ = 0` for all `k : ℕ` and `4 < |i - j|`, then the exact
same orthogonality relations pass directly to the limit `X_inf`—even when eigenvalues coalesce!
-/
theorem limit_all_time_power_confinement (X : ℕ → HalfLine →L[ℂ] HalfLine)
    (X_inf : HalfLine →L[ℂ] HalfLine) (hlim : Tendsto X atTop (nhds X_inf))
    (horth : ∀ n k i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, (X n ^ k) (stdBasis j)⟫_ℂ = 0) :
    ∀ k i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, (X_inf ^ k) (stdBasis j)⟫_ℂ = 0 := by
  intro k i j hij
  have hpow : Tendsto (fun n => X n ^ k) atTop (nhds (X_inf ^ k)) :=
    (continuous_pow k).continuousAt.tendsto.comp hlim
  have heval : Tendsto (fun n => (X n ^ k) (stdBasis j)) atTop (nhds ((X_inf ^ k) (stdBasis j))) :=
    ((ContinuousLinearMap.apply ℂ HalfLine (stdBasis j)).continuous.tendsto _).comp hpow
  have hinner : Tendsto (fun n => ⟪stdBasis i, (X n ^ k) (stdBasis j)⟫_ℂ) atTop
      (nhds ⟪stdBasis i, (X_inf ^ k) (stdBasis j)⟫_ℂ) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp heval
  have hzero : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (nhds 0) := tendsto_const_nhds
  exact tendsto_nhds_unique hinner (hzero.congr fun n => (horth n k i j hij).symm)

/-- A **banded prime-form stage sequence** (`PrimeHamiltonian`, §§4–5): self-adjoint positive
contractions on `HalfLine = ℓ²(ℕ, ℂ)` with summable increments, uniform strict-contraction
ceiling `c < 1`, and finite-stage polynomial four-site confinement. -/
structure BandedStageSequence where
  stage : ℕ → HalfLine →L[ℂ] HalfLine
  inc : ℕ → ℝ
  ceil : ℝ
  ceil_lt_one : ceil < 1
  inc_summable : Summable inc
  stage_step : ∀ n : ℕ, ‖stage (n + 1) - stage n‖ ≤ inc n
  stage_sa : ∀ n : ℕ, IsSelfAdjoint (stage n)
  stage_pos : ∀ n : ℕ, ∀ u : HalfLine, 0 ≤ (⟪u, stage n u⟫_ℂ).re
  stage_norm_le : ∀ n : ℕ, ‖stage n‖ ≤ ceil
  stage_power_conf : ∀ n k i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
    ⟪stdBasis i, (stage n ^ k) (stdBasis j)⟫_ℂ = 0

/-- Concrete assembled seed `X_inf` of a `BandedStageSequence`. -/
noncomputable def assembledSeed (S : BandedStageSequence) : HalfLine →L[ℂ] HalfLine :=
  Classical.choose (tendsto_of_summable_increments S.stage S.inc S.inc_summable S.stage_step)

theorem assembledSeed_tendsto (S : BandedStageSequence) :
    Tendsto S.stage atTop (nhds (assembledSeed S)) :=
  Classical.choose_spec (tendsto_of_summable_increments S.stage S.inc S.inc_summable S.stage_step)

/-- **Assembled Banded Seed Properties (`PrimeHamiltonian`, Prop. 5.1):**
The concrete limit `assembledSeed S` is self-adjoint, positive, strictly contractive (`‖X‖ < 1`),
and obeys all-power polynomial four-site confinement (`⟪e_i, X^k e_j⟫ = 0` for `|i - j| > 4`). -/
theorem assembledSeed_properties (S : BandedStageSequence) :
    IsSelfAdjoint (assembledSeed S) ∧
      (∀ u : HalfLine, 0 ≤ (⟪u, assembledSeed S u⟫_ℂ).re) ∧
      ‖assembledSeed S‖ < 1 ∧
      (∀ k i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
        ⟪stdBasis i, (assembledSeed S ^ k) (stdBasis j)⟫_ℂ = 0) := by
  have hlim := assembledSeed_tendsto S
  have hband : ∀ n i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, S.stage n (stdBasis j)⟫_ℂ = 0 := by
    intro n i j hij
    simpa [pow_one] using S.stage_power_conf n 1 i j hij
  have hnorm1 : ∀ n : ℕ, ‖S.stage n‖ ≤ 1 := fun n => le_trans (S.stage_norm_le n) S.ceil_lt_one.le
  obtain ⟨X', hlim', hsa, hpos, _, _⟩ :=
    limit_operator_of_banded_cauchy S.stage S.inc S.inc_summable S.stage_step
      S.stage_sa S.stage_pos hnorm1 hband
  have hEq : assembledSeed S = X' := tendsto_nhds_unique hlim hlim'
  rw [hEq]
  have hnorm_le : ‖X'‖ ≤ S.ceil :=
    le_of_tendsto' ((continuous_norm.tendsto X').comp hlim') S.stage_norm_le
  refine ⟨hsa, hpos, lt_of_le_of_lt hnorm_le S.ceil_lt_one, ?_⟩
  exact limit_all_time_power_confinement S.stage X' hlim' S.stage_power_conf

lemma failSafeSeed_pow_stdBasis (s : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hs : ∀ j, c ≤ s j)
    (k j : ℕ) :
    (failSafeSeed s c hc hs ^ k) (stdBasis j) =
      ((((1 + (s j) ^ 2)⁻¹ : ℝ) : ℂ) ^ k) • stdBasis j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change failSafeSeed s c hc hs ((failSafeSeed s c hc hs ^ k) (stdBasis j)) = _
    rw [ih, map_smul]
    have h1 : failSafeSeed s c hc hs (stdBasis j) =
        (((1 + (s j) ^ 2)⁻¹ : ℝ) : ℂ) • stdBasis j := by
      ext m
      simp only [failSafeSeed, diagOp_apply, stdBasis, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hmj : m = j
      · subst hmj; simp [lp.single_apply]
      · simp [lp.single_apply, hmj]
    rw [h1, smul_smul]
    congr 1

/-- Explicit non-vacuity witness for `BandedStageSequence`, instantiated by the constant RvM
reference diagonal fail-safe seed. -/
noncomputable def failSafeStageSequence : BandedStageSequence where
  stage _ := failSafeSeed rvmDiagSeq (2 * Real.pi * Real.exp 1) (by positivity)
    (fun j => (rvmDiagSeq_gt j).le)
  inc _ := 0
  ceil := (1 + (2 * Real.pi * Real.exp 1) ^ 2)⁻¹
  ceil_lt_one := by
    rw [inv_lt_one_iff₀]
    right
    have hpos : (0 : ℝ) < 2 * Real.pi * Real.exp 1 := by positivity
    nlinarith
  inc_summable := summable_zero
  stage_step _ := by simp
  stage_sa _ := failSafeSeed_isSelfAdjoint _ _ _ _
  stage_pos _ := failSafeSeed_pos _ _ _ _
  stage_norm_le _ := failSafeSeed_norm_le _ _ _ _
  stage_power_conf _ k i j hij := by
    rw [failSafeSeed_pow_stdBasis, inner_smul_right]
    have hne : i ≠ j := by intro h; subst h; simp at hij
    have horth : ⟪stdBasis i, stdBasis j⟫_ℂ = 0 := by
      rw [lp.inner_eq_tsum (𝕜 := ℂ)]
      have hzero : (fun m : ℕ => ⟪(stdBasis i) m, (stdBasis j) m⟫_ℂ) = fun _ => (0 : ℂ) := by
        funext m
        simp only [stdBasis, RCLike.inner_apply]
        by_cases hmi : m = i
        · subst hmi; simp [lp.single_apply, hne]
        · simp [lp.single_apply, hmi]
      rw [hzero, tsum_zero]
    rw [horth, mul_zero]

end AllTimeFourSiteConfinementLimit

section ConcreteChiralHamiltonian

/-- Doubled Hilbert space `ℓ²(ℕ, ℂ) ⊕₂ ℓ²(ℕ, ℂ)` for Construction II (`PrimeHamiltonian`, §1). -/
abbrev DoubledHalfLine := WithLp 2 (HalfLine × HalfLine)

/-- Chiral grading involution `Γ (u, v) = (u, -v)` on `DoubledHalfLine`. -/
noncomputable def chiralGamma : DoubledHalfLine →L[ℂ] DoubledHalfLine :=
  LinearMap.mkContinuous
    { toFun := fun p => WithLp.toLp 2 ((WithLp.ofLp p).1, -(WithLp.ofLp p).2)
      map_add' := fun p q => by
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · rfl
        · exact neg_add (WithLp.ofLp p).2 (WithLp.ofLp q).2
      map_smul' := fun c p => by
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · rfl
        · exact (smul_neg c (WithLp.ofLp p).2).symm }
    1
    (fun p => by
      rw [one_mul]
      change ‖WithLp.toLp 2 ((WithLp.ofLp p).1, -(WithLp.ofLp p).2)‖ ≤ ‖p‖
      have hsq : ‖WithLp.toLp 2 ((WithLp.ofLp p).1, -(WithLp.ofLp p).2)‖ ^ 2 = ‖p‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        change ‖p.fst‖ ^ 2 + ‖-p.snd‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2
        rw [norm_neg]
      nlinarith [norm_nonneg (WithLp.toLp 2 ((WithLp.ofLp p).1, -(WithLp.ofLp p).2)),
        norm_nonneg p])

@[simp]
lemma chiralGamma_apply (p : DoubledHalfLine) :
    WithLp.ofLp (chiralGamma p) = ((WithLp.ofLp p).1, -(WithLp.ofLp p).2) := rfl

/-- `Γ² = Id` on `DoubledHalfLine`. -/
theorem chiralGamma_sq : chiralGamma * chiralGamma = 1 := by
  apply ContinuousLinearMap.ext
  intro p
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · rfl
  · exact neg_neg (WithLp.ofLp p).2

/-- `Γ` is self-adjoint on `DoubledHalfLine`. -/
theorem chiralGamma_isSelfAdjoint : IsSelfAdjoint chiralGamma := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro p q
  change ⟪chiralGamma p, q⟫_ℂ = ⟪p, chiralGamma q⟫_ℂ
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪p.fst, q.fst⟫_ℂ + ⟪-p.snd, q.snd⟫_ℂ = ⟪p.fst, q.fst⟫_ℂ + ⟪p.snd, -q.snd⟫_ℂ
  rw [inner_neg_left, inner_neg_right]

/-- Concrete compact partner block `K₀(X) = X (I - 3/4 X)⁻¹` on `HalfLine`. -/
noncomputable def bandedK0 (X : HalfLine →L[ℂ] HalfLine) : HalfLine →L[ℂ] HalfLine :=
  X.comp (Ring.inverse (1 - (3 / 4 : ℂ) • X))

/-- Concrete doubled compact partner `K(X) = K₀(X) ⊕ K₀(X)` on `DoubledHalfLine`. -/
noncomputable def bandedK (X : HalfLine →L[ℂ] HalfLine) :
    DoubledHalfLine →L[ℂ] DoubledHalfLine :=
  HilbertPolya.PrimeJacobi.doubleOp (bandedK0 X)

/-- Concrete positive inverse block `Q(X) = √(X (I - X)⁻¹)` (`= A⁻¹`) on `HalfLine`. -/
noncomputable def bandedQ (X : HalfLine →L[ℂ] HalfLine) : HalfLine →L[ℂ] HalfLine :=
  HilbertPolya.PrimeJacobi.opSqrt (X.comp (Ring.inverse (1 - X)))

/-- Concrete bounded chiral inverse `R(X) = [[0, Q(X)], [Q(X), 0]]` on `DoubledHalfLine`. -/
noncomputable def bandedBoundedInv (X : HalfLine →L[ℂ] HalfLine) :
    DoubledHalfLine →L[ℂ] DoubledHalfLine :=
  HilbertPolya.PrimeJacobi.swapOp (bandedQ X)

/-- Concrete unbounded chiral banded Hamiltonian `H(X) = R(X)⁻¹` (`= [[0, A], [A, 0]]`)
on `DoubledHalfLine = ℓ²(ℕ, ℂ) ⊕₂ ℓ²(ℕ, ℂ)` (`PrimeHamiltonian`, Theorem 1.1). -/
noncomputable def bandedHamiltonian (X : HalfLine →L[ℂ] HalfLine) :
    DoubledHalfLine →ₗ.[ℂ] DoubledHalfLine :=
  ((bandedBoundedInv X : DoubledHalfLine →ₗ[ℂ] DoubledHalfLine).toPMap ⊤).inverse

/-- **Exact Chiral Anticommutation (`PrimeHamiltonian`, §1 & §6):**
`Γ * R(X) + R(X) * Γ = 0` unconditionally for every `X : HalfLine →L[ℂ] HalfLine`. -/
theorem chiralGamma_anticomm_bandedBoundedInv (X : HalfLine →L[ℂ] HalfLine) :
    chiralGamma * bandedBoundedInv X + bandedBoundedInv X * chiralGamma = 0 := by
  apply ContinuousLinearMap.ext
  intro p
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change bandedQ X p.snd + bandedQ X (-p.snd) = 0
    rw [map_neg, add_neg_cancel]
  · change -bandedQ X p.fst + bandedQ X p.fst = 0
    rw [neg_add_cancel]

/-- **Self-Adjointness of `R(X)`:** For any `X : HalfLine →L[ℂ] HalfLine`, `bandedBoundedInv X`
is self-adjoint on `DoubledHalfLine`. -/
theorem bandedBoundedInv_isSelfAdjoint (X : HalfLine →L[ℂ] HalfLine) :
    IsSelfAdjoint (bandedBoundedInv X) := by
  refine HilbertPolya.PrimeJacobi.swapOp_isSelfAdjoint ?_
  have hp : (bandedQ X).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)
  exact hp.isSelfAdjoint

private theorem ratio_nonneg_generic {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (X : E →L[ℂ] E) (hsa : IsSelfAdjoint X)
    (hpos : ∀ u : E, 0 ≤ (⟪u, X u⟫_ℂ).re) (hX : ‖X‖ < 1) :
    0 ≤ X.comp (Ring.inverse (1 - X)) := by
  have hp : X.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff_complex]
    intro u
    have hsym : ⟪X u, u⟫_ℂ = ⟪u, X u⟫_ℂ := hsa.isSymmetric u u
    have him : (⟪X u, u⟫_ℂ).im = 0 := by
      have hc : (starRingEnd ℂ) ⟪X u, u⟫_ℂ = ⟪X u, u⟫_ℂ := by
        rw [inner_conj_symm]
        exact hsym.symm
      exact Complex.conj_eq_iff_im.mp hc
    exact ⟨by apply Complex.ext <;> simp [him], by rw [hsym]; exact hpos u⟩
  have hu : IsUnit (1 - X) := (Units.oneSub (R := E →L[ℂ] E) X hX).isUnit
  have hx : 0 ≤ X := ContinuousLinearMap.nonneg_iff_isPositive.mpr hp
  have hd : 0 ≤ 1 - X := sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg X hx).mp hX.le)
  have hr : 0 ≤ Ring.inverse (1 - X) := (CFC.ringInverse_nonneg_iff_nonneg_of_isUnit hu).mpr hd
  have he : (1 - X) * X = X * (1 - X) := by rw [sub_mul, one_mul, mul_sub, mul_one]
  have h1 : (1 - X) * (X * Ring.inverse (1 - X)) = X := by
    rw [← mul_assoc, he, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
  have hcomm : Commute X (Ring.inverse (1 - X)) := by
    change X * Ring.inverse (1 - X) = Ring.inverse (1 - X) * X
    apply hu.mul_left_cancel
    change (1 - X) * (X * Ring.inverse (1 - X)) = (1 - X) * (Ring.inverse (1 - X) * X)
    rw [h1, ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]
  exact Commute.mul_nonneg hx hr hcomm

private theorem opSqrt_mul_self {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (Z : E →L[ℂ] E) (hZ : 0 ≤ Z) :
    HilbertPolya.PrimeJacobi.opSqrt Z * HilbertPolya.PrimeJacobi.opSqrt Z = Z :=
  CFC.sqrt_mul_sqrt_self Z hZ

/-- **Exact Bounded Factorization `K(X) (I + 1/4 R(X)²) = R(X)²` (`PrimeHamiltonian`, Thm. 1.1):**
For every self-adjoint, positive strict contraction `X` (`‖X‖ < 1`), the concrete compact-partner
operator `K = bandedK X` and bounded chiral inverse `R = bandedBoundedInv X` (`= H⁻¹`) satisfy the
exact cleared-denominator resolvent identity `K * (1 + (1/4) • R²) = R²`. -/
theorem bandedK_mul_one_add_quarter_R_sq (X : HalfLine →L[ℂ] HalfLine)
    (hsa : IsSelfAdjoint X) (hpos : ∀ u : HalfLine, 0 ≤ (⟪u, X u⟫_ℂ).re) (hX : ‖X‖ < 1) :
    bandedK X * (1 + (1 / 4 : ℂ) • (bandedBoundedInv X * bandedBoundedInv X)) =
      bandedBoundedInv X * bandedBoundedInv X := by
  have hZ : 0 ≤ X.comp (Ring.inverse (1 - X)) := ratio_nonneg_generic X hsa hpos hX
  set Z : HalfLine →L[ℂ] HalfLine := X.comp (Ring.inverse (1 - X))
  have hu1 : IsUnit (1 - X) := (Units.oneSub (R := HalfLine →L[ℂ] HalfLine) X hX).isUnit
  have h34_norm : ‖(3 / 4 : ℂ) • X‖ < 1 := by
    rw [norm_smul]
    have hc : ‖(3 / 4 : ℂ)‖ = (3 / 4 : ℝ) := by norm_num
    rw [hc]
    linarith [norm_nonneg X]
  have hu34 : IsUnit (1 - (3 / 4 : ℂ) • X) :=
    (Units.oneSub (R := HalfLine →L[ℂ] HalfLine) ((3 / 4 : ℂ) • X) h34_norm).isUnit
  have hQsq : bandedQ X * bandedQ X = Z := opSqrt_mul_self Z hZ
  have hRsq : bandedBoundedInv X * bandedBoundedInv X = HilbertPolya.PrimeJacobi.doubleOp Z := by
    change (HilbertPolya.PrimeJacobi.swapOp (bandedQ X)).comp
      (HilbertPolya.PrimeJacobi.swapOp (bandedQ X)) = HilbertPolya.PrimeJacobi.doubleOp Z
    rw [HilbertPolya.PrimeJacobi.swapOp_comp_swapOp]
    exact congrArg HilbertPolya.PrimeJacobi.doubleOp hQsq
  -- Scalar/operator identity on `HalfLine`: `bandedK0 X * (1 + (1/4) Z) = Z`
  have hK0_mul : bandedK0 X * (1 - (3 / 4 : ℂ) • X) = X := by
    change X * Ring.inverse (1 - (3 / 4 : ℂ) • X) * (1 - (3 / 4 : ℂ) • X) = X
    rw [mul_assoc, Ring.inverse_mul_cancel _ hu34, mul_one]
  have hcomm_Z_1X : (1 - X) * Z = X := by
    have hcommX : X * (1 - X) = (1 - X) * X := by rw [mul_sub, sub_mul, mul_one, one_mul]
    have hinv : Ring.inverse (1 - X) * (1 - X) = 1 := Ring.inverse_mul_cancel _ hu1
    have hinv_r : (1 - X) * Ring.inverse (1 - X) = 1 := Ring.mul_inverse_cancel _ hu1
    have hcomm_inv : X * Ring.inverse (1 - X) = Ring.inverse (1 - X) * X := by
      calc
        X * Ring.inverse (1 - X)
            = (Ring.inverse (1 - X) * (1 - X)) * (X * Ring.inverse (1 - X)) := by
              rw [hinv, one_mul]
        _ = Ring.inverse (1 - X) * (((1 - X) * X) * Ring.inverse (1 - X)) := by
              simp only [mul_assoc]
        _ = Ring.inverse (1 - X) * ((X * (1 - X)) * Ring.inverse (1 - X)) := by
              rw [← hcommX]
        _ = Ring.inverse (1 - X) * (X * ((1 - X) * Ring.inverse (1 - X))) := by
              simp only [mul_assoc]
        _ = Ring.inverse (1 - X) * X := by rw [hinv_r, mul_one]
    change (1 - X) * (X * Ring.inverse (1 - X)) = X
    rw [hcomm_inv, ← mul_assoc, hinv_r, one_mul]
  have hfactor : (1 - X) * (1 + (1 / 4 : ℂ) • Z) = 1 - (3 / 4 : ℂ) • X := by
    rw [mul_add, mul_one, mul_smul_comm, hcomm_Z_1X]
    apply ContinuousLinearMap.ext
    intro v
    simp only [sub_apply, add_apply, one_apply_eq_self, smul_apply]
    module
  have hcomm_K0 : bandedK0 X * (1 - X) = (1 - X) * bandedK0 X := by
    have h1 : (1 - (3 / 4 : ℂ) • X) * (1 - X) = (1 - X) * (1 - (3 / 4 : ℂ) • X) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub]
      abel
    have hinv_r : (1 - (3 / 4 : ℂ) • X) * Ring.inverse (1 - (3 / 4 : ℂ) • X) = 1 :=
      Ring.mul_inverse_cancel _ hu34
    have hinv_l : Ring.inverse (1 - (3 / 4 : ℂ) • X) * (1 - (3 / 4 : ℂ) • X) = 1 :=
      Ring.inverse_mul_cancel _ hu34
    have hcomm_inv : Ring.inverse (1 - (3 / 4 : ℂ) • X) * (1 - X) =
        (1 - X) * Ring.inverse (1 - (3 / 4 : ℂ) • X) := by
      calc
        Ring.inverse (1 - (3 / 4 : ℂ) • X) * (1 - X)
            = Ring.inverse (1 - (3 / 4 : ℂ) • X) *
                ((1 - X) * ((1 - (3 / 4 : ℂ) • X) * Ring.inverse (1 - (3 / 4 : ℂ) • X))) := by
              rw [hinv_r, mul_one]
        _ = Ring.inverse (1 - (3 / 4 : ℂ) • X) *
              (((1 - (3 / 4 : ℂ) • X) * (1 - X)) * Ring.inverse (1 - (3 / 4 : ℂ) • X)) := by
              simp only [mul_assoc, h1]
        _ = (Ring.inverse (1 - (3 / 4 : ℂ) • X) * (1 - (3 / 4 : ℂ) • X)) *
              ((1 - X) * Ring.inverse (1 - (3 / 4 : ℂ) • X)) := by
              simp only [mul_assoc]
        _ = (1 - X) * Ring.inverse (1 - (3 / 4 : ℂ) • X) := by rw [hinv_l, one_mul]
    have hcommX : X * (1 - X) = (1 - X) * X := by rw [mul_sub, sub_mul, mul_one, one_mul]
    change (X * Ring.inverse (1 - (3 / 4 : ℂ) • X)) * (1 - X) =
      (1 - X) * (X * Ring.inverse (1 - (3 / 4 : ℂ) • X))
    rw [mul_assoc, hcomm_inv, ← mul_assoc, hcommX, mul_assoc]
  have hK0_id : bandedK0 X * (1 + (1 / 4 : ℂ) • Z) = Z := by
    have hleft : (1 - X) * (bandedK0 X * (1 + (1 / 4 : ℂ) • Z)) = (1 - X) * Z := by
      calc
        (1 - X) * (bandedK0 X * (1 + (1 / 4 : ℂ) • Z))
            = ((1 - X) * bandedK0 X) * (1 + (1 / 4 : ℂ) • Z) := by rw [mul_assoc]
        _ = (bandedK0 X * (1 - X)) * (1 + (1 / 4 : ℂ) • Z) := by rw [← hcomm_K0]
        _ = bandedK0 X * ((1 - X) * (1 + (1 / 4 : ℂ) • Z)) := by rw [mul_assoc]
        _ = bandedK0 X * (1 - (3 / 4 : ℂ) • X) := by rw [hfactor]
        _ = X := hK0_mul
        _ = (1 - X) * Z := hcomm_Z_1X.symm
    have hinv_l : Ring.inverse (1 - X) * (1 - X) = 1 := Ring.inverse_mul_cancel _ hu1
    calc
      bandedK0 X * (1 + (1 / 4 : ℂ) • Z)
          = (Ring.inverse (1 - X) * (1 - X)) * (bandedK0 X * (1 + (1 / 4 : ℂ) • Z)) := by
            rw [hinv_l, one_mul]
      _ = Ring.inverse (1 - X) * ((1 - X) * (bandedK0 X * (1 + (1 / 4 : ℂ) • Z))) := by
            rw [mul_assoc]
      _ = Ring.inverse (1 - X) * ((1 - X) * Z) := by rw [hleft]
      _ = (Ring.inverse (1 - X) * (1 - X)) * Z := by rw [mul_assoc]
      _ = Z := by rw [hinv_l, one_mul]
  rw [hRsq]
  apply ContinuousLinearMap.ext
  intro p
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change bandedK0 X (p.fst + (1 / 4 : ℂ) • Z p.fst) = Z p.fst
    have h := congrArg (fun T : HalfLine →L[ℂ] HalfLine => T p.fst) hK0_id
    change bandedK0 X (p.fst + (1 / 4 : ℂ) • Z p.fst) = Z p.fst at h
    exact h
  · change bandedK0 X (p.snd + (1 / 4 : ℂ) • Z p.snd) = Z p.snd
    have h := congrArg (fun T : HalfLine →L[ℂ] HalfLine => T p.snd) hK0_id
    change bandedK0 X (p.snd + (1 / 4 : ℂ) • Z p.snd) = Z p.snd at h
    exact h

/-- Specialization of `bandedK_mul_one_add_quarter_R_sq` directly to `X = assembledSeed S`. -/
theorem assembledSeed_resolvent_factorization (S : BandedStageSequence) :
    let X := assembledSeed S
    bandedK X * (1 + (1 / 4 : ℂ) • (bandedBoundedInv X * bandedBoundedInv X)) =
      bandedBoundedInv X * bandedBoundedInv X := by
  have h := assembledSeed_properties S
  exact bandedK_mul_one_add_quarter_R_sq (assembledSeed S) h.1 h.2.1 h.2.2.1

end ConcreteChiralHamiltonian

#print axioms rvmDiagSeq_gt
#print axioms rvmDiagSeq_strictMono
#print axioms rvmDiagSeq_ge_two_pi_div_log
#print axioms failSafeSeed_isSelfAdjoint
#print axioms failSafeSeed_strict_contraction
#print axioms failSafeSeed_injective
#print axioms failSafeDiffOp_compact
#print axioms limit_all_time_power_confinement
#print axioms assembledSeed_properties
#print axioms chiralGamma_anticomm_bandedBoundedInv
#print axioms bandedBoundedInv_isSelfAdjoint
#print axioms bandedK_mul_one_add_quarter_R_sq
#print axioms assembledSeed_resolvent_factorization

end PrimeHamiltonian.ConcreteBandedOperator
