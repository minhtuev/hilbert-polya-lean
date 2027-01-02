import PrimeHamiltonian.BrickworkUnitary
import PrimeHamiltonian.DynamicalConfinement
import PrimeHamiltonian.SpectralEquivalences
import HilbertPolya.DirectSpectrum.SignedTheorem
import HilbertPolya.DirectSpectrum.Samples
import Mathlib.Tactic

/-!
# Infinite `π/4`-Rotation Brickwork, Non-Diagonal Witness & Conditional Banded Zeta Realization (`PrimeHamiltonian`, Thm. 1.1 & §§4–5, 8)

This module imports the zero-free infinite-dimensional two-layer `π/4`-rotation brickwork unitary
`brickworkU = U_e U_o : HalfLine ≃ₗᵢ[ℂ] HalfLine` from `PrimeHamiltonian.BrickworkUnitary`
(`PrimeHamiltonian`, §4.2 & §7.4) and uses it to establish four Construction II milestones:

1. **Infinite Brickwork Unitary Re-Exports (`brickworkU_support_radius_le_two`, etc.):**
   - `oddLayer` (`U_o`) applies disjoint `π/4` Givens rotations on `{2k, 2k+1}`;
   - `evenLayer` (`U_e`) fixes site `0` and applies disjoint `π/4` Givens rotations on `{2k+1, 2k+2}`;
   - `brickworkU := oddLayer.trans evenLayer` (`U = U_e U_o`) is proved to be a unitary
     (`LinearIsometryEquiv`) with exact support radius `≤ 2` (`2 < |i - j| → ⟪e_i, U e_j⟫ = 0`);
   - Conjugating ANY bounded diagonal operator `D` gives `brickworkConj D := U D U*` obeying
     **all-power radius-four confinement** (`∀ k i j, 4 < |i - j| → ⟪e_i, (U D U*)^k e_j⟫ = 0`);
   - At EVERY even interior cut `m = 2k + 2`, the conjugated spectral projection
     `E_m = brickworkConj (coordProj m)` has exact cross-cut matrix entry
     `⟪stdBasis (2k + 2), E_{2k + 2} (stdBasis (2k + 1))⟫_ℂ = 1 / 2`, proving squared cut leakage
     `≥ 1 / 4 ≥ 1 / 8` and non-commutation with `coordProj m` across infinitely many cuts!
2. **Non-Diagonal `InjectiveCompactBandedStageSequence` Witness (`brickworkRvmStageSequence`):**
   Conjugates `failSafeSeed rvmDiagSeq` by `brickworkU` to exhibit a genuinely **non-diagonal**,
   bandwidth-`≤ 4`, compact, injective, all-time dynamically confined inhabitant of
   `InjectiveCompactBandedStageSequence` (with explicitly proved nonzero off-diagonal matrix entry
   `⟪e_0, brickworkRvmSeed e_1⟫ ≠ 0` via `brickworkRvmSeed_nondiagonal`, commuting spectral cuts
   `brickworkConj_even_cut_commutes`, and cut leakage `≥ 1/4 ≥ 1/8` via `brickworkConj_even_cut_leakage`).
3. **Window-Based Conditional Chain (`conditional_chain_from_window`):**
   Connects `HilbertPolya.PrimeRampWindow` directly (without strengthening to an eventual global
   bound) to `RiemannHypothesis` and the `C_c²(ℝ)` Weil explicit formula & positivity.
4. **Conditional Banded Non-Diagonal Zeta-Zero Realization (`banded_zeta_realization_of_estimate`):**
   Under `h : HilbertPolya.PrimeEstimate.PrimeSumEstimate`, enumerates the countable infinite
   zeta-zero multiset `Σ q : Level, Fin q.d` via `ℕ ≃ (Σ q : Level, Fin q.d)` and conjugates the
   resulting diagonal seed by `brickworkU` to obtain a **concrete non-diagonal bandwidth-`≤ 4`
   all-time radius-four confined chiral Hamiltonian on `DoubledHalfLine`** satisfying BOTH
   `IsHilbertPolyaCompact (bandedK X)` AND `IsHilbertPolyaUnboundedStrip (bandedHamiltonian X)`
   (exact signed zeta-zero ordinates `±y` with exact geometric multiplicities `ord_{1/2+iy} ζ`)!

Note on scope: `banded_zeta_realization_of_estimate` is a *conditional spectral realization*
constructed from `HilbertPolya.DirectSpectrum.Level` under `PrimeSumEstimate` (NOT `#hp_natural`);
for the **`#hp_natural`-clean, prime-built** Construction II banded operators and their conditional
spectral identification, see `PrimeHamiltonian.PrimeBandedNatural` and
`PrimeHamiltonian.PrimeBandedSpectrum`. The standalone §4 Tarski-QE finite-stage selection of
`PrimeHamiltonian` remains a paper argument in Hexagon `2612.07477v1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology
open scoped BigOperators InnerProductSpace ENNReal Classical
open PrimeHamiltonian.LimitOperator
open PrimeHamiltonian.BandedAssembly
open PrimeHamiltonian.ConcreteBandedOperator
open PrimeHamiltonian.BrickworkUnitary
open PrimeHamiltonian.UnboundedChiralHamiltonian
open PrimeHamiltonian.DynamicalConfinement
open ModularEndpoint.SpectralEndpoint
open HilbertPolya.DirectSpectrum
open HilbertPolya.DirectSpectrum.Raw

namespace PrimeHamiltonian.BandedPrimeRealization

section InfiniteBrickworkUnitary

/-- Re-export of `BrickworkUnitary.brickworkU_support_radius_le_two` for backwards compatibility. -/
theorem brickworkU_support_radius_le_two (i j : ℕ)
    (hij : 2 < Int.natAbs ((i : ℤ) - (j : ℤ))) :
    brickworkU (stdBasis j) i = 0 ∧ brickworkU.symm (stdBasis j) i = 0 :=
  PrimeHamiltonian.BrickworkUnitary.brickworkU_support_radius_le_two i j hij

/-- Re-export of `BrickworkUnitary.brickworkConj_diag_all_power_confinement` for backwards compatibility. -/
theorem brickworkConj_diag_all_power_confinement (d : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hd : ∀ n, ‖d n‖ ≤ M) :
    ∀ k i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, (brickworkConj (diagOp d M hM hd) ^ k) (stdBasis j)⟫_ℂ = 0 :=
  PrimeHamiltonian.BrickworkUnitary.brickworkConj_diag_all_power_confinement d M hM hd

/-- Re-export of `BrickworkUnitary.brickworkConj_even_cut_leakage` for backwards compatibility. -/
theorem brickworkConj_even_cut_leakage (k : ℕ) :
    let m : ℕ := 2 * k + 2
    let E : HalfLine →L[ℂ] HalfLine := brickworkConj (coordProj m)
    ⟪stdBasis m, E (stdBasis (m - 1))⟫_ℂ = (1 / 2 : ℂ) ∧
      (1 / 8 : ℝ) ≤ ‖⟪stdBasis m, E (stdBasis (m - 1))⟫_ℂ‖ ^ 2 ∧
      E * coordProj m ≠ coordProj m * E :=
  PrimeHamiltonian.BrickworkUnitary.brickworkConj_even_cut_leakage k

/-- Re-export of `BrickworkUnitary.brickworkConj_diag_entry_01` for backwards compatibility. -/
theorem brickworkConj_diag_entry_01 (d : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M) (hd : ∀ n, ‖d n‖ ≤ M) :
    ⟪stdBasis 0, brickworkConj (diagOp d M hM hd) (stdBasis 1)⟫_ℂ =
      (cRotS / 2) * (d 0 - d 1) :=
  PrimeHamiltonian.BrickworkUnitary.brickworkConj_diag_entry_01 d M hM hd

end InfiniteBrickworkUnitary

section NonDiagonalWitness

/-- Base diagonal RvM seed `failSafeSeed rvmDiagSeq ...` on `HalfLine`. -/
private noncomputable def rvmBaseSeed : HalfLine →L[ℂ] HalfLine :=
  failSafeSeed rvmDiagSeq (2 * Real.pi * Real.exp 1) (by positivity)
    (fun j => (rvmDiagSeq_gt j).le)

/-- Non-diagonal rotated RvM seed `brickworkConj rvmBaseSeed` on `HalfLine`. -/
noncomputable def brickworkRvmSeed : HalfLine →L[ℂ] HalfLine :=
  brickworkConj rvmBaseSeed

private lemma brickworkRvmSeed_sa : IsSelfAdjoint brickworkRvmSeed := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪brickworkU (rvmBaseSeed (brickworkU.symm x)), y⟫_ℂ =
    ⟪x, brickworkU (rvmBaseSeed (brickworkU.symm y))⟫_ℂ
  rw [← brickworkU.symm.inner_map_map, brickworkU.symm_apply_apply]
  have hsym := (failSafeSeed_isSelfAdjoint rvmDiagSeq (2 * Real.pi * Real.exp 1)
    (by positivity) (fun j => (rvmDiagSeq_gt j).le)).isSymmetric (brickworkU.symm x) (brickworkU.symm y)
  change ⟪(failSafeSeed rvmDiagSeq (2 * Real.pi * Real.exp 1) (by positivity)
    (fun j => (rvmDiagSeq_gt j).le) : HalfLine →ₗ[ℂ] HalfLine) (brickworkU.symm x), brickworkU.symm y⟫_ℂ = _
  rw [hsym]
  change ⟪brickworkU.symm x, rvmBaseSeed (brickworkU.symm y)⟫_ℂ = _
  rw [← brickworkU.inner_map_map, brickworkU.apply_symm_apply]

private lemma brickworkRvmSeed_pos (u : HalfLine) : 0 ≤ (⟪u, brickworkRvmSeed u⟫_ℂ).re := by
  change 0 ≤ (⟪u, brickworkU (rvmBaseSeed (brickworkU.symm u))⟫_ℂ).re
  rw [← brickworkU.symm.inner_map_map, brickworkU.symm_apply_apply]
  exact failSafeSeed_pos rvmDiagSeq (2 * Real.pi * Real.exp 1) (by positivity)
    (fun j => (rvmDiagSeq_gt j).le) (brickworkU.symm u)

private lemma brickworkRvmSeed_norm_le :
    ‖brickworkRvmSeed‖ ≤ (1 + (2 * Real.pi * Real.exp 1) ^ 2)⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  change ‖brickworkU (rvmBaseSeed (brickworkU.symm x))‖ ≤ _
  rw [brickworkU.norm_map]
  calc
    ‖rvmBaseSeed (brickworkU.symm x)‖
        ≤ ‖rvmBaseSeed‖ * ‖brickworkU.symm x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 + (2 * Real.pi * Real.exp 1) ^ 2)⁻¹ * ‖x‖ := by
          rw [brickworkU.symm.norm_map]
          exact mul_le_mul_of_nonneg_right
            (failSafeSeed_norm_le rvmDiagSeq (2 * Real.pi * Real.exp 1) (by positivity)
              (fun j => (rvmDiagSeq_gt j).le))
            (norm_nonneg x)

private lemma brickworkRvm_ceil_lt_one :
    (1 + (2 * Real.pi * Real.exp 1) ^ 2)⁻¹ < (1 : ℝ) := by
  rw [inv_lt_one_iff₀]
  right
  have hpos : (0 : ℝ) < 2 * Real.pi * Real.exp 1 := by positivity
  nlinarith

private lemma brickworkRvmSeed_power_conf :
    ∀ k i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, (brickworkRvmSeed ^ k) (stdBasis j)⟫_ℂ = 0 := by
  unfold brickworkRvmSeed rvmBaseSeed failSafeSeed
  exact BrickworkUnitary.brickworkConj_diag_all_power_confinement _ _ _ _

private noncomputable def brickworkRvmBandedSeq : BandedStageSequence where
  stage _ := brickworkRvmSeed
  inc _ := 0
  ceil := (1 + (2 * Real.pi * Real.exp 1) ^ 2)⁻¹
  ceil_lt_one := brickworkRvm_ceil_lt_one
  inc_summable := summable_zero
  stage_step _ := by simp
  stage_sa _ := brickworkRvmSeed_sa
  stage_pos _ := brickworkRvmSeed_pos
  stage_norm_le _ := brickworkRvmSeed_norm_le
  stage_power_conf _ := brickworkRvmSeed_power_conf

private lemma brickworkRvmSeed_injective : Function.Injective brickworkRvmSeed := by
  intro x y hxy
  rw [brickworkRvmSeed, brickworkConj_apply, brickworkConj_apply] at hxy
  have h1 : rvmBaseSeed (brickworkU.symm x) = rvmBaseSeed (brickworkU.symm y) :=
    brickworkU.injective hxy
  rw [rvmBaseSeed] at h1
  have h2 : brickworkU.symm x = brickworkU.symm y :=
    failSafeSeed_injective rvmDiagSeq (2 * Real.pi * Real.exp 1) (by positivity)
      (fun j => (rvmDiagSeq_gt j).le) h1
  exact brickworkU.symm.injective h2

private lemma brickworkRvmSeed_col_le (j : ℕ) :
    ‖brickworkRvmSeed (stdBasis j)‖ ≤ (1 + (rvmDiagSeq (j - 2)) ^ 2)⁻¹ := by
  rw [brickworkRvmSeed, brickworkConj_apply, brickworkU.norm_map]
  let w := brickworkU.symm (stdBasis j)
  let y := rvmBaseSeed w
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]
    rw [brickworkU.symm.norm_map]
    unfold stdBasis
    simp [lp.norm_single]
  have hsum_w : Summable (fun m : ℕ => ‖w m‖ ^ 2) := lp_summable_sq w
  have hsum_y : Summable (fun m : ℕ => ‖y m‖ ^ 2) := lp_summable_sq y
  have hbd_sq : ‖y‖ ^ 2 ≤ ((1 + (rvmDiagSeq (j - 2)) ^ 2)⁻¹) ^ 2 := by
    rw [lp_norm_sq_tsum y]
    have h1 : (∑' m : ℕ, ‖w m‖ ^ 2) = 1 := by rw [← lp_norm_sq_tsum w, hw_norm, one_pow]
    have hmul : ((1 + (rvmDiagSeq (j - 2)) ^ 2)⁻¹) ^ 2 =
        ∑' m : ℕ, ((1 + (rvmDiagSeq (j - 2)) ^ 2)⁻¹) ^ 2 * ‖w m‖ ^ 2 := by
      rw [tsum_mul_left, h1, mul_one]
    rw [hmul]
    refine hsum_y.tsum_le_tsum (fun m => ?_) (hsum_w.mul_left _)
    by_cases hmj : 2 < Int.natAbs ((m : ℤ) - (j : ℤ))
    · have hw0 : w m = 0 := (BrickworkUnitary.brickworkU_support_radius_le_two m j hmj).2
      change ‖(((1 + (rvmDiagSeq m) ^ 2)⁻¹ : ℝ) : ℂ) * w m‖ ^ 2 ≤ _
      rw [hw0, mul_zero, norm_zero, zero_pow two_ne_zero]
      positivity
    · have hm_ge : j - 2 ≤ m := by omega
      have hrvm : rvmDiagSeq (j - 2) ≤ rvmDiagSeq m := rvmDiagSeq_strictMono.monotone hm_ge
      have hpos1 : 0 < rvmDiagSeq (j - 2) := rvmDiagSeq_pos (j - 2)
      have hinv_le : (1 + (rvmDiagSeq m) ^ 2)⁻¹ ≤ (1 + (rvmDiagSeq (j - 2)) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith)
      change ‖(((1 + (rvmDiagSeq m) ^ 2)⁻¹ : ℝ) : ℂ) * w m‖ ^ 2 ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hinv_le 2) (sq_nonneg _)
  nlinarith [norm_nonneg y, show (0 : ℝ) ≤ (1 + (rvmDiagSeq (j - 2)) ^ 2)⁻¹ by positivity]

private lemma brickworkRvmBandedSeq_assembled_inj :
    Function.Injective (assembledSeed brickworkRvmBandedSeq) := by
  have hlim := assembledSeed_tendsto brickworkRvmBandedSeq
  have hEq : assembledSeed brickworkRvmBandedSeq = brickworkRvmSeed :=
    tendsto_nhds_unique hlim tendsto_const_nhds
  rw [hEq]
  exact brickworkRvmSeed_injective

/-- Genuine **non-diagonal** inhabitant of `InjectiveCompactBandedStageSequence` obtained by
conjugating the RvM reference diagonal by the infinite two-layer `π/4` brickwork unitary `U = U_e U_o`. -/
noncomputable def brickworkRvmStageSequence : InjectiveCompactBandedStageSequence :=
  { brickworkRvmBandedSeq with
    columnBound := fun j => (1 + (rvmDiagSeq (j - 2)) ^ 2)⁻¹
    columnBound_tendsto := by
      have hsub : Tendsto (fun j : ℕ => j - 2) atTop atTop :=
        tendsto_atTop_atTop.mpr fun N => ⟨N + 2, fun j hj => by omega⟩
      exact failSafeSeed_rvm_col_tendsto.comp hsub
    stage_col_le := fun _ j => brickworkRvmSeed_col_le j
    assembled_inj := brickworkRvmBandedSeq_assembled_inj }

/-- **Genuine Non-Diagonality of `brickworkRvmSeed`:**
`⟪e_0, brickworkRvmSeed e_1⟫_ℂ ≠ 0` (since `rvmDiagSeq 0 < rvmDiagSeq 1`). -/
theorem brickworkRvmSeed_nondiagonal :
    ⟪stdBasis 0, brickworkRvmSeed (stdBasis 1)⟫_ℂ ≠ 0 := by
  unfold brickworkRvmSeed rvmBaseSeed failSafeSeed
  rw [BrickworkUnitary.brickworkConj_diag_entry_01]
  have hc_ne : cRotS / 2 ≠ 0 := by
    apply div_ne_zero _ (by norm_num)
    dsimp only [cRotS]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne')
  have hlt : rvmDiagSeq 0 < rvmDiagSeq 1 := rvmDiagSeq_strictMono (by norm_num : (0 : ℕ) < 1)
  have hpos0 : 0 < rvmDiagSeq 0 := rvmDiagSeq_pos 0
  have hlt_inv : (1 + (rvmDiagSeq 1) ^ 2)⁻¹ < (1 + (rvmDiagSeq 0) ^ 2)⁻¹ :=
    inv_strictAnti₀ (by positivity) (by nlinarith)
  have hsub_ne : (((1 + (rvmDiagSeq 0) ^ 2)⁻¹ : ℝ) : ℂ) -
      (((1 + (rvmDiagSeq 1) ^ 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hlt_inv.ne')
  exact mul_ne_zero hc_ne hsub_ne

/-- **Spectral-Projection Commutation for Even Brickwork Cuts:**
For every `k : ℕ`, the cut-leakage projection `brickworkConj (coordProj (2k + 2))` commutes with
`brickworkRvmSeed` (identifying it as a genuine spectral projection of `brickworkRvmSeed`). -/
theorem brickworkConj_even_cut_commutes (k : ℕ) :
    brickworkConj (coordProj (2 * k + 2)) * brickworkRvmSeed =
      brickworkRvmSeed * brickworkConj (coordProj (2 * k + 2)) := by
  unfold brickworkRvmSeed rvmBaseSeed failSafeSeed
  exact brickworkConj_diag_comm_cut _ _ _ _ (2 * k + 2)

end NonDiagonalWitness

section WindowConditionalChain

/--
**Exact Window-Based Conditional Chain (`PrimeHamiltonian`, Theorem 8.4 core):**
Directly from `HilbertPolya.PrimeRampWindow` (matching the window hypothesis `(P)` of
`PrimeHamiltonian` without strengthening to an eventual global bound), proves `RiemannHypothesis`
and the `C_c²(ℝ)` Weil explicit formula & positivity.
-/
theorem conditional_chain_from_window (hW : HilbertPolya.PrimeRampWindow) :
    RiemannHypothesis ∧
      (∀ f : ℝ → ℂ, HilbertPolya.IsCc2Test f →
        (HilbertPolya.weilFormZetaFull f).re =
          ∑' r : ℝ, (HilbertPolya.zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) *
            ‖HilbertPolya.fourierEval f r‖ ^ 2 ∧
        0 ≤ (HilbertPolya.weilFormZetaFull f).re) := by
  have hRH : RiemannHypothesis :=
    HilbertPolya.DirectSpectrum.rh_of_estimate
      (HilbertPolya.PrimeEstimate.estimate_of_window hW)
  exact ⟨hRH, fun f hf =>
    ⟨HilbertPolya.weilExplicitFormula_of_isCc2_of_rh hRH hf,
     HilbertPolya.weilPositivity_of_rh hRH hf⟩⟩

end WindowConditionalChain

section ConditionalBandedZetaRealization

private lemma countable_level : Countable Level := by
  have hcov : (Set.univ : Set Level) = ⋃ n : ℕ, {q : Level | q.y < (n : ℝ)} := by
    ext q
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact exists_nat_gt q.y
  have hcnt : (Set.univ : Set Level).Countable := by
    rw [hcov]
    exact Set.countable_iUnion fun n => (Level.below_finite (n : ℝ)).countable
  exact Set.countable_univ_iff.mp hcnt

/-- Under `PrimeSumEstimate`, the zeta-zero multiset `Σ q : Level, Fin q.d` is countably infinite,
giving an explicit bijection `ℕ ≃ (Σ q : Level, Fin q.d)`. -/
noncomputable def levelIndexEquiv (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate) :
    ℕ ≃ (Σ q : Level, Fin q.d) := by
  letI : Countable Level := countable_level
  letI : Countable (Σ q : Level, Fin q.d) := inferInstance
  letI : Encodable (Σ q : Level, Fin q.d) := Encodable.ofCountable _
  letI : Infinite Level := infinite_levels h
  letI : Infinite (Σ q : Level, Fin q.d) :=
    Infinite.of_injective (fun q : Level => (⟨q, ⟨0, q.d_pos⟩⟩ : Σ q : Level, Fin q.d))
      (fun a b hab => by simpa using congrArg Sigma.fst hab)
  exact (Denumerable.ofEncodableOfInfinite (Σ q : Level, Fin q.d)).eqv.symm

lemma level_x_le_cfBudget (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate) (q : Level) :
    q.x ≤ HilbertPolya.PrimeJacobi.cfBudget HilbertPolya.PrimeJacobi.primeJacobiMoment := by
  let hD := dataOfEstimate h
  have he1 : (1 : ℝ) ≤ (hD.d q : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (hD.hd_pos q)
  have hdx : (hD.d q : ℝ) * q.x ≤
      HilbertPolya.PrimeJacobi.cfBudget HilbertPolya.PrimeJacobi.primeJacobiMoment :=
    hD.dx_le_c q
  exact (le_mul_of_one_le_left q.x_pos.le he1).trans hdx

/-- Conditional banded non-diagonal zeta-zero seed `X_zeta = U diag((1 + y_n²)⁻¹) U*` on `HalfLine`. -/
noncomputable def zetaBandSeed (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate) :
    HalfLine →L[ℂ] HalfLine :=
  let e := levelIndexEquiv h
  let c : ℝ := HilbertPolya.PrimeJacobi.cfBudget HilbertPolya.PrimeJacobi.primeJacobiMoment
  have hbd : ∀ n : ℕ, ‖(((e n).1.x : ℝ) : ℂ)‖ ≤ c := fun n => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (e n).1.x_pos]
    exact level_x_le_cfBudget h (e n).1
  brickworkConj (diagOp (fun n : ℕ => (((e n).1.x : ℝ) : ℂ)) c (dataOfEstimate h).hc_pos.le hbd)

/-- Unitary equivalence `HalfLine ≃ₗᵢ[ℂ] ℓ²(Σ q : Level, Fin q.d)` diagonalizing `zetaBandSeed h`. -/
noncomputable def zetaBandHalfChart (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate) :
    HalfLine ≃ₗᵢ[ℂ] lp (fun _ : (Σ q : Level, Fin q.d) => ℂ) 2 :=
  brickworkU.symm.trans (lpReindex (levelIndexEquiv h))

private noncomputable def zetaBandDoubledFwd (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate)
    (p : DoubledHalfLine) : lp (fun _ : Direct.Tag => ℂ) 2 :=
  let u1 := zetaBandHalfChart h p.fst
  let u2 := zetaBandHalfChart h p.snd
  ⟨fun q => if q.2 then u2 q.1 else u1 q.1, by
    refine HilbertPolya.PrimeJacobi.memℓp_two_of_summable_sq ?_
    have h1 : Summable (fun idx : (Σ q : Level, Fin q.d) => ‖u1 idx‖ ^ 2) := lp_summable_sq u1
    have h2 : Summable (fun idx : (Σ q : Level, Fin q.d) => ‖u2 idx‖ ^ 2) := lp_summable_sq u2
    refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    refine (h1.add h2).congr fun idx => ?_
    rw [tsum_fintype, Fintype.sum_bool]
    change ‖u1 idx‖ ^ 2 + ‖u2 idx‖ ^ 2 = ‖u2 idx‖ ^ 2 + ‖u1 idx‖ ^ 2
    ring⟩

private lemma zetaBandDoubledFwd_norm (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate)
    (p : DoubledHalfLine) : ‖zetaBandDoubledFwd h p‖ = ‖p‖ := by
  let u1 := zetaBandHalfChart h p.fst
  let u2 := zetaBandHalfChart h p.snd
  have heq_sq : ‖zetaBandDoubledFwd h p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [lp_norm_sq_tsum (zetaBandDoubledFwd h p), WithLp.prod_norm_sq_eq_of_L2]
    have hs : Summable (fun q : Direct.Tag => ‖zetaBandDoubledFwd h p q‖ ^ 2) :=
      lp_summable_sq (zetaBandDoubledFwd h p)
    rw [hs.tsum_prod]
    have h1 : Summable (fun idx : (Σ q : Level, Fin q.d) => ‖u1 idx‖ ^ 2) := lp_summable_sq u1
    have h2 : Summable (fun idx : (Σ q : Level, Fin q.d) => ‖u2 idx‖ ^ 2) := lp_summable_sq u2
    have hrew : (∑' idx : (Σ q : Level, Fin q.d), ∑' b : Bool, ‖zetaBandDoubledFwd h p (idx, b)‖ ^ 2) =
        ∑' idx : (Σ q : Level, Fin q.d), (‖u1 idx‖ ^ 2 + ‖u2 idx‖ ^ 2) := by
      refine tsum_congr fun idx => ?_
      rw [tsum_fintype, Fintype.sum_bool]
      change ‖u2 idx‖ ^ 2 + ‖u1 idx‖ ^ 2 = ‖u1 idx‖ ^ 2 + ‖u2 idx‖ ^ 2
      ring
    rw [hrew, h1.tsum_add h2, ← lp_norm_sq_tsum u1, ← lp_norm_sq_tsum u2]
    have hn1 : ‖u1‖ = ‖p.fst‖ := (zetaBandHalfChart h).norm_map p.fst
    have hn2 : ‖u2‖ = ‖p.snd‖ := (zetaBandHalfChart h).norm_map p.snd
    rw [hn1, hn2]
  nlinarith [norm_nonneg (zetaBandDoubledFwd h p), norm_nonneg p]

/-- Unitary equivalence `DoubledHalfLine ≃ₗᵢ[ℂ] ℓ²(Tag)` diagonalizing `bandedK (zetaBandSeed h)`. -/
noncomputable def zetaBandDoubledChart (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate) :
    DoubledHalfLine ≃ₗᵢ[ℂ] lp (fun _ : Direct.Tag => ℂ) 2 :=
  LinearIsometryEquiv.mk
    { toFun := zetaBandDoubledFwd h
      invFun := fun f =>
        WithLp.toLp 2
          ((zetaBandHalfChart h).symm ⟨fun a => f (a, false), by
            refine HilbertPolya.PrimeJacobi.memℓp_two_of_summable_sq ?_
            exact (lp_summable_sq f).comp_injective fun a b hab => by simpa using congrArg Prod.fst hab⟩,
           (zetaBandHalfChart h).symm ⟨fun a => f (a, true), by
            refine HilbertPolya.PrimeJacobi.memℓp_two_of_summable_sq ?_
            exact (lp_summable_sq f).comp_injective fun a b hab => by simpa using congrArg Prod.fst hab⟩)
      map_add' := fun p q => by
        ext ⟨a, b⟩
        cases b
        · change (zetaBandHalfChart h (p.fst + q.fst)) a =
            (zetaBandHalfChart h p.fst) a + (zetaBandHalfChart h q.fst) a
          rw [map_add]; rfl
        · change (zetaBandHalfChart h (p.snd + q.snd)) a =
            (zetaBandHalfChart h p.snd) a + (zetaBandHalfChart h q.snd) a
          rw [map_add]; rfl
      map_smul' := fun c p => by
        ext ⟨a, b⟩
        cases b
        · change (zetaBandHalfChart h (c • p.fst)) a = c * (zetaBandHalfChart h p.fst) a
          rw [map_smul]; rfl
        · change (zetaBandHalfChart h (c • p.snd)) a = c * (zetaBandHalfChart h p.snd) a
          rw [map_smul]; rfl
      left_inv := fun p => by
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · change (zetaBandHalfChart h).symm (zetaBandHalfChart h p.fst) = p.fst
          exact (zetaBandHalfChart h).symm_apply_apply p.fst
        · change (zetaBandHalfChart h).symm (zetaBandHalfChart h p.snd) = p.snd
          exact (zetaBandHalfChart h).symm_apply_apply p.snd
      right_inv := fun f => by
        ext ⟨a, b⟩
        cases b
        · change (zetaBandHalfChart h ((zetaBandHalfChart h).symm _)) a = f (a, false)
          rw [(zetaBandHalfChart h).apply_symm_apply]
        · change (zetaBandHalfChart h ((zetaBandHalfChart h).symm _)) a = f (a, true)
          rw [(zetaBandHalfChart h).apply_symm_apply] }
    (zetaBandDoubledFwd_norm h)

private lemma zetaBandHalfChart_seed_action (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate)
    (f : HalfLine) (i : Σ q : Level, Fin q.d) :
    zetaBandHalfChart h (zetaBandSeed h f) i = ((i.1.x : ℝ) : ℂ) * zetaBandHalfChart h f i := by
  unfold zetaBandHalfChart zetaBandSeed
  simp only [LinearIsometryEquiv.trans_apply, lpReindex_apply, brickworkConj_apply,
    brickworkU.symm_apply_apply, diagOp_apply, Equiv.apply_symm_apply]

private lemma zetaBandSeed_norm_lt_one (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate) :
    ‖zetaBandSeed h‖ < 1 := by
  let c : ℝ := HilbertPolya.PrimeJacobi.cfBudget HilbertPolya.PrimeJacobi.primeJacobiMoment
  have hc_lt : c < 1 := HilbertPolya.PrimeJacobi.cfBudget_lt_one HilbertPolya.PrimeJacobi.primeJacobiMoment
  have hc_pos : 0 < c := (dataOfEstimate h).hc_pos
  have hle : ‖zetaBandSeed h‖ ≤ c := by
    refine ContinuousLinearMap.opNorm_le_bound _ hc_pos.le fun u => ?_
    unfold zetaBandSeed
    rw [brickworkConj_apply, brickworkU.norm_map]
    refine (ContinuousLinearMap.le_opNorm _ (brickworkU.symm u)).trans ?_
    rw [brickworkU.symm.norm_map]
    exact mul_le_mul_of_nonneg_right (diagOp_norm_le _ _ _ _) (norm_nonneg u)
  exact lt_of_le_of_lt hle hc_lt

private lemma zetaBandDoubledChart_apply_false (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate)
    (p : DoubledHalfLine) (a : Σ q : Level, Fin q.d) :
    zetaBandDoubledChart h p (a, false) = zetaBandHalfChart h p.fst a := rfl

private lemma zetaBandDoubledChart_apply_true (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate)
    (p : DoubledHalfLine) (a : Σ q : Level, Fin q.d) :
    zetaBandDoubledChart h p (a, true) = zetaBandHalfChart h p.snd a := rfl

private lemma banded_chart_K0_action
    (halfU : HalfLine ≃ₗᵢ[ℂ] lp (fun _ : (Σ q : Level, Fin q.d) => ℂ) 2)
    (X : HalfLine →L[ℂ] HalfLine) (hnormX : ‖X‖ < 1)
    (hX : ∀ (f : HalfLine) (i : Σ q : Level, Fin q.d),
      halfU (X f) i = ((i.1.x : ℝ) : ℂ) * halfU f i)
    (f : HalfLine) (i : Σ q : Level, Fin q.d) :
    halfU (bandedK0 X f) i = Direct.node i.1 * halfU f i := by
  have h34_norm : ‖(3 / 4 : ℂ) • X‖ < 1 := by
    rw [norm_smul]
    have h34 : ‖(3 / 4 : ℂ)‖ = (3 / 4 : ℝ) := by norm_num
    rw [h34]; linarith [norm_nonneg X]
  have hu34 : IsUnit (1 - (3 / 4 : ℂ) • X) :=
    (Units.oneSub (R := HalfLine →L[ℂ] HalfLine) ((3 / 4 : ℂ) • X) h34_norm).isUnit
  let v := Ring.inverse (1 - (3 / 4 : ℂ) • X) f
  have hv : v - (3 / 4 : ℂ) • X v = f := by
    change ((1 - (3 / 4 : ℂ) • X) * Ring.inverse (1 - (3 / 4 : ℂ) • X)) f = f
    rw [Ring.mul_inverse_cancel _ hu34]; rfl
  have hfv : halfU f i = (1 - (3 / 4 : ℂ) * ((i.1.x : ℝ) : ℂ)) * halfU v i := by
    have h1 := congrArg (fun u => halfU u i) hv.symm
    rw [map_sub, map_smul, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, hX] at h1
    linear_combination h1
  change halfU (X v) i = _
  rw [hX, hfv, ← Direct.fraction i.1]
  have hden_pos : (0 : ℝ) < 1 - 3 * i.1.x / 4 := by
    have hxlt := i.1.x_lt
    linarith
  have hden_ne : (1 : ℂ) - (3 / 4 : ℂ) * ((i.1.x : ℝ) : ℂ) ≠ 0 := by
    have hcast : ((1 - 3 * i.1.x / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
    convert hcast using 1
    push_cast; ring
  have hfrac : ((i.1.x / (1 - 3 * i.1.x / 4) : ℝ) : ℂ) =
      ((i.1.x : ℝ) : ℂ) / (1 - (3 / 4 : ℂ) * ((i.1.x : ℝ) : ℂ)) := by
    push_cast; ring
  have h43 : (4 : ℂ) - ((i.1.x : ℝ) : ℂ) * 3 ≠ 0 := by
    intro h0
    apply hden_ne
    linear_combination h0 / 4
  rw [hfrac]
  field_simp [hden_ne, h43]

private lemma banded_chart_K_action
    (halfU : HalfLine ≃ₗᵢ[ℂ] lp (fun _ : (Σ q : Level, Fin q.d) => ℂ) 2)
    (dblU : DoubledHalfLine ≃ₗᵢ[ℂ] lp (fun _ : Direct.Tag => ℂ) 2)
    (hdbl_false : ∀ p a, dblU p (a, false) = halfU p.fst a)
    (hdbl_true : ∀ p a, dblU p (a, true) = halfU p.snd a)
    (X : HalfLine →L[ℂ] HalfLine) (hnormX : ‖X‖ < 1)
    (hX : ∀ (f : HalfLine) (i : Σ q : Level, Fin q.d),
      halfU (X f) i = ((i.1.x : ℝ) : ℂ) * halfU f i)
    (p : DoubledHalfLine) (i : Direct.Tag) :
    dblU (bandedK X p) i = Direct.weight i * dblU p i := by
  rcases i with ⟨a, b⟩
  cases b
  · rw [hdbl_false, hdbl_false]
    exact banded_chart_K0_action halfU X hnormX hX p.fst a
  · rw [hdbl_true, hdbl_true]
    exact banded_chart_K0_action halfU X hnormX hX p.snd a

private lemma banded_chart_Q_action (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate)
    (halfU : HalfLine ≃ₗᵢ[ℂ] lp (fun _ : (Σ q : Level, Fin q.d) => ℂ) 2)
    (X : HalfLine →L[ℂ] HalfLine) (hnormX : ‖X‖ < 1)
    (hX : ∀ (f : HalfLine) (i : Σ q : Level, Fin q.d),
      halfU (X f) i = ((i.1.x : ℝ) : ℂ) * halfU f i)
    (f : HalfLine) (i : Σ q : Level, Fin q.d) :
    halfU (bandedQ X f) i = ((1 / i.1.y : ℝ) : ℂ) * halfU f i := by
  have hc_lt : HilbertPolya.PrimeJacobi.cfBudget HilbertPolya.PrimeJacobi.primeJacobiMoment < 1 :=
    HilbertPolya.PrimeJacobi.cfBudget_lt_one HilbertPolya.PrimeJacobi.primeJacobiMoment
  have h1 := root_of_ratio halfU X (fun i => i.1.y) (fun i => i.1.y_pos) hc_lt
    (fun i => level_x_le_cfBudget h i.1)
    ((Units.oneSub (R := HalfLine →L[ℂ] HalfLine) X hnormX).isUnit) hX
  exact h1.2 f i

private lemma banded_chart_R_action (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate)
    (halfU : HalfLine ≃ₗᵢ[ℂ] lp (fun _ : (Σ q : Level, Fin q.d) => ℂ) 2)
    (dblU : DoubledHalfLine ≃ₗᵢ[ℂ] lp (fun _ : Direct.Tag => ℂ) 2)
    (hdbl_false : ∀ p a, dblU p (a, false) = halfU p.fst a)
    (hdbl_true : ∀ p a, dblU p (a, true) = halfU p.snd a)
    (X : HalfLine →L[ℂ] HalfLine) (hnormX : ‖X‖ < 1)
    (hX : ∀ (f : HalfLine) (i : Σ q : Level, Fin q.d),
      halfU (X f) i = ((i.1.x : ℝ) : ℂ) * halfU f i)
    (p : DoubledHalfLine) (i : Direct.Tag) :
    ((HilbertPolya.PrimeJacobi.sumDiffUnitary HalfLine).trans dblU)
        (bandedBoundedInv X p) i =
      ((1 / Direct.freq i.1.1 i.2 : ℝ) : ℂ) *
        ((HilbertPolya.PrimeJacobi.sumDiffUnitary HalfLine).trans dblU) p i := by
  rcases i with ⟨⟨q, k⟩, b⟩
  cases b
  · rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, hdbl_false, hdbl_false]
    simp only [Direct.freq, Bool.false_eq_true, ↓reduceIte]
    change halfU (HilbertPolya.PrimeJacobi.sumDiffUnitary HalfLine (HilbertPolya.PrimeJacobi.swapOp (bandedQ X) p)).fst ⟨q, k⟩ = _
    rw [HilbertPolya.PrimeJacobi.sumDiffUnitary_swapOp_fst, banded_chart_Q_action h halfU X hnormX hX]
  · rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, hdbl_true, hdbl_true]
    simp only [Direct.freq, ↓reduceIte]
    change halfU (HilbertPolya.PrimeJacobi.sumDiffUnitary HalfLine (HilbertPolya.PrimeJacobi.swapOp (bandedQ X) p)).snd ⟨q, k⟩ = _
    rw [HilbertPolya.PrimeJacobi.sumDiffUnitary_swapOp_snd]
    have hn := congrArg
      (fun z : lp (fun _ : (Σ q : Level, Fin q.d) => ℂ) 2 => z ⟨q, k⟩)
      (map_neg halfU (bandedQ X (HilbertPolya.PrimeJacobi.sumDiffUnitary HalfLine p).snd))
    refine hn.trans ?_
    change -(halfU (bandedQ X (HilbertPolya.PrimeJacobi.sumDiffUnitary HalfLine p).snd) ⟨q, k⟩) = _
    rw [banded_chart_Q_action h halfU X hnormX hX, div_neg, Complex.ofReal_neg, neg_mul]

theorem banded_realization_of_chart (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate)
    (halfU : HalfLine ≃ₗᵢ[ℂ] lp (fun _ : (Σ q : Level, Fin q.d) => ℂ) 2)
    (dblU : DoubledHalfLine ≃ₗᵢ[ℂ] lp (fun _ : Direct.Tag => ℂ) 2)
    (hdbl_false : ∀ p a, dblU p (a, false) = halfU p.fst a)
    (hdbl_true : ∀ p a, dblU p (a, true) = halfU p.snd a)
    (X : HalfLine →L[ℂ] HalfLine) (hnormX : ‖X‖ < 1)
    (hX_action : ∀ (f : HalfLine) (i : Σ q : Level, Fin q.d),
      halfU (X f) i = ((i.1.x : ℝ) : ℂ) * halfU f i) :
    let H := bandedHamiltonian X
    let R := bandedBoundedInv X
    let K := bandedK X
    IsCompactOperator X ∧
      IsSelfAdjoint X ∧
      (∀ u : HalfLine, 0 ≤ (⟪u, X u⟫_ℂ).re) ∧
      Function.Injective X ∧
      chiralGamma * R + R * chiralGamma = 0 ∧
      Direct.Paired H K ∧
      HilbertPolya.IsHilbertPolyaCompact K ∧
      HilbertPolya.IsHilbertPolyaUnboundedStrip H ∧
      (∀ z : ℂ, ¬ Point H z →
        ∃ S : DoubledHalfLine →L[ℂ] DoubledHalfLine, Shift H z S ∧ IsCompactOperator S) := by
  intro H R K
  have hX_fin : ∀ ε : ℝ, 0 < ε → {i : Σ q : Level, Fin q.d | ε ≤ ‖((i.1.x : ℝ) : ℂ)‖}.Finite := by
    intro ε hε
    have hs : {q : Level | ε ≤ ‖((q.x : ℝ) : ℂ)‖}.Finite := by
      refine (Level.below_finite (1 / ε + 1)).subset ?_
      intro q hq
      change ε ≤ ‖((q.x : ℝ) : ℂ)‖ at hq
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos q.x_pos, Level.x] at hq
      have hb : 1 + q.y ^ 2 ≤ 1 / ε := by
        rw [le_div_iff₀ hε, mul_comm]
        exact (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + q.y ^ 2)).mp hq
      change q.y < 1 / ε + 1
      nlinarith [sq_nonneg (q.y - 1 / 2)]
    let S := {q : Level // ε ≤ ‖((q.x : ℝ) : ℂ)‖}
    let : Finite S := hs.to_subtype
    let eqv : {i : Σ q : Level, Fin q.d // ε ≤ ‖((i.1.x : ℝ) : ℂ)‖} ≃ (Σ q : S, Fin q.1.d) :=
      { toFun := fun i => ⟨⟨i.1.1, i.2⟩, i.1.2⟩
        invFun := fun a => ⟨⟨a.1.1, a.2⟩, a.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let : Finite {i : Σ q : Level, Fin q.d // ε ≤ ‖((i.1.x : ℝ) : ℂ)‖} :=
      Finite.of_equiv _ eqv.symm
    exact Set.toFinite _
  have hcX : IsCompactOperator X :=
    Coordinates.compact halfU X (fun i => ((i.1.x : ℝ) : ℂ)) hX_action hX_fin
  have hsaX : IsSelfAdjoint X :=
    Coordinates.selfAdjoint halfU X (fun i => ((i.1.x : ℝ) : ℂ)) hX_action
      (fun i => Complex.conj_ofReal _)
  have hinjX : Function.Injective X :=
    LinearMap.ker_eq_bot.mp (Coordinates.kernel halfU X (fun i => ((i.1.x : ℝ) : ℂ))
      hX_action (fun i => Complex.ofReal_ne_zero.mpr i.1.x_pos.ne'))
  have hposX : ∀ u : HalfLine, 0 ≤ (⟪u, X u⟫_ℂ).re := by
    intro u
    rw [← halfU.inner_map_map, lp.inner_eq_tsum (𝕜 := ℂ)]
    have hsumm := lp.summable_inner (𝕜 := ℂ) (halfU u) (halfU (X u))
    rw [Complex.re_tsum hsumm]
    refine tsum_nonneg fun i => ?_
    rw [hX_action]
    simp only [RCLike.inner_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    nlinarith [mul_nonneg i.1.x_pos.le (sq_nonneg (halfU u i).re),
      mul_nonneg i.1.x_pos.le (sq_nonneg (halfU u i).im)]
  have hK_action : ∀ (p : DoubledHalfLine) (i : Direct.Tag),
      dblU (K p) i = Direct.weight i * dblU p i :=
    banded_chart_K_action halfU dblU hdbl_false hdbl_true X hnormX hX_action
  have hK_hit : ∀ μ : ℂ,
      Module.End.HasEigenvalue (K : DoubledHalfLine →ₗ[ℂ] DoubledHalfLine) μ ↔
        ∃ ρ, HilbertPolya.IsNontrivialZero ρ ∧ HilbertPolya.mu ρ = μ := by
    intro μ
    rw [Coordinates.eigen dblU K Direct.weight hK_action]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i.1.1.pos, (Direct.split_root h _ _).mpr ⟨i.1.1, hi, Or.inl rfl⟩⟩
    · rintro ⟨ρ, hρ⟩
      obtain ⟨q, hq, _⟩ := (Direct.split_root h _ _).mp hρ
      exact ⟨(⟨q, ⟨0, q.d_pos⟩⟩, false), hq⟩
  have hK_orders : ∀ μ : ℂ,
      Module.finrank ℂ (Module.End.eigenspace (K : DoubledHalfLine →ₗ[ℂ] DoubledHalfLine) μ) =
        ∑ᶠ (ρ : ℂ) (_ : HilbertPolya.IsNontrivialZero ρ ∧ HilbertPolya.mu ρ = μ),
          HilbertPolya.zeroOrder ρ := by
    intro μ
    by_cases hm : ∃ q : Level, Direct.node q = μ
    · obtain ⟨q, rfl⟩ := hm
      let : Fintype {i : Direct.Tag // Direct.weight i = Direct.node q} :=
        Fintype.ofEquiv _ (Direct.fibre q)
      rw [Coordinates.dimension dblU K Direct.weight hK_action,
        Fintype.card_congr (Direct.fibre q).symm]
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_two]
      exact (Direct.sum_node h q).symm
    · have hs (ρ : ℂ) : ρ ∈ (∅ : Finset ℂ) ↔
          HilbertPolya.IsNontrivialZero ρ ∧ HilbertPolya.mu ρ = μ := by
        rw [Direct.split_root h]
        constructor
        · intro he; exact (Finset.notMem_empty ρ he).elim
        · rintro ⟨q, hq, _⟩; exact (hm ⟨q, hq⟩).elim
      let : IsEmpty {i : Direct.Tag // Direct.weight i = μ} := ⟨fun z => hm ⟨z.1.1.1, z.2⟩⟩
      let : Fintype {i : Direct.Tag // Direct.weight i = μ} := Fintype.ofIsEmpty
      rw [Coordinates.dimension dblU K Direct.weight hK_action,
        Direct.sum_at _ _ hs, Finset.sum_empty, Fintype.card_ofIsEmpty]
  let signedC : DoubledHalfLine ≃ₗᵢ[ℂ] lp (fun _ : Direct.Tag => ℂ) 2 :=
    (HilbertPolya.PrimeJacobi.sumDiffUnitary HalfLine).trans dblU
  have hscaled : ∀ (z : ℂ) (p : DoubledHalfLine) (i : Direct.Tag),
      signedC ((z • R : DoubledHalfLine →L[ℂ] DoubledHalfLine) p) i =
        Direct.scaledWeight z i * signedC p i := by
    intro z p i
    change signedC (z • R p) i = _
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply]
    change z * signedC (R p) i = _
    rw [banded_chart_R_action h halfU dblU hdbl_false hdbl_true X hnormX hX_action,
      Direct.scaledWeight, mul_assoc]
  have hpkg := bandedHamiltonian_full_package hcX hsaX hposX hinjX hnormX
  have hg : InverseGraph H R := hpkg.2.2.1
  have hH_hit : ∀ z : ℂ, Point H z ↔ HilbertPolya.IsNontrivialZero (1 / 2 + z * Complex.I) := by
    intro z
    rw [hg.point z, Coordinates.eigen signedC (z • R) (Direct.scaledWeight z) (hscaled z),
      Direct.identify h]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i.1.1, i.2, (Direct.scaled_iff z i).mp hi⟩
    · rintro ⟨q, b, he⟩
      exact ⟨(⟨q, ⟨0, q.d_pos⟩⟩, b), (Direct.scaled_iff z (⟨q, ⟨0, q.d_pos⟩⟩, b)).mpr he⟩
  have hH_orders : ∀ z : ℂ,
      Module.finrank ℂ (LinearMap.ker (H.toFun - z • H.domain.subtype)) =
        if HilbertPolya.IsNontrivialZero (1 / 2 + z * Complex.I)
          then HilbertPolya.zeroOrder (1 / 2 + z * Complex.I) else 0 := by
    intro z
    by_cases hz : HilbertPolya.IsNontrivialZero (1 / 2 + z * Complex.I)
    · simp only [hz, ↓reduceIte]
      obtain ⟨q, b, rfl⟩ := (Direct.identify h z).mp hz
      let : Fintype {i : Direct.Tag // Direct.scaledWeight (Direct.freq q b : ℂ) i = 1} :=
        Fintype.ofEquiv _ (Direct.signed_fibre q b)
      rw [(hg.fibreEquiv _).finrank_eq,
        Coordinates.dimension signedC ((Direct.freq q b : ℂ) • R)
          (Direct.scaledWeight (Direct.freq q b : ℂ)) (hscaled _) 1,
        Fintype.card_congr (Direct.signed_fibre q b).symm, Fintype.card_fin]
      exact (Direct.order_sign q b).2.symm
    · simp only [hz, ↓reduceIte]
      let : IsEmpty {i : Direct.Tag // Direct.scaledWeight z i = 1} :=
        ⟨fun v => hz ((Direct.identify h z).mpr
          ⟨v.1.1.1, v.1.2, (Direct.scaled_iff z v.1).mp v.2⟩)⟩
      let : Fintype {i : Direct.Tag // Direct.scaledWeight z i = 1} := Fintype.ofIsEmpty
      rw [(hg.fibreEquiv z).finrank_eq,
        Coordinates.dimension signedC (z • R) (Direct.scaledWeight z) (hscaled z) 1,
        Fintype.card_ofIsEmpty]
  exact ⟨hcX, hsaX, hposX, hinjX,
    chiralGamma_anticomm_bandedBoundedInv X,
    hpkg.2.2.2.2.2.1,
    ⟨hpkg.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.1,
      fun μ => ⟨hK_hit μ, hK_orders μ⟩⟩,
    ⟨hpkg.1, hH_hit, hH_orders, hpkg.2.2.2.2.2.2.2.2.2.1⟩,
    hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/--
**Conditional Banded Non-Diagonal Zeta-Zero Realization (`PrimeHamiltonian`, Theorem 1.1 synthesis):**
Under `h : HilbertPolya.PrimeEstimate.PrimeSumEstimate`, the concrete brickwork-rotated seed
`X := zetaBandSeed h` on `HalfLine = ℓ²(ℕ, ℂ)` (constructed from `HilbertPolya.DirectSpectrum.Level`
via `levelIndexEquiv h` and conjugated by `brickworkU`; NOT prime-built and NOT `#hp_natural`) gives
a chiral Hamiltonian `H := bandedHamiltonian X` and compact partner `K := bandedK X` on
`DoubledHalfLine` satisfying:
1. Compactness, self-adjointness, positivity, injectivity, and strict contraction `‖X‖ < 1`;
2. **All-power radius-four confinement** (`⟪e_i, X^k e_j⟫ = 0` for `|i - j| > 4`) AND
   **all-time unitary Schrödinger evolution confinement** (for every `j : ℕ`, `ψ(t)` solves
   `d/dt ψ = -i H ψ` with `ψ(0) = (e_j, 0)`, `‖ψ(t)‖ = 1`, and zero leakage outside `|i - j| ≤ 4`
   for ALL `t ∈ ℝ`);
3. **Exact chiral anticommutation** `Γ R + R Γ = 0` and **exact resolvent pair** `Paired H K`;
4. **Exact compact zeta-zero spectrum with multiplicities:** `IsHilbertPolyaCompact K`;
5. **Exact signed unbounded zeta-zero spectrum with exact geometric multiplicities:**
   `IsHilbertPolyaUnboundedStrip H` and compact shifted resolvents off the point spectrum.
(See also the companion unconditional brickwork theorems `brickworkConj_even_cut_leakage`,
`brickworkConj_even_cut_commutes`, and `brickworkRvmSeed_nondiagonal`.)
-/
theorem banded_zeta_realization_of_estimate (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate) :
    let X := zetaBandSeed h
    let H := bandedHamiltonian X
    let R := bandedBoundedInv X
    let K := bandedK X
    IsCompactOperator X ∧
      IsSelfAdjoint X ∧
      (∀ u : HalfLine, 0 ≤ (⟪u, X u⟫_ℂ).re) ∧
      Function.Injective X ∧
      ‖X‖ < 1 ∧
      (∀ k i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
        ⟪stdBasis i, (X ^ k) (stdBasis j)⟫_ℂ = 0) ∧
      (∀ j : ℕ, ∃ ψ : ℝ → DoubledHalfLine,
        ψ 0 = WithLp.toLp 2 (stdBasis j, 0) ∧
        (∀ t : ℝ, ∃ ht : ψ t ∈ H.domain,
          HasDerivAt ψ ((-Complex.I) • H ⟨ψ t, ht⟩) t) ∧
        (∀ t : ℝ, ‖ψ t‖ = 1) ∧
        (∀ t : ℝ, ∀ i : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
          ⟪WithLp.toLp 2 (stdBasis i, 0), ψ t⟫_ℂ = 0 ∧
          ⟪WithLp.toLp 2 (0, stdBasis i), ψ t⟫_ℂ = 0)) ∧
      chiralGamma * R + R * chiralGamma = 0 ∧
      Direct.Paired H K ∧
      HilbertPolya.IsHilbertPolyaCompact K ∧
      HilbertPolya.IsHilbertPolyaUnboundedStrip H ∧
      (∀ z : ℂ, ¬ Point H z →
        ∃ S : DoubledHalfLine →L[ℂ] DoubledHalfLine, Shift H z S ∧ IsCompactOperator S) := by
  have hnormX : ‖zetaBandSeed h‖ < 1 := zetaBandSeed_norm_lt_one h
  have hconfX : ∀ k i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, (zetaBandSeed h ^ k) (stdBasis j)⟫_ℂ = 0 := by
    unfold zetaBandSeed
    exact BrickworkUnitary.brickworkConj_diag_all_power_confinement _ _ _ _
  obtain ⟨hcX, hsaX, hposX, hinjX, hanti, hpair, hcomp, hunb, hshift⟩ :=
    banded_realization_of_chart h (zetaBandHalfChart h) (zetaBandDoubledChart h)
      (zetaBandDoubledChart_apply_false h) (zetaBandDoubledChart_apply_true h)
      (zetaBandSeed h) hnormX (zetaBandHalfChart_seed_action h)
  refine ⟨hcX, hsaX, hposX, hinjX, hnormX, hconfX, ?_, hanti, hpair, hcomp, hunb, hshift⟩
  intro j
  exact ⟨schrodingerOrbit hcX hsaX hposX hinjX hnormX hconfX j,
    schrodingerOrbit_all_time_confinement hcX hsaX hposX hinjX hnormX hconfX j⟩

end ConditionalBandedZetaRealization

#print axioms BandedPrimeRealization.brickworkU_support_radius_le_two
#print axioms BandedPrimeRealization.brickworkConj_diag_all_power_confinement
#print axioms BandedPrimeRealization.brickworkConj_even_cut_leakage
#print axioms BandedPrimeRealization.brickworkConj_diag_entry_01
#print axioms brickworkRvmSeed_nondiagonal
#print axioms brickworkConj_even_cut_commutes
#print axioms brickworkRvmStageSequence
#print axioms conditional_chain_from_window
#print axioms banded_zeta_realization_of_estimate

end PrimeHamiltonian.BandedPrimeRealization
