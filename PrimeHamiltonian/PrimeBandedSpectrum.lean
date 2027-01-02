import PrimeHamiltonian.PrimeBandedNatural
import PrimeHamiltonian.BandedPrimeRealization
import Mathlib.Tactic

/-!
# Conditional Spectral Theorem for the `#hp_natural` Prime-Built Banded Operator (`PrimeHamiltonian`, Thm. 1.1 & §§4–5, 8)

This module connects the **100% `#hp_natural`-clean, prime-built, non-diagonal banded operators**
of `PrimeHamiltonian.PrimeBandedNatural` (`primeBandedSeed`, `primeBandedK`,
`primeBandedBoundedInv`, `primeBandedHamiltonian`, and the genuinely non-constant growing-block
stage sequence `primeInductiveStage`) to the exact zeta-zero spectrum under
`HilbertPolya.PrimeEstimate.PrimeSumEstimate` (and directly under `HilbertPolya.PrimeRampWindow`):

1. **Non-Triggering of the RvM Fallback & Exact Prime-Spectrum Identification:**
   Under `h : PrimeSumEstimate`, `dataOfEstimate h` diagonalizes `primeGradedX` via
   `D.gradeUnitary : PrimeGradedSpace ≃ₗᵢ[ℂ] ℓ²(Σ q : Level, Fin q.d)`. Using
   `Coordinates.eigen` and `Coordinates.dimension`, we prove:
   - `posEigValEquivLevel h : PosEigVal primeGradedX ≃ Level` preserving eigenvalues;
   - `posEigIndexEquivLevel h : PosEigIndex primeGradedX ≃ (Σ q : Level, Fin q.d)` preserving
     eigenvalues and exact geometric multiplicities `q.d = ord_{1/2+iq.y} ζ`;
   - **`primeGradedX_posEigIndex_infinite h : Infinite (PosEigIndex primeGradedX)`**, proving
     that the RvM fail-safe branch in `primeSortedEig` is **never triggered** under
     `PrimeSumEstimate` (or `PrimeRampWindow`);
   - **`primeSortedEig_eq_level_x h n : primeSortedEig n = (primeCanonicalLevelEquiv h n).1.x`**.
2. **Full Conditional Spectral Realization of the `#hp_natural` Prime-Built Banded Hamiltonian
   (`primeBanded_realization_of_estimate`, `primeBanded_realization_of_window`):**
   Proves that the **zero-free, `#hp_natural`-verified** operators `X := primeBandedSeed`,
   `K := primeBandedK`, `R := primeBandedBoundedInv`, and `H := primeBandedHamiltonian` satisfy:
   - compactness, self-adjointness, positivity, injectivity, and strict contraction `‖X‖ < 1`;
   - **all-power radius-four confinement** (`⟪e_i, X^k e_j⟫ = 0` for `|i - j| > 4`) AND
     **all-time unitary Schrödinger evolution confinement** (`schrodingerOrbit_all_time_confinement`);
   - **exact chiral anticommutation** `Γ R + R Γ = 0` and **exact resolvent pair** `Direct.Paired H K`;
   - **exact compact zeta-zero spectrum with multiplicities:** `IsHilbertPolyaCompact primeBandedK`;
   - **exact signed unbounded zeta-zero spectrum with exact geometric multiplicities:**
     `IsHilbertPolyaUnboundedStrip primeBandedHamiltonian` and compact shifted resolvents off the
     point spectrum;
   - **genuine non-diagonality without assuming simplicity of zeta zeros:** infinitely many nonzero
     off-diagonal entries `⟪e_{2k+1}, X e_{2k+2}⟫ ≠ 0`, plus infinitely many commuting finite-rank
     orthogonal eigenbasis projections `E_{2k+2} = U P_{2k+2} U*` with exact cross-cut entry `1/2`
     and squared cut leakage `≥ 1/4 ≥ 1/8` (coinciding with the unique Borel spectral projection at
     every even cut with a spectral gap `λ_{2k+1} > λ_{2k+2}`);
   - **genuinely non-constant, nonzero growing-block inductive assembly:**
     `primeBandedInjectiveCompactSequence` is a nonzero (`∀ n, stage n ≠ 0`), non-constant
     (`∀ n, stage (n + 1) ≠ stage n`), `#hp_natural`-verified inhabitant of
     `InjectiveCompactBandedStageSequence` whose limit is `primeBandedSeed`.

**Honest scope note:** The operator `primeBandedSeed` is `#hp_natural`-clean and constructed
strictly from prime sums (via Construction I's `primeGradedX` and the brickwork unitary `brickworkU`),
while the standalone §4 Tarski-QE / multi-scale `L_{b,k}` rational-enclosure selection algorithm
of Hexagon `2612.07477v1` (without routing through `primeGradedX`) remains a paper argument.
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
open PrimeHamiltonian.BandedPrimeRealization
open PrimeHamiltonian.PrimeBandedNatural
open ModularEndpoint.SpectralEndpoint
open HilbertPolya.DirectSpectrum
open HilbertPolya.DirectSpectrum.Raw

namespace PrimeHamiltonian.PrimeBandedSpectrum

section NonConstantInjectiveCompactWitness

/-- Genuinely **non-constant**, **non-diagonal**, **`#hp_natural`-clean** prime-built inhabitant
of `InjectiveCompactBandedStageSequence` whose limit is `primeBandedSeed`. -/
noncomputable def primeBandedInjectiveCompactSequence : InjectiveCompactBandedStageSequence :=
  { primeBandedStageSequence with
    columnBound := fun j => primeSortedEig (j - 2)
    columnBound_tendsto := by
      have hsub : Tendsto (fun j : ℕ => j - 2) atTop atTop :=
        tendsto_atTop_atTop.mpr fun N => ⟨N + 2, fun j hj => by omega⟩
      exact primeSortedEig_tendsto_zero.comp hsub
    stage_col_le := primeInductiveStage_col_le
    assembled_inj := by
      rw [assembledSeed_primeBandedStageSequence]
      exact primeBandedSeed_inj }

theorem primeBandedInjectiveCompactSequence_limit_and_nonconstant :
    assembledSeed primeBandedInjectiveCompactSequence.toBandedStageSequence = primeBandedSeed ∧
      (∀ n : ℕ, primeBandedInjectiveCompactSequence.stage (n + 1) ≠
        primeBandedInjectiveCompactSequence.stage n) :=
  ⟨assembledSeed_primeBandedStageSequence, primeInductiveStage_nonconstant⟩

end NonConstantInjectiveCompactWitness

section ConditionalSpectralBridge

private lemma primeGradedX_action (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate)
    (v : PrimeGradedSpace) (idx : Σ q : Level, Fin q.d) :
    (dataOfEstimate h).gradeUnitary (primeGradedX v) idx =
      ((idx.1.x : ℝ) : ℂ) * (dataOfEstimate h).gradeUnitary v idx :=
  (dataOfEstimate h).gradeUnitary_gradedX v idx

private lemma primeGradedX_hasEigenvalue_iff (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate)
    (r : ℝ) :
    Module.End.HasEigenvalue (primeGradedX : PrimeGradedSpace →ₗ[ℂ] PrimeGradedSpace) (r : ℂ) ↔
      ∃ q : Level, q.x = r :=
  (Coordinates.eigen (dataOfEstimate h).gradeUnitary primeGradedX
    (fun idx : (dataOfEstimate h).LiftedIndex => ((idx.1.x : ℝ) : ℂ))
    (primeGradedX_action h) (r : ℂ)).trans
    ⟨fun ⟨idx, hidx⟩ => ⟨idx.1, Complex.ofReal_injective hidx⟩,
     fun ⟨q, hq⟩ => ⟨⟨q, ⟨0, q.d_pos⟩⟩, congrArg Complex.ofReal hq⟩⟩

/-- Explicit bijection `PosEigVal primeGradedX ≃ Level` under `PrimeSumEstimate`. -/
noncomputable def posEigValEquivLevel (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate) :
    PosEigVal primeGradedX ≃ Level := by
  let inv : Level → PosEigVal primeGradedX := fun q =>
    ⟨q.x, q.x_pos, q.x_lt, (primeGradedX_hasEigenvalue_iff h q.x).mpr ⟨q, rfl⟩⟩
  have hbij : Function.Bijective inv := by
    constructor
    · intro q₁ q₂ hEq
      exact Level.x_inj (congrArg Subtype.val hEq)
    · intro r
      obtain ⟨q, hq⟩ := (primeGradedX_hasEigenvalue_iff h r.1).mp r.2.2.2
      exact ⟨q, Subtype.ext hq⟩
  exact (Equiv.ofBijective inv hbij).symm

lemma posEigValEquivLevel_symm_val (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate) (q : Level) :
    ((posEigValEquivLevel h).symm q).1 = q.x := rfl

lemma posEigValEquivLevel_x (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate)
    (r : PosEigVal primeGradedX) :
    (posEigValEquivLevel h r).x = r.1 := by
  have h1 : ((posEigValEquivLevel h).symm (posEigValEquivLevel h r)).1 = r.1 :=
    congrArg Subtype.val ((posEigValEquivLevel h).symm_apply_apply r)
  exact (posEigValEquivLevel_symm_val h (posEigValEquivLevel h r)).symm.trans h1

/-- Exact multiplicity identity `eigMult primeGradedX ((posEigValEquivLevel h).symm q) = q.d`. -/
theorem eigMult_primeGradedX_eq_level_d (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate)
    (q : Level) :
    eigMult primeGradedX ((posEigValEquivLevel h).symm q) = q.d := by
  let fibEquiv : Fin q.d ≃
      { idx : (dataOfEstimate h).LiftedIndex // ((idx.1.x : ℝ) : ℂ) = (q.x : ℂ) } :=
    Equiv.ofBijective (fun k => ⟨⟨q, k⟩, rfl⟩)
      ⟨fun a b hab => by
          have h1 := congrArg
            (fun z : { idx : (dataOfEstimate h).LiftedIndex // _ } => z.1.2.val) hab
          exact Fin.ext h1,
       fun ⟨⟨p, k⟩, hpx⟩ => by
          have hp : p = q := Level.x_inj (Complex.ofReal_injective hpx)
          subst hp
          exact ⟨k, rfl⟩⟩
  let : Fintype { idx : (dataOfEstimate h).LiftedIndex // ((idx.1.x : ℝ) : ℂ) = (q.x : ℂ) } :=
    Fintype.ofEquiv _ fibEquiv
  have hdim : Module.finrank ℂ
      (Module.End.eigenspace (primeGradedX : PrimeGradedSpace →ₗ[ℂ] PrimeGradedSpace) (q.x : ℂ)) =
      Fintype.card { idx : (dataOfEstimate h).LiftedIndex // ((idx.1.x : ℝ) : ℂ) = (q.x : ℂ) } :=
    @Coordinates.dimension _ _ _ _ (dataOfEstimate h).gradeUnitary primeGradedX
      (fun idx : (dataOfEstimate h).LiftedIndex => ((idx.1.x : ℝ) : ℂ))
      (primeGradedX_action h) (q.x : ℂ) inferInstance
  unfold eigMult
  rw [posEigValEquivLevel_symm_val, hdim, Fintype.card_congr fibEquiv.symm, Fintype.card_fin]

/-- Explicit multiplicity-preserving bijection `PosEigIndex primeGradedX ≃ (Σ q : Level, Fin q.d)`. -/
noncomputable def posEigIndexEquivLevel (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate) :
    PosEigIndex primeGradedX ≃ (Σ q : Level, Fin q.d) :=
  Equiv.sigmaCongr (posEigValEquivLevel h) fun r =>
    finCongr (by
      have hr : r = (posEigValEquivLevel h).symm (posEigValEquivLevel h r) :=
        ((posEigValEquivLevel h).symm_apply_apply r).symm
      conv_lhs => rw [hr]
      exact eigMult_primeGradedX_eq_level_d h (posEigValEquivLevel h r))

lemma posEigIndexEquivLevel_x (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate)
    (idx : PosEigIndex primeGradedX) :
    (posEigIndexEquivLevel h idx).1.x = idx.1.1 :=
  posEigValEquivLevel_x h idx.1

/-- **Non-Triggering of the RvM Fallback:** Under `PrimeSumEstimate`, `PosEigIndex primeGradedX`
is infinite, so `primeSortedEig` ALWAYS selects the prime-built eigenvalue branch (never the RvM
fallback). -/
theorem primeGradedX_posEigIndex_infinite (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate) :
    Infinite (PosEigIndex primeGradedX) := by
  have : Infinite Level := infinite_levels h
  have : Infinite (Σ q : Level, Fin q.d) :=
    Infinite.of_injective (fun q : Level => (⟨q, ⟨0, q.d_pos⟩⟩ : Σ q : Level, Fin q.d))
      (fun a b hab => by simpa using congrArg Sigma.fst hab)
  exact Infinite.of_injective (posEigIndexEquivLevel h).symm (posEigIndexEquivLevel h).symm.injective

/-- Canonical decreasing bijection `ℕ ≃ (Σ q : Level, Fin q.d)` induced by `primeSortedEig` under
`PrimeSumEstimate`. -/
noncomputable def primeCanonicalLevelEquiv (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate) :
    ℕ ≃ (Σ q : Level, Fin q.d) :=
  (eigRankEquiv primeGradedX_compact primeGradedX_sa (primeGradedX_posEigIndex_infinite h)).symm.trans
    (posEigIndexEquivLevel h)

/-- Exact identification of the `#hp_natural`-clean sequence `primeSortedEig` with the sorted
zeta-zero spectral values `(1 + y²)⁻¹` under `PrimeSumEstimate`. -/
theorem primeSortedEig_eq_level_x (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate) (n : ℕ) :
    primeSortedEig n = (primeCanonicalLevelEquiv h n).1.x := by
  unfold primeSortedEig primeCanonicalLevelEquiv
  have hinf := primeGradedX_posEigIndex_infinite h
  simp only [hinf, ↓reduceDIte]
  exact (posEigIndexEquivLevel_x h _).symm

/-- Unitary half-line chart `HalfLine ≃ₗᵢ[ℂ] ℓ²(Σ q : Level, Fin q.d)` diagonalizing the
`#hp_natural`-clean `primeBandedSeed`. -/
noncomputable def primeBandedHalfChart (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate) :
    HalfLine ≃ₗᵢ[ℂ] lp (fun _ : (Σ q : Level, Fin q.d) => ℂ) 2 :=
  brickworkU.symm.trans (lpReindex (primeCanonicalLevelEquiv h))

private noncomputable def doubleChartFwd {I : Type}
    (halfU : HalfLine ≃ₗᵢ[ℂ] lp (fun _ : I => ℂ) 2)
    (p : DoubledHalfLine) : lp (fun _ : I × Bool => ℂ) 2 :=
  let u1 := halfU p.fst
  let u2 := halfU p.snd
  ⟨fun q => if q.2 then u2 q.1 else u1 q.1, by
    refine HilbertPolya.PrimeJacobi.memℓp_two_of_summable_sq ?_
    have h1 : Summable (fun idx : I => ‖u1 idx‖ ^ 2) := lp_summable_sq u1
    have h2 : Summable (fun idx : I => ‖u2 idx‖ ^ 2) := lp_summable_sq u2
    refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    refine (h1.add h2).congr fun idx => ?_
    rw [tsum_fintype, Fintype.sum_bool]
    change ‖u1 idx‖ ^ 2 + ‖u2 idx‖ ^ 2 = ‖u2 idx‖ ^ 2 + ‖u1 idx‖ ^ 2
    ring⟩

private lemma doubleChartFwd_norm {I : Type}
    (halfU : HalfLine ≃ₗᵢ[ℂ] lp (fun _ : I => ℂ) 2)
    (p : DoubledHalfLine) : ‖doubleChartFwd halfU p‖ = ‖p‖ := by
  let u1 := halfU p.fst
  let u2 := halfU p.snd
  have heq_sq : ‖doubleChartFwd halfU p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [lp_norm_sq_tsum (doubleChartFwd halfU p), WithLp.prod_norm_sq_eq_of_L2]
    have hs : Summable (fun q : I × Bool => ‖doubleChartFwd halfU p q‖ ^ 2) :=
      lp_summable_sq (doubleChartFwd halfU p)
    rw [hs.tsum_prod]
    have h1 : Summable (fun idx : I => ‖u1 idx‖ ^ 2) := lp_summable_sq u1
    have h2 : Summable (fun idx : I => ‖u2 idx‖ ^ 2) := lp_summable_sq u2
    have hrew : (∑' idx : I, ∑' b : Bool, ‖doubleChartFwd halfU p (idx, b)‖ ^ 2) =
        ∑' idx : I, (‖u1 idx‖ ^ 2 + ‖u2 idx‖ ^ 2) := by
      refine tsum_congr fun idx => ?_
      rw [tsum_fintype, Fintype.sum_bool]
      change ‖u2 idx‖ ^ 2 + ‖u1 idx‖ ^ 2 = ‖u1 idx‖ ^ 2 + ‖u2 idx‖ ^ 2
      ring
    rw [hrew, h1.tsum_add h2, ← lp_norm_sq_tsum u1, ← lp_norm_sq_tsum u2]
    have hn1 : ‖u1‖ = ‖p.fst‖ := halfU.norm_map p.fst
    have hn2 : ‖u2‖ = ‖p.snd‖ := halfU.norm_map p.snd
    rw [hn1, hn2]
  nlinarith [norm_nonneg (doubleChartFwd halfU p), norm_nonneg p]

/-- Generic doubled unitary chart `DoubledHalfLine ≃ₗᵢ[ℂ] ℓ²(I × Bool)` factored over an opaque
half-line chart `halfU` so `isDefEq` never unfolds concrete `LinearIsometryEquiv` terms. -/
private noncomputable def doubleChartOfHalf {I : Type}
    (halfU : HalfLine ≃ₗᵢ[ℂ] lp (fun _ : I => ℂ) 2) :
    DoubledHalfLine ≃ₗᵢ[ℂ] lp (fun _ : I × Bool => ℂ) 2 :=
  LinearIsometryEquiv.mk
    { toFun := doubleChartFwd halfU
      invFun := fun f =>
        WithLp.toLp 2
          (halfU.symm ⟨fun a => f (a, false), by
            refine HilbertPolya.PrimeJacobi.memℓp_two_of_summable_sq ?_
            exact (lp_summable_sq f).comp_injective fun a b hab => by simpa using congrArg Prod.fst hab⟩,
           halfU.symm ⟨fun a => f (a, true), by
            refine HilbertPolya.PrimeJacobi.memℓp_two_of_summable_sq ?_
            exact (lp_summable_sq f).comp_injective fun a b hab => by simpa using congrArg Prod.fst hab⟩)
      map_add' := fun p q => by
        ext ⟨a, b⟩
        cases b
        · change (halfU (p.fst + q.fst)) a = (halfU p.fst) a + (halfU q.fst) a
          rw [map_add]; rfl
        · change (halfU (p.snd + q.snd)) a = (halfU p.snd) a + (halfU q.snd) a
          rw [map_add]; rfl
      map_smul' := fun c p => by
        ext ⟨a, b⟩
        cases b
        · change (halfU (c • p.fst)) a = c * (halfU p.fst) a
          rw [map_smul]; rfl
        · change (halfU (c • p.snd)) a = c * (halfU p.snd) a
          rw [map_smul]; rfl
      left_inv := fun p => by
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · change halfU.symm (halfU p.fst) = p.fst
          exact halfU.symm_apply_apply p.fst
        · change halfU.symm (halfU p.snd) = p.snd
          exact halfU.symm_apply_apply p.snd
      right_inv := fun f => by
        ext ⟨a, b⟩
        cases b
        · change (halfU (halfU.symm _)) a = f (a, false)
          rw [halfU.apply_symm_apply]
        · change (halfU (halfU.symm _)) a = f (a, true)
          rw [halfU.apply_symm_apply] }
    (doubleChartFwd_norm halfU)

/-- Unitary doubled chart `DoubledHalfLine ≃ₗᵢ[ℂ] ℓ²(Direct.Tag)` diagonalizing `primeBandedK`. -/
noncomputable def primeBandedDoubledChart (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate) :
    DoubledHalfLine ≃ₗᵢ[ℂ] lp (fun _ : Direct.Tag => ℂ) 2 :=
  doubleChartOfHalf (primeBandedHalfChart h)

private lemma primeBandedDoubledChart_apply_false (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate)
    (p : DoubledHalfLine) (a : Σ q : Level, Fin q.d) :
    primeBandedDoubledChart h p (a, false) = primeBandedHalfChart h p.fst a := rfl

private lemma primeBandedDoubledChart_apply_true (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate)
    (p : DoubledHalfLine) (a : Σ q : Level, Fin q.d) :
    primeBandedDoubledChart h p (a, true) = primeBandedHalfChart h p.snd a := rfl

private lemma primeBandedHalfChart_seed_action (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate)
    (f : HalfLine) (i : Σ q : Level, Fin q.d) :
    primeBandedHalfChart h (primeBandedSeed f) i =
      ((i.1.x : ℝ) : ℂ) * primeBandedHalfChart h f i := by
  unfold primeBandedHalfChart primeBandedSeed primeDiagOp
  simp only [LinearIsometryEquiv.trans_apply, lpReindex_apply, brickworkConj_apply,
    brickworkU.symm_apply_apply, diagOp_apply]
  rw [primeSortedEig_eq_level_x h, Equiv.apply_symm_apply]

/--
**Main Theorem (Construction II `#hp_natural` Prime-Built Realization from `PrimeSumEstimate`):**
Under `h : HilbertPolya.PrimeEstimate.PrimeSumEstimate`, the **zero-free, `#hp_natural`-verified,
prime-built** non-diagonal banded seed `X := primeBandedSeed`, compact partner `K := primeBandedK`,
bounded chiral inverse `R := primeBandedBoundedInv`, and unbounded chiral Hamiltonian
`H := primeBandedHamiltonian` (assembled as the norm limit of the genuinely non-constant growing-block
stage sequence `primeInductiveStage`) satisfy:
1. Compactness, self-adjointness, positivity, injectivity, and strict contraction `‖X‖ < 1`;
2. **All-power radius-four confinement** (`⟪e_i, X^k e_j⟫ = 0` for `|i - j| > 4`) AND
   **all-time unitary Schrödinger evolution confinement** (for every `j : ℕ`, exact unitary orbit
   `ψ(t) = e^{-i t H}(e_j, 0)` with zero leakage outside `|i - j| ≤ 4` for ALL `t ∈ ℝ`);
3. **Genuine non-diagonality without simplicity assumptions:** infinitely many nonzero off-diagonal
   matrix entries `⟪e_{2k+1}, X e_{2k+2}⟫ ≠ 0`, plus infinitely many commuting finite-rank
   orthogonal eigenbasis (reducing) projections `E_{2k+2}` with exact cross-cut entry `1/2` and
   squared cut leakage `≥ 1/4 ≥ 1/8` (unique Borel spectral projection at every gapped even cut);
4. **Exact chiral anticommutation** `Γ R + R Γ = 0` and **exact resolvent pair** `Direct.Paired H K`;
5. **Exact compact zeta-zero spectrum with multiplicities:** `IsHilbertPolyaCompact K`;
6. **Exact signed unbounded zeta-zero spectrum with exact geometric multiplicities:**
   `IsHilbertPolyaUnboundedStrip H` and compact shifted resolvents off the point spectrum.
-/
theorem primeBanded_realization_of_estimate (h : HilbertPolya.PrimeEstimate.PrimeSumEstimate) :
    IsCompactOperator primeBandedSeed ∧
      IsSelfAdjoint primeBandedSeed ∧
      (∀ u : HalfLine, 0 ≤ (⟪u, primeBandedSeed u⟫_ℂ).re) ∧
      Function.Injective primeBandedSeed ∧
      ‖primeBandedSeed‖ < 1 ∧
      (∀ k i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
        ⟪stdBasis i, (primeBandedSeed ^ k) (stdBasis j)⟫_ℂ = 0) ∧
      (∀ j : ℕ, ∃ ψ : ℝ → DoubledHalfLine,
        ψ 0 = WithLp.toLp 2 (stdBasis j, 0) ∧
        (∀ t : ℝ, ∃ ht : ψ t ∈ primeBandedHamiltonian.domain,
          HasDerivAt ψ ((-Complex.I) • primeBandedHamiltonian ⟨ψ t, ht⟩) t) ∧
        (∀ t : ℝ, ‖ψ t‖ = 1) ∧
        (∀ t : ℝ, ∀ i : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
          ⟪WithLp.toLp 2 (stdBasis i, 0), ψ t⟫_ℂ = 0 ∧
          ⟪WithLp.toLp 2 (0, stdBasis i), ψ t⟫_ℂ = 0)) ∧
      (∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
        ⟪stdBasis (2 * k + 1), primeBandedSeed (stdBasis (2 * k + 2))⟫_ℂ ≠ 0) ∧
      (∀ k : ℕ,
        let m : ℕ := 2 * k + 2
        let E : HalfLine →L[ℂ] HalfLine := brickworkConj (coordProj m)
        E * primeBandedSeed = primeBandedSeed * E ∧
          ⟪stdBasis m, E (stdBasis (m - 1))⟫_ℂ = (1 / 2 : ℂ) ∧
          (1 / 8 : ℝ) ≤ ‖⟪stdBasis m, E (stdBasis (m - 1))⟫_ℂ‖ ^ 2 ∧
          E * coordProj m ≠ coordProj m * E) ∧
      chiralGamma * primeBandedBoundedInv + primeBandedBoundedInv * chiralGamma = 0 ∧
      Direct.Paired primeBandedHamiltonian primeBandedK ∧
      HilbertPolya.IsHilbertPolyaCompact primeBandedK ∧
      HilbertPolya.IsHilbertPolyaUnboundedStrip primeBandedHamiltonian ∧
      (∀ z : ℂ, ¬ Point primeBandedHamiltonian z →
        ∃ S : DoubledHalfLine →L[ℂ] DoubledHalfLine,
          Shift primeBandedHamiltonian z S ∧ IsCompactOperator S) := by
  have hnormX : ‖primeBandedSeed‖ < 1 := primeBandedSeed_norm_lt_one
  have hconfX := primeBandedSeed_all_power_confinement
  obtain ⟨hcX, hsaX, hposX, hinjX, hanti, hpair, hcomp, hunb, hshift⟩ :=
    banded_realization_of_chart h (primeBandedHalfChart h) (primeBandedDoubledChart h)
      (primeBandedDoubledChart_apply_false h) (primeBandedDoubledChart_apply_true h)
      primeBandedSeed hnormX (primeBandedHalfChart_seed_action h)
  refine ⟨hcX, hsaX, hposX, hinjX, hnormX, hconfX, ?_,
    primeBandedSeed_infinitely_nondiagonal,
    primeBandedSeed_even_cut_properties,
    hanti, hpair, hcomp, hunb, hshift⟩
  intro j
  exact ⟨schrodingerOrbit hcX hsaX hposX hinjX hnormX hconfX j,
    schrodingerOrbit_all_time_confinement hcX hsaX hposX hinjX hnormX hconfX j⟩

/-- **Direct Window Realization (`PrimeHamiltonian`, Theorem 1.1 & Theorem 8.4):**
Directly from the window hypothesis `hW : HilbertPolya.PrimeRampWindow`, establishes the full
spectral realization of the `#hp_natural`-clean prime-built banded operators `primeBandedSeed`,
`primeBandedK`, `primeBandedBoundedInv`, and `primeBandedHamiltonian`. -/
theorem primeBanded_realization_of_window (hW : HilbertPolya.PrimeRampWindow) :
    IsCompactOperator primeBandedSeed ∧
      IsSelfAdjoint primeBandedSeed ∧
      (∀ u : HalfLine, 0 ≤ (⟪u, primeBandedSeed u⟫_ℂ).re) ∧
      Function.Injective primeBandedSeed ∧
      ‖primeBandedSeed‖ < 1 ∧
      (∀ k i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
        ⟪stdBasis i, (primeBandedSeed ^ k) (stdBasis j)⟫_ℂ = 0) ∧
      (∀ j : ℕ, ∃ ψ : ℝ → DoubledHalfLine,
        ψ 0 = WithLp.toLp 2 (stdBasis j, 0) ∧
        (∀ t : ℝ, ∃ ht : ψ t ∈ primeBandedHamiltonian.domain,
          HasDerivAt ψ ((-Complex.I) • primeBandedHamiltonian ⟨ψ t, ht⟩) t) ∧
        (∀ t : ℝ, ‖ψ t‖ = 1) ∧
        (∀ t : ℝ, ∀ i : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
          ⟪WithLp.toLp 2 (stdBasis i, 0), ψ t⟫_ℂ = 0 ∧
          ⟪WithLp.toLp 2 (0, stdBasis i), ψ t⟫_ℂ = 0)) ∧
      (∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
        ⟪stdBasis (2 * k + 1), primeBandedSeed (stdBasis (2 * k + 2))⟫_ℂ ≠ 0) ∧
      (∀ k : ℕ,
        let m : ℕ := 2 * k + 2
        let E : HalfLine →L[ℂ] HalfLine := brickworkConj (coordProj m)
        E * primeBandedSeed = primeBandedSeed * E ∧
          ⟪stdBasis m, E (stdBasis (m - 1))⟫_ℂ = (1 / 2 : ℂ) ∧
          (1 / 8 : ℝ) ≤ ‖⟪stdBasis m, E (stdBasis (m - 1))⟫_ℂ‖ ^ 2 ∧
          E * coordProj m ≠ coordProj m * E) ∧
      chiralGamma * primeBandedBoundedInv + primeBandedBoundedInv * chiralGamma = 0 ∧
      Direct.Paired primeBandedHamiltonian primeBandedK ∧
      HilbertPolya.IsHilbertPolyaCompact primeBandedK ∧
      HilbertPolya.IsHilbertPolyaUnboundedStrip primeBandedHamiltonian ∧
      (∀ z : ℂ, ¬ Point primeBandedHamiltonian z →
        ∃ S : DoubledHalfLine →L[ℂ] DoubledHalfLine,
          Shift primeBandedHamiltonian z S ∧ IsCompactOperator S) :=
  primeBanded_realization_of_estimate (HilbertPolya.PrimeEstimate.estimate_of_window hW)

end ConditionalSpectralBridge

#hp_natural primeBandedSeed
#hp_natural primeBandedK
#hp_natural primeBandedBoundedInv
#hp_natural primeBandedHamiltonian
#hp_natural primeInductiveStage
#hp_natural primeBandedInjectiveCompactSequence
#print axioms primeBandedInjectiveCompactSequence_limit_and_nonconstant
#print axioms eigMult_primeGradedX_eq_level_d
#print axioms primeGradedX_posEigIndex_infinite
#print axioms primeSortedEig_eq_level_x
#print axioms primeBanded_realization_of_estimate
#print axioms primeBanded_realization_of_window

end PrimeHamiltonian.PrimeBandedSpectrum
