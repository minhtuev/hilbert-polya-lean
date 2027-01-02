import PrimeHamiltonian.BrickworkUnitary
import HilbertPolya.DirectSpectrum.Graded
import HilbertPolya.DirectSpectrum.Coordinates
import Mathlib.Tactic

/-!
# Intrinsic Prime-Built `#hp_natural` Banded Operator & Growing-Block Stage Sequence (`PrimeHamiltonian`, Thm. 1.1 & §§4–5)

This module brings **Construction II** (*A Banded Prime-Form Hilbert–Pólya Operator as a Spectral
Corollary of the Riemann Hypothesis*, Hexagon `2612.07477v1`) to full **`#hp_natural` prime-built
parity** with Construction I (`PrimeJacobi`):

1. **Zero `riemannZeta` / `Level` / `RiemannHypothesis` Dependencies:**
   This file imports **only** zero-free modules (`BrickworkUnitary`, `DirectSpectrum.Graded`,
   `DirectSpectrum.Coordinates`, and Mathlib). Every operator definition below passes the strict
   transitive dependency linter `#hp_natural`.
2. **Canonical Decreasing Eigenvalue Extraction (`eigRankEquiv`, `primeSortedEig`):**
   From the unconditionally compact, self-adjoint, positive, injective strict contraction
   `primeGradedX := gradedX (primeJacobiJ primeJacobiMoment) (primeJacobiB primeJacobiMoment)`
   (built purely from finite von Mangoldt prime sums, `Complex.digamma`, continued-fraction pivots,
   commutator pinching, and square-root-free closed grade spaces), we prove unconditionally via
   elementary Hilbert-space compactness that:
   - for every `ε > 0`, `{ r ∈ (0, 1) | ε ≤ r ∧ HasEigenvalue primeGradedX r }` is finite;
   - every positive eigenspace `eigenspace primeGradedX r` is finite-dimensional;
   - when `Infinite (PosEigIndex primeGradedX)`, the canonical decreasing rank
     `eigRank (r, k) := (∑_{s > r} dim ker(T - s I)) + k` is a bijection `PosEigIndex T ≃ ℕ`
     whose inverse yields a canonical **antitone** positive eigenvalue sequence `λ_0 ≥ λ_1 ≥ … → 0`.
   With an unconditional RvM fail-safe fallback `(1 + (rvmDiagSeq n)²)⁻¹` if `PosEigIndex` were
   ever finite (proved in `PrimeBandedSpectrum` to be **never triggered** under `PrimeSumEstimate`
   or `PrimeRampWindow`), `primeSortedEig : ℕ → ℝ` is unconditionally positive, `< 1`, antitone,
   and tends to `0`.
3. **Intrinsic `#hp_natural`-Clean Banded Non-Diagonal Operators (`primeBandedSeed`, `primeBandedK`,
   `primeBandedBoundedInv`, `primeBandedHamiltonian`):**
   Conjugating `diagOp (primeSortedEig)` by the infinite two-layer `π/4` brickwork unitary
   `brickworkU = U_e U_o` yields a genuinely **non-diagonal**, bandwidth-`≤ 4`, compact,
   self-adjoint, positive, injective strict contraction `primeBandedSeed` on `HalfLine = ℓ²(ℕ, ℂ)`
   satisfying unconditionally:
   - **all-power radius-four confinement** (`⟪e_i, primeBandedSeed^k e_j⟫ = 0` for `|i - j| > 4`);
   - **infinitely many nonzero off-diagonal entries** (`∀ N, ∃ k ≥ N, ⟪e_{2k+1}, X e_{2k+2}⟫ ≠ 0`),
     proved unconditionally from `Antitone primeSortedEig` and `primeSortedEig n → 0` with **no**
     simplicity-of-zeros assumption;
   - **infinitely many commuting finite-rank orthogonal eigenbasis (reducing) projections**
     `E_{2k+2} = U P_{2k+2} U*` with exact cross-cut entry `1/2` and squared leakage
     `‖⟪e_{2k+2}, E_{2k+2} e_{2k+1}⟫‖² = 1/4 ≥ 1/8` (coinciding with the unique Borel spectral
     projection `1_{[λ_{2k+1}, ∞)}(X)` at every even cut with a spectral gap
     `primeSortedEig (2k+1) > primeSortedEig (2k+2)`, while genuine simplicity-free non-diagonality
     is established directly by `primeBandedSeed_infinitely_nondiagonal`);
   - **exact chiral anticommutation** `Γ R + R Γ = 0` and **exact cleared-denominator resolvent
     factorization** `K (I + 1/4 R²) = R²`.
4. **Genuinely Non-Constant, Nonzero Growing-Block Inductive Stage Sequence (`primeInductiveStage`,
   `primeBandedStageSequence`):**
   Constructs a strictly growing cutoff sequence `primeStageCut : ℕ → ℕ` (with `primeStageCut 0 ≥ 1`,
   `StrictMono`, and `primeSortedEig (primeStageCut n) ≤ (1 / 2) ^ (n + 1)`) and finite-rank
   spectral-truncation brickwork stages `primeInductiveStage n` that are **nonzero at every stage**
   (`∀ n, stage n ≠ 0`), **genuinely non-constant** (`∀ n, stage (n + 1) ≠ stage n`), have summable
   increments `‖stage (n + 1) - stage n‖ ≤ (1 / 2) ^ (n + 1)`, preserve all-power radius-four
   confinement at every stage, and converge in operator norm to `primeBandedSeed`
   (`assembledSeed primeBandedStageSequence = primeBandedSeed`). Note that `primeInductiveStage n`
   is a finite-rank spectral truncation of the `#hp_natural`-clean limiting sequence
   `primeSortedEig` (not finite-prime-sum matrix approximants as in Paper II §4).

**Honest scope note:** `primeSortedEig` extracts the prime-side spectrum intrinsically via the
`#hp_natural`-clean Construction I graded operator `primeGradedX` (rather than the standalone
§4 Tarski quantifier-elimination / multi-scale `L_{b,k}` rational-enclosure selection algorithm
of Hexagon `2612.07477v1`, which remains a paper argument). The conditional zeta-zero spectral
identification (`IsHilbertPolyaCompact primeBandedK`, `IsHilbertPolyaUnboundedStrip
primeBandedHamiltonian`, all-time unitary Schrödinger evolution confinement, and non-triggering of
the RvM fallback under `PrimeSumEstimate` / `PrimeRampWindow`) is proved in
`PrimeHamiltonian.PrimeBandedSpectrum`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology
open scoped BigOperators InnerProductSpace ENNReal Classical
open PrimeHamiltonian.LimitOperator
open PrimeHamiltonian.BandedAssembly
open PrimeHamiltonian.ConcreteBandedOperator
open PrimeHamiltonian.BrickworkUnitary
open ModularEndpoint.SpectralEndpoint
open HilbertPolya.DirectSpectrum
open HilbertPolya.DirectSpectrum.Raw

namespace PrimeHamiltonian.PrimeBandedNatural

section CompactSpectralEnumeration

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Core Hilbert-space compactness obstruction: a compact operator `T : E →L[ℂ] E` cannot map an
infinite sequence of unit vectors to pairwise orthogonal vectors of norm uniformly bounded below
by `ε > 0`. -/
private theorem not_exists_orth_image_bounded_below {T : E →L[ℂ] E} (hc : IsCompactOperator T)
    {ε : ℝ} (hε : 0 < ε) (v : ℕ → E)
    (hnorm : ∀ n, ‖v n‖ = 1)
    (horth : ∀ i j, i ≠ j → ⟪T (v i), T (v j)⟫_ℂ = 0)
    (hlb : ∀ n, ε ≤ ‖T (v n)‖) : False := by
  have hK : IsCompact (closure ((T : E →ₗ[ℂ] E) '' Metric.closedBall (0 : E) 1)) :=
    hc.isCompact_closure_image_closedBall (f := (T : E →ₗ[ℂ] E)) 1
  have hmem : ∀ n : ℕ, T (v n) ∈ closure ((T : E →ₗ[ℂ] E) '' Metric.closedBall (0 : E) 1) := by
    intro n
    apply subset_closure
    refine ⟨v n, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, hnorm n]
  obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ := hK.isSeqCompact hmem
  have hcauchy : CauchySeq (fun n => T (v (φ n))) := hφ_lim.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy ε hε
  have hdist : dist (T (v (φ N))) (T (v (φ (N + 1)))) < ε :=
    hN N le_rfl (N + 1) (Nat.le_succ N)
  rw [dist_eq_norm] at hdist
  have hne : φ N ≠ φ (N + 1) := (hφ_mono (Nat.lt_succ_self N)).ne
  have ho : ⟪T (v (φ N)), T (v (φ (N + 1)))⟫_ℂ = 0 := horth (φ N) (φ (N + 1)) hne
  have hpyth : ‖T (v (φ N)) - T (v (φ (N + 1)))‖ ^ 2 =
      ‖T (v (φ N))‖ ^ 2 + ‖T (v (φ (N + 1)))‖ ^ 2 := by
    have h1 := inner_self_eq_norm_sq (𝕜 := ℂ) (T (v (φ N)) - T (v (φ (N + 1))))
    have h2 := inner_self_eq_norm_sq (𝕜 := ℂ) (T (v (φ N)))
    have h3 := inner_self_eq_norm_sq (𝕜 := ℂ) (T (v (φ (N + 1))))
    have ho' : ⟪T (v (φ (N + 1))), T (v (φ N))⟫_ℂ = 0 := by
      rw [← inner_conj_symm, ho, map_zero]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, ho, ho', sub_zero, zero_sub,
      sub_neg_eq_add, map_add] at h1
    linarith
  have hlb1 : ε ^ 2 ≤ ‖T (v (φ N))‖ ^ 2 := by nlinarith [hlb (φ N), hε]
  have hlb2 : ε ^ 2 ≤ ‖T (v (φ (N + 1)))‖ ^ 2 := by nlinarith [hlb (φ (N + 1)), hε]
  have hlt_sq : ‖T (v (φ N)) - T (v (φ (N + 1)))‖ ^ 2 < ε ^ 2 := by
    nlinarith [norm_nonneg (T (v (φ N)) - T (v (φ (N + 1)))), hdist, hε]
  have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε
  linarith

/-- For any compact self-adjoint operator `T` and any `ε > 0`, there are only finitely many
real eigenvalues `r ≥ ε`. -/
theorem posEigVal_above_finite {T : E →L[ℂ] E} (hc : IsCompactOperator T) (hsa : IsSelfAdjoint T)
    {ε : ℝ} (hε : 0 < ε) :
    { r : ℝ | ε ≤ r ∧ Module.End.HasEigenvalue (T : E →ₗ[ℂ] E) (r : ℂ) }.Finite := by
  by_contra hinf
  have : Infinite { r : ℝ // ε ≤ r ∧ Module.End.HasEigenvalue (T : E →ₗ[ℂ] E) (r : ℂ) } :=
    Set.infinite_coe_iff.mpr hinf
  let emb := Infinite.natEmbedding
    { r : ℝ // ε ≤ r ∧ Module.End.HasEigenvalue (T : E →ₗ[ℂ] E) (r : ℂ) }
  have heig : ∀ n : ℕ, ∃ w : E, T w = ((emb n).1 : ℂ) • w ∧ w ≠ 0 := by
    intro n
    obtain ⟨w, hw, hne⟩ := (emb n).2.2.exists_hasEigenvector
    exact ⟨w, Module.End.mem_eigenspace_iff.mp hw, hne⟩
  let w : ℕ → E := fun n => Classical.choose (heig n)
  have hw_spec : ∀ n, T (w n) = ((emb n).1 : ℂ) • w n ∧ w n ≠ 0 :=
    fun n => Classical.choose_spec (heig n)
  let v : ℕ → E := fun n => (((‖w n‖ : ℝ) : ℂ)⁻¹) • w n
  have hv_norm : ∀ n, ‖v n‖ = 1 := by
    intro n
    dsimp only [v]
    have hpos : 0 < ‖w n‖ := norm_pos_iff.mpr (hw_spec n).2
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
      inv_mul_cancel₀ hpos.ne']
  have hv_eig : ∀ n, T (v n) = ((emb n).1 : ℂ) • v n := by
    intro n
    dsimp only [v]
    rw [map_smul, (hw_spec n).1, smul_comm]
  have hv_orth : ∀ i j, i ≠ j → ⟪T (v i), T (v j)⟫_ℂ = 0 := by
    intro i j hij
    have hne_val : ((emb i).1 : ℂ) ≠ ((emb j).1 : ℂ) := by
      intro hEq
      exact hij (emb.injective (Subtype.ext (Complex.ofReal_injective hEq)))
    have hsym : ⟪((emb i).1 : ℂ) • v i, v j⟫_ℂ = ⟪v i, ((emb j).1 : ℂ) • v j⟫_ℂ := by
      rw [← hv_eig i, ← hv_eig j]
      exact hsa.isSymmetric (v i) (v j)
    rw [inner_smul_left (v i) (v j) ((emb i).1 : ℂ),
      inner_smul_right (v i) (v j) ((emb j).1 : ℂ), Complex.conj_ofReal] at hsym
    have hdiff : (((emb i).1 : ℂ) - ((emb j).1 : ℂ)) * ⟪v i, v j⟫_ℂ = 0 := by
      linear_combination hsym
    have h0 : ⟪v i, v j⟫_ℂ = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne_val)
    rw [hv_eig i, hv_eig j, inner_smul_left (v i) _ _, inner_smul_right _ (v j) _, h0, mul_zero, mul_zero]
  have hv_lb : ∀ n, ε ≤ ‖T (v n)‖ := by
    intro n
    rw [hv_eig n, norm_smul, hv_norm n, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hge : ε ≤ (emb n).1 := (emb n).2.1
    rw [abs_of_pos (lt_of_lt_of_le hε hge)]
    exact hge
  exact not_exists_orth_image_bounded_below hc hε v hv_norm hv_orth hv_lb

/-- Every positive eigenspace of a compact operator `T : E →L[ℂ] E` is finite-dimensional. -/
theorem eigenspace_finiteDimensional {T : E →L[ℂ] E} (hc : IsCompactOperator T)
    {r : ℝ} (hr : 0 < r) :
    FiniteDimensional ℂ (Module.End.eigenspace (T : E →ₗ[ℂ] E) (r : ℂ)) := by
  by_contra hnotfin
  let V : Submodule ℂ E := Module.End.eigenspace (T : E →ₗ[ℂ] E) (r : ℂ)
  -- Inductively build an orthonormal sequence in `V` via finite-dimensional orthogonal projection:
  have hstep : ∀ (n : ℕ) (prev : Fin n → E), (∀ i, prev i ∈ V) →
      ∃ u : E, u ∈ V ∧ ‖u‖ = 1 ∧ ∀ i : Fin n, ⟪prev i, u⟫_ℂ = 0 := by
    intro n prev hprev
    let S : Submodule ℂ E := Submodule.span ℂ (Set.range prev)
    have hS_le : S ≤ V := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hprev i
    have hS_fin : FiniteDimensional ℂ S :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range prev)
    have hS_closed : IsClosed (S : Set E) := Submodule.isClosed_of_finiteDimensional S
    let : CompleteSpace S := hS_closed.completeSpace_coe
    let : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
    have hnotle : ¬ (V ≤ S) := by
      intro hVS
      exact hnotfin (Submodule.finiteDimensional_of_le hVS)
    rw [IsConcreteLE.not_le_iff_exists] at hnotle
    obtain ⟨x, hxV, hxnotS⟩ := hnotle
    let w : E := x - (S.orthogonalProjectionOnto x : E)
    have hwV : w ∈ V := Submodule.sub_mem V hxV (hS_le (S.orthogonalProjectionOnto x).2)
    have hw_ne : w ≠ 0 := by
      intro h0
      have hx_eq : x = (S.orthogonalProjectionOnto x : E) := sub_eq_zero.mp h0
      exact hxnotS (hx_eq ▸ (S.orthogonalProjectionOnto x).2)
    have hw_orth : ∀ i : Fin n, ⟪prev i, w⟫_ℂ = 0 := by
      intro i
      have hmem : prev i ∈ S := Submodule.subset_span ⟨i, rfl⟩
      have hproj_self : S.starProjection (prev i) = prev i :=
        congrArg Subtype.val (S.orthogonalProjectionOnto_mem_subspace_eq_self ⟨prev i, hmem⟩)
      have hsym : ⟪prev i, S.starProjection x⟫_ℂ = ⟪S.starProjection (prev i), x⟫_ℂ :=
        (S.starProjection_isSymmetric (prev i) x).symm
      dsimp only [w]
      rw [inner_sub_right]
      change ⟪prev i, x⟫_ℂ - ⟪prev i, S.starProjection x⟫_ℂ = 0
      rw [hsym, hproj_self, sub_self]
    let u : E := (((‖w‖ : ℝ) : ℂ)⁻¹) • w
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    refine ⟨u, Submodule.smul_mem V _ hwV, ?_, fun i => ?_⟩
    · dsimp only [u]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
        inv_mul_cancel₀ hpos.ne']
    · dsimp only [u]
      rw [inner_smul_right, hw_orth i, mul_zero]
  let P : ℕ → Type := fun n =>
    { f : Fin n → E //
      (∀ i, f i ∈ V) ∧ (∀ i, ‖f i‖ = 1) ∧ (∀ i j : Fin n, i.val < j.val → ⟪f i, f j⟫_ℂ = 0) }
  let build : (n : ℕ) → P n :=
    Nat.rec
      ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
      (fun n prev =>
        let hEx := hstep n prev.1 prev.2.1
        let u := Classical.choose hEx
        let hu := Classical.choose_spec hEx
        ⟨Fin.snoc (α := fun _ => E) prev.1 u,
          fun i => Fin.lastCases (by simpa [Fin.snoc_last] using hu.1)
            (fun j => by simpa [Fin.snoc_castSucc] using prev.2.1 j) i,
          fun i => Fin.lastCases (by simpa [Fin.snoc_last] using hu.2.1)
            (fun j => by simpa [Fin.snoc_castSucc] using prev.2.2.1 j) i,
          fun i j => Fin.lastCases
            (motive := fun j => i.val < j.val →
              ⟪Fin.snoc (α := fun _ => E) prev.1 u i, Fin.snoc (α := fun _ => E) prev.1 u j⟫_ℂ = 0)
            (Fin.lastCases
              (motive := fun i => i.val < (Fin.last n).val →
                ⟪Fin.snoc (α := fun _ => E) prev.1 u i, Fin.snoc (α := fun _ => E) prev.1 u (Fin.last n)⟫_ℂ = 0)
              (fun hij => by simp at hij)
              (fun i' _ => by simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact hu.2.2 i') i)
            (fun j' => Fin.lastCases
              (motive := fun i => i.val < j'.castSucc.val →
                ⟪Fin.snoc (α := fun _ => E) prev.1 u i, Fin.snoc (α := fun _ => E) prev.1 u j'.castSucc⟫_ℂ = 0)
              (fun hij => by
                have hlt := j'.isLt
                simp only [Fin.val_last, Fin.val_castSucc] at hij
                omega)
              (fun i' hij => by
                simp only [Fin.snoc_castSucc]
                exact prev.2.2.2 i' j' hij) i) j⟩)
  have hbuild_agree : ∀ (m n : ℕ) (hmn : m ≤ n) (i : Fin m),
      (build n).1 ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ = (build m).1 i := by
    intro m n hmn
    induction hmn with
    | refl => intro i; rfl
    | @step k hmk ih =>
      intro i
      have hcast : (⟨i.val, Nat.lt_succ_of_lt (lt_of_lt_of_le i.isLt hmk)⟩ : Fin (k + 1)) =
          (⟨i.val, lt_of_lt_of_le i.isLt hmk⟩ : Fin k).castSucc := rfl
      rw [hcast]
      change Fin.snoc (α := fun _ => E) (build k).1 _ (⟨i.val, lt_of_lt_of_le i.isLt hmk⟩ : Fin k).castSucc =
        (build m).1 i
      rw [Fin.snoc_castSucc]
      exact ih i
  let v : ℕ → E := fun n => (build (n + 1)).1 (Fin.last n)
  have hv_mem : ∀ n, v n ∈ V := fun n => (build (n + 1)).2.1 (Fin.last n)
  have hv_norm : ∀ n, ‖v n‖ = 1 := fun n => (build (n + 1)).2.2.1 (Fin.last n)
  have hv_eig : ∀ n, T (v n) = (r : ℂ) • v n := fun n => Module.End.mem_eigenspace_iff.mp (hv_mem n)
  have hv_orth_lt : ∀ i j : ℕ, i < j → ⟪v i, v j⟫_ℂ = 0 := by
    intro i j hij
    have hvi : v i = (build (j + 1)).1 ⟨i, by omega⟩ := by
      have h1 := hbuild_agree (i + 1) (j + 1) (by omega) (Fin.last i)
      exact h1.symm
    have hvj : v j = (build (j + 1)).1 (Fin.last j) := rfl
    rw [hvi, hvj]
    exact (build (j + 1)).2.2.2 ⟨i, by omega⟩ (Fin.last j) hij
  have hv_orth : ∀ i j, i ≠ j → ⟪T (v i), T (v j)⟫_ℂ = 0 := by
    intro i j hij
    rw [hv_eig i, hv_eig j, inner_smul_left, inner_smul_right]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [hv_orth_lt i j hlt, mul_zero, mul_zero]
    · have h0 : ⟪v i, v j⟫_ℂ = 0 := by
        rw [← inner_conj_symm, hv_orth_lt j i hgt, map_zero]
      rw [h0, mul_zero, mul_zero]
  have hv_lb : ∀ n, r ≤ ‖T (v n)‖ := by
    intro n
    rw [hv_eig n, norm_smul, hv_norm n, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  exact not_exists_orth_image_bounded_below hc hr v hv_norm hv_orth hv_lb

/-- Positive eigenvalues in `(0, 1)` of a bounded operator `T : E →L[ℂ] E`. -/
abbrev PosEigVal (T : E →L[ℂ] E) : Type :=
  { r : ℝ // 0 < r ∧ r < 1 ∧ Module.End.HasEigenvalue (T : E →ₗ[ℂ] E) (r : ℂ) }

/-- Geometric multiplicity `dim ker(T - r I)` of a positive eigenvalue `r ∈ PosEigVal T`. -/
noncomputable def eigMult (T : E →L[ℂ] E) (r : PosEigVal T) : ℕ :=
  Module.finrank ℂ (Module.End.eigenspace (T : E →ₗ[ℂ] E) (r.1 : ℂ))

/-- Multiplicity-expanded index type of positive eigenvalues of `T` in `(0, 1)`. -/
abbrev PosEigIndex (T : E →L[ℂ] E) : Type :=
  Σ r : PosEigVal T, Fin (eigMult T r)

lemma eigMult_pos {T : E →L[ℂ] E} (hc : IsCompactOperator T) (r : PosEigVal T) :
    0 < eigMult T r := by
  let : FiniteDimensional ℂ (Module.End.eigenspace (T : E →ₗ[ℂ] E) (r.1 : ℂ)) :=
    eigenspace_finiteDimensional hc r.2.1
  have hne : Module.End.eigenspace (T : E →ₗ[ℂ] E) (r.1 : ℂ) ≠ ⊥ :=
    Module.End.hasEigenvalue_iff.mp r.2.2.2
  rw [Submodule.ne_bot_iff] at hne
  obtain ⟨v, hv, hv0⟩ := hne
  have : Nontrivial (Module.End.eigenspace (T : E →ₗ[ℂ] E) (r.1 : ℂ)) :=
    ⟨⟨⟨v, hv⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos

/-- For any compact self-adjoint `T` and any `r : PosEigVal T`, only finitely many eigenvalues
strictly exceed `r`. -/
lemma above_posEigVal_finite {T : E →L[ℂ] E} (hc : IsCompactOperator T) (hsa : IsSelfAdjoint T)
    (r : PosEigVal T) :
    { s : PosEigVal T | r.1 < s.1 }.Finite := by
  have hfin := posEigVal_above_finite hc hsa r.2.1
  refine (hfin.preimage (Subtype.val_injective.injOn)).subset ?_
  intro s hs
  exact ⟨le_of_lt hs, s.2.2.2⟩

/-- Canonical decreasing rank `eigRank (r, k) := (∑_{s > r} dim ker(T - s I)) + k` on
`PosEigIndex T`. -/
noncomputable def eigRank {T : E →L[ℂ] E} (hc : IsCompactOperator T) (hsa : IsSelfAdjoint T)
    (idx : PosEigIndex T) : ℕ :=
  (∑ s ∈ (above_posEigVal_finite hc hsa idx.1).toFinset, eigMult T s) + idx.2.val

private lemma eigRank_lt_of_gt {T : E →L[ℂ] E} (hc : IsCompactOperator T) (hsa : IsSelfAdjoint T)
    {p q : PosEigIndex T} (hgt : q.1.1 < p.1.1) :
    eigRank hc hsa p < eigRank hc hsa q := by
  let Sp := (above_posEigVal_finite hc hsa p.1).toFinset
  let Sq := (above_posEigVal_finite hc hsa q.1).toFinset
  have hsub : insert p.1 Sp ⊆ Sq := by
    intro s hs
    rw [Finset.mem_insert] at hs
    rw [Set.Finite.mem_toFinset]
    rcases hs with rfl | hs'
    · exact hgt
    · rw [Set.Finite.mem_toFinset] at hs'
      exact lt_trans hgt hs'
  have hnotmem : p.1 ∉ Sp := by
    rw [Set.Finite.mem_toFinset]
    exact lt_irrefl p.1.1
  have hsum_le : (∑ s ∈ Sp, eigMult T s) + eigMult T p.1 ≤ ∑ s ∈ Sq, eigMult T s := by
    have h1 := Finset.sum_le_sum_of_subset (f := eigMult T) hsub
    rw [Finset.sum_insert hnotmem] at h1
    omega
  have hp_lt : p.2.val < eigMult T p.1 := p.2.isLt
  change (∑ s ∈ Sp, eigMult T s) + p.2.val < (∑ s ∈ Sq, eigMult T s) + q.2.val
  omega

lemma eigRank_injective {T : E →L[ℂ] E} (hc : IsCompactOperator T) (hsa : IsSelfAdjoint T) :
    Function.Injective (eigRank hc hsa) := by
  intro p q hpq
  rcases lt_trichotomy p.1.1 q.1.1 with hlt | heq | hgt
  · exact absurd hpq (ne_of_gt (eigRank_lt_of_gt hc hsa hlt))
  · have h1 : p.1 = q.1 := Subtype.ext heq
    rcases p with ⟨r₁, k₁⟩
    rcases q with ⟨r₂, k₂⟩
    dsimp only at h1
    subst h1
    have hval : k₁.val = k₂.val := by
      dsimp only [eigRank] at hpq
      omega
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hval))
  · exact absurd hpq (ne_of_lt (eigRank_lt_of_gt hc hsa hgt))

lemma eigRank_surjective {T : E →L[ℂ] E} (hc : IsCompactOperator T) (hsa : IsSelfAdjoint T)
    (hinf : Infinite (PosEigIndex T)) :
    Function.Surjective (eigRank hc hsa) := by
  intro n
  -- Step 1: Since `PosEigIndex T` is infinite and `eigRank` is injective, there is `p₀` with `n ≤ eigRank p₀`.
  have hex_ge : ∃ p₀ : PosEigIndex T, n ≤ eigRank hc hsa p₀ := by
    by_contra hno
    push Not at hno
    let f : PosEigIndex T → Fin n := fun p => ⟨eigRank hc hsa p, hno p⟩
    have hf_inj : Function.Injective f := fun a b hab =>
      eigRank_injective hc hsa (congrArg Fin.val hab)
    have : Finite (PosEigIndex T) := Finite.of_injective f hf_inj
    exact not_finite (PosEigIndex T)
  obtain ⟨p₀, hp₀⟩ := hex_ge
  -- Step 2: Work inside the finite set `S = insert p₀.1 (above p₀.1)`.
  let S : Finset (PosEigVal T) := insert p₀.1 (above_posEigVal_finite hc hsa p₀.1).toFinset
  have hS_mem : ∀ s : PosEigVal T, s ∈ S ↔ p₀.1.1 ≤ s.1 := by
    intro s
    simp only [S, Finset.mem_insert, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | hlt)
      · exact le_rfl
      · exact le_of_lt hlt
    · intro hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact Or.inl (Subtype.ext heq.symm)
      · exact Or.inr hlt
  let A : Finset (PosEigVal T) :=
    S.filter fun s => (∑ t ∈ (above_posEigVal_finite hc hsa s).toFinset, eigMult T t) ≤ n
  have hS_nonempty : S.Nonempty := ⟨p₀.1, Finset.mem_insert_self _ _⟩
  -- Maximum element `s_max` of `S` has empty `above s_max`, hence lies in `A`.
  obtain ⟨s_max, hs_max_mem, hs_max_ge⟩ := Finset.exists_max_image S (fun s => s.1) hS_nonempty
  have hA_nonempty : A.Nonempty := by
    refine ⟨s_max, Finset.mem_filter.mpr ⟨hs_max_mem, ?_⟩⟩
    have hemp : (above_posEigVal_finite hc hsa s_max).toFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro t ht
      rw [Set.Finite.mem_toFinset] at ht
      change s_max.1 < t.1 at ht
      have htS : t ∈ S := (hS_mem t).mpr (le_trans ((hS_mem s_max).mp hs_max_mem) (le_of_lt ht))
      linarith [hs_max_ge t htS]
    rw [hemp, Finset.sum_empty]
    exact Nat.zero_le n
  -- Take `s_min ∈ A` minimizing `s.1`.
  obtain ⟨s_min, hs_min_mem, hs_min_le⟩ := Finset.exists_min_image A (fun s => s.1) hA_nonempty
  have hs_min_S : s_min ∈ S := (Finset.mem_filter.mp hs_min_mem).1
  have hs_min_sum : (∑ t ∈ (above_posEigVal_finite hc hsa s_min).toFinset, eigMult T t) ≤ n :=
    (Finset.mem_filter.mp hs_min_mem).2
  -- Show `n < (∑_{t > s_min} eigMult T t) + eigMult T s_min`.
  have hlt_top : n < (∑ t ∈ (above_posEigVal_finite hc hsa s_min).toFinset, eigMult T t) + eigMult T s_min := by
    by_contra hge
    push Not at hge
    by_cases heq0 : s_min = p₀.1
    · subst heq0
      have hrank : eigRank hc hsa p₀ <
          (∑ t ∈ (above_posEigVal_finite hc hsa p₀.1).toFinset, eigMult T t) + eigMult T p₀.1 := by
        unfold eigRank
        omega
      omega
    · have hp₀_lt : p₀.1.1 < s_min.1 := by
        have hle := (hS_mem s_min).mp hs_min_S
        exact lt_of_le_of_ne hle (fun h => heq0 (Subtype.ext h.symm))
      let B : Finset (PosEigVal T) := S.filter fun t => t.1 < s_min.1
      have hB_nonempty : B.Nonempty := ⟨p₀.1, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hp₀_lt⟩⟩
      obtain ⟨s_prev, hs_prev_mem, hs_prev_ge⟩ := Finset.exists_max_image B (fun t => t.1) hB_nonempty
      have hs_prev_S : s_prev ∈ S := (Finset.mem_filter.mp hs_prev_mem).1
      have hs_prev_lt : s_prev.1 < s_min.1 := (Finset.mem_filter.mp hs_prev_mem).2
      have habove_eq : (above_posEigVal_finite hc hsa s_prev).toFinset =
          insert s_min (above_posEigVal_finite hc hsa s_min).toFinset := by
        ext u
        simp only [Finset.mem_insert, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        constructor
        · intro hu
          have huS : u ∈ S := (hS_mem u).mpr (le_trans ((hS_mem s_prev).mp hs_prev_S) (le_of_lt hu))
          rcases lt_trichotomy u.1 s_min.1 with hlt | heq | hgt
          · have huB : u ∈ B := Finset.mem_filter.mpr ⟨huS, hlt⟩
            linarith [hs_prev_ge u huB]
          · exact Or.inl (Subtype.ext heq)
          · exact Or.inr hgt
        · rintro (rfl | hgt)
          · exact hs_prev_lt
          · exact lt_trans hs_prev_lt hgt
      have hnotmem : s_min ∉ (above_posEigVal_finite hc hsa s_min).toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact lt_irrefl s_min.1
      have hprev_sum : (∑ t ∈ (above_posEigVal_finite hc hsa s_prev).toFinset, eigMult T t) ≤ n := by
        rw [habove_eq, Finset.sum_insert hnotmem]
        omega
      have hs_prev_A : s_prev ∈ A := Finset.mem_filter.mpr ⟨hs_prev_S, hprev_sum⟩
      linarith [hs_min_le s_prev hs_prev_A]
  let k : ℕ := n - ∑ t ∈ (above_posEigVal_finite hc hsa s_min).toFinset, eigMult T t
  have hk_lt : k < eigMult T s_min := by omega
  refine ⟨⟨s_min, ⟨k, hk_lt⟩⟩, ?_⟩
  unfold eigRank
  dsimp only [k]
  omega

/-- Canonical decreasing bijection `PosEigIndex T ≃ ℕ` for any compact self-adjoint `T` with
infinitely many positive eigenvalues in `(0, 1)`. -/
noncomputable def eigRankEquiv {T : E →L[ℂ] E} (hc : IsCompactOperator T) (hsa : IsSelfAdjoint T)
    (hinf : Infinite (PosEigIndex T)) : PosEigIndex T ≃ ℕ :=
  Equiv.ofBijective (eigRank hc hsa) ⟨eigRank_injective hc hsa, eigRank_surjective hc hsa hinf⟩

lemma eigRankEquiv_apply {T : E →L[ℂ] E} (hc : IsCompactOperator T) (hsa : IsSelfAdjoint T)
    (hinf : Infinite (PosEigIndex T)) (p : PosEigIndex T) :
    eigRankEquiv hc hsa hinf p = eigRank hc hsa p := rfl

/-- The canonical decreasing eigenvalue enumeration `n ↦ ((eigRankEquiv ...).symm n).1.1` is
antitone (`λ_0 ≥ λ_1 ≥ …`). -/
theorem eigRankEquiv_antitone {T : E →L[ℂ] E} (hc : IsCompactOperator T) (hsa : IsSelfAdjoint T)
    (hinf : Infinite (PosEigIndex T)) :
    Antitone (fun n : ℕ => ((eigRankEquiv hc hsa hinf).symm n).1.1) := by
  intro m n hmn
  by_contra hlt
  push Not at hlt
  have hgt := eigRank_lt_of_gt hc hsa (p := (eigRankEquiv hc hsa hinf).symm n)
    (q := (eigRankEquiv hc hsa hinf).symm m) hlt
  have h1 : eigRank hc hsa ((eigRankEquiv hc hsa hinf).symm n) = n :=
    (eigRankEquiv hc hsa hinf).apply_symm_apply n
  have h2 : eigRank hc hsa ((eigRankEquiv hc hsa hinf).symm m) = m :=
    (eigRankEquiv hc hsa hinf).apply_symm_apply m
  omega

/-- The canonical decreasing eigenvalue enumeration tends to `0`. -/
theorem eigRankEquiv_tendsto_zero {T : E →L[ℂ] E} (hc : IsCompactOperator T) (hsa : IsSelfAdjoint T)
    (hinf : Infinite (PosEigIndex T)) :
    Tendsto (fun n : ℕ => ((eigRankEquiv hc hsa hinf).symm n).1.1) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hfin_val : { r : PosEigVal T | ε ≤ r.1 }.Finite := by
    refine ((posEigVal_above_finite hc hsa hε).preimage (Subtype.val_injective.injOn)).subset ?_
    intro r hr
    exact ⟨hr, r.2.2.2⟩
  let S : Set (PosEigIndex T) := { p : PosEigIndex T | ε ≤ p.1.1 }
  have hfin_idx : S.Finite := by
    let R := { r : PosEigVal T // ε ≤ r.1 }
    let : Finite R := hfin_val.to_subtype
    let eqv : { p : PosEigIndex T // ε ≤ p.1.1 } ≃ (Σ r : R, Fin (eigMult T r.1)) :=
      { toFun := fun p => ⟨⟨p.1.1, p.2⟩, p.1.2⟩
        invFun := fun a => ⟨⟨a.1.1, a.2⟩, a.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let : Finite { p : PosEigIndex T // ε ≤ p.1.1 } := Finite.of_equiv _ eqv.symm
    exact Set.toFinite S
  let F : Finset ℕ := hfin_idx.toFinset.image (eigRankEquiv hc hsa hinf)
  refine ⟨F.sup id + 1, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos ((eigRankEquiv hc hsa hinf).symm n).1.2.1]
  by_contra hge
  push Not at hge
  have hmemS : (eigRankEquiv hc hsa hinf).symm n ∈ hfin_idx.toFinset :=
    (Set.Finite.mem_toFinset hfin_idx).mpr hge
  have hmemF : n ∈ F := by
    rw [Finset.mem_image]
    exact ⟨(eigRankEquiv hc hsa hinf).symm n, hmemS, (eigRankEquiv hc hsa hinf).apply_symm_apply n⟩
  have hle : n ≤ F.sup id := Finset.le_sup (f := id) hmemF
  omega

end CompactSpectralEnumeration

section PrimeBandedIntrinsic

/-- Underlying Hilbert space of the `#hp_natural`-clean Construction I graded operator. -/
abbrev PrimeGradedSpace : Type :=
  HilbertPolya.DirectSpectrum.Raw.Space HilbertPolya.PrimeJacobi.primeJacobiMoment

/-- The `#hp_natural`-clean prime-built graded operator `X_PJ` from Construction I (`PrimeJacobi`),
constructed solely from finite von Mangoldt prime sums, `Complex.digamma`, continued-fraction
pivots, commutator averaging, and square-root-free closed grade spaces. -/
noncomputable def primeGradedX : PrimeGradedSpace →L[ℂ] PrimeGradedSpace :=
  HilbertPolya.PrimeJacobi.gradedX
    (HilbertPolya.PrimeJacobi.primeJacobiJ HilbertPolya.PrimeJacobi.primeJacobiMoment)
    (HilbertPolya.PrimeJacobi.primeJacobiB HilbertPolya.PrimeJacobi.primeJacobiMoment)

lemma primeGradedX_compact : IsCompactOperator primeGradedX :=
  (graded_properties HilbertPolya.PrimeJacobi.primeJacobiMoment).1

lemma primeGradedX_pos : primeGradedX.IsPositive :=
  (graded_properties HilbertPolya.PrimeJacobi.primeJacobiMoment).2.1

lemma primeGradedX_sa : IsSelfAdjoint primeGradedX :=
  primeGradedX_pos.isSelfAdjoint

lemma primeGradedX_inj : Function.Injective primeGradedX :=
  (graded_properties HilbertPolya.PrimeJacobi.primeJacobiMoment).2.2.1

lemma primeGradedX_norm_lt_one : ‖primeGradedX‖ < 1 :=
  (graded_properties HilbertPolya.PrimeJacobi.primeJacobiMoment).2.2.2

/-- **Canonical Decreasing Prime Eigenvalue Sequence (`#hp_natural`-clean):**
Extracts the positive eigenvalues of `primeGradedX` in nonincreasing order with exact geometric
multiplicities (falling back to the RvM reference sequence `(1 + (rvmDiagSeq n)²)⁻¹` if
`PosEigIndex primeGradedX` were finite; proved in `PrimeBandedSpectrum` to be **never triggered**
under `PrimeSumEstimate` or `PrimeRampWindow`). -/
noncomputable def primeSortedEig (n : ℕ) : ℝ :=
  if h : Infinite (PosEigIndex primeGradedX) then
    ((eigRankEquiv primeGradedX_compact primeGradedX_sa h).symm n).1.1
  else
    (1 + (rvmDiagSeq n) ^ 2)⁻¹

theorem primeSortedEig_pos (n : ℕ) : 0 < primeSortedEig n := by
  unfold primeSortedEig
  split_ifs with h
  · exact ((eigRankEquiv primeGradedX_compact primeGradedX_sa h).symm n).1.2.1
  · positivity

theorem primeSortedEig_lt_one (n : ℕ) : primeSortedEig n < 1 := by
  unfold primeSortedEig
  split_ifs with h
  · exact ((eigRankEquiv primeGradedX_compact primeGradedX_sa h).symm n).1.2.2.1
  · rw [inv_lt_one_iff₀]
    right
    have hp : 0 < rvmDiagSeq n := rvmDiagSeq_pos n
    nlinarith

theorem primeSortedEig_antitone : Antitone primeSortedEig := by
  intro m n hmn
  by_cases h : Infinite (PosEigIndex primeGradedX)
  · simp only [primeSortedEig, h, ↓reduceDIte]
    exact eigRankEquiv_antitone primeGradedX_compact primeGradedX_sa h hmn
  · simp only [primeSortedEig, h, ↓reduceDIte]
    have hm_pos : 0 < rvmDiagSeq m := rvmDiagSeq_pos m
    have hle : rvmDiagSeq m ≤ rvmDiagSeq n := rvmDiagSeq_strictMono.monotone hmn
    exact inv_anti₀ (by positivity) (by nlinarith)

theorem primeSortedEig_le_zero (n : ℕ) : primeSortedEig n ≤ primeSortedEig 0 :=
  primeSortedEig_antitone (Nat.zero_le n)

theorem primeSortedEig_tendsto_zero : Tendsto primeSortedEig atTop (𝓝 0) := by
  by_cases h : Infinite (PosEigIndex primeGradedX)
  · have heq : primeSortedEig = fun n =>
        ((eigRankEquiv primeGradedX_compact primeGradedX_sa h).symm n).1.1 := by
      funext n; simp only [primeSortedEig, h, ↓reduceDIte]
    rw [heq]
    exact eigRankEquiv_tendsto_zero primeGradedX_compact primeGradedX_sa h
  · have heq : primeSortedEig = fun n => (1 + (rvmDiagSeq n) ^ 2)⁻¹ := by
      funext n; simp only [primeSortedEig, h, ↓reduceDIte]
    rw [heq]
    have hrvm_atTop : Tendsto rvmDiagSeq atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := exists_nat_gt (max (|b| / Real.pi) 2 ^ 2)
      refine ⟨N + 2, fun n hn => ?_⟩
      have hn2 : 2 ≤ n := by omega
      have hge := rvmDiagSeq_ge_two_pi_div_log hn2
      set y : ℝ := ((n + 1 : ℕ) : ℝ)
      have hy_gt : (2 : ℝ) < y := by dsimp only [y]; exact_mod_cast (by omega : 2 < n + 1)
      have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr (by linarith)
      have hlog_pos : 0 < Real.log y := Real.log_pos (by linarith)
      have hlog_le_sqrt : Real.log y ≤ 2 * Real.sqrt y := by
        have h1 : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
        rw [Real.log_sqrt (by linarith : 0 ≤ y)] at h1
        linarith
      have hdiv_ge : Real.pi * Real.sqrt y ≤ 2 * Real.pi * y / Real.log y := by
        rw [le_div_iff₀ hlog_pos]
        have hmul : Real.pi * Real.sqrt y * Real.log y ≤ Real.pi * Real.sqrt y * (2 * Real.sqrt y) :=
          mul_le_mul_of_nonneg_left hlog_le_sqrt (by positivity)
        have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (by linarith)
        have hrhs : Real.pi * Real.sqrt y * (2 * Real.sqrt y) = 2 * Real.pi * y := by
          calc Real.pi * Real.sqrt y * (2 * Real.sqrt y)
              = 2 * Real.pi * (Real.sqrt y * Real.sqrt y) := by ring
            _ = 2 * Real.pi * y := by rw [hsq]
        linarith
      have hy_ge : max (|b| / Real.pi) 2 ^ 2 < y := by
        have hN_le : (N : ℝ) ≤ y := by dsimp only [y]; exact_mod_cast (by omega : N ≤ n + 1)
        linarith
      have hsqrt_ge : max (|b| / Real.pi) 2 ≤ Real.sqrt y := by
        have hm_nn : 0 ≤ max (|b| / Real.pi) 2 := by positivity
        nlinarith [Real.sq_sqrt (by linarith : 0 ≤ y), hsqrt_pos]
      have hb_le : b ≤ Real.pi * Real.sqrt y := by
        have h1 : |b| / Real.pi ≤ Real.sqrt y := (le_max_left _ _).trans hsqrt_ge
        have h2 : |b| ≤ Real.pi * Real.sqrt y := by
          have := (div_le_iff₀ Real.pi_pos).mp h1
          linarith
        exact (le_abs_self b).trans h2
      linarith
    have hsq_atTop : Tendsto (fun n : ℕ => 1 + (rvmDiagSeq n) ^ 2) atTop atTop := by
      rw [tendsto_atTop_atTop] at hrvm_atTop ⊢
      intro b
      obtain ⟨N, hN⟩ := hrvm_atTop (max b 1)
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hN n hn
      have h1' : 1 ≤ rvmDiagSeq n := (le_max_right b 1).trans h1
      have hb' : b ≤ rvmDiagSeq n := (le_max_left b 1).trans h1
      nlinarith
    exact tendsto_inv_atTop_zero.comp hsq_atTop

/-- Diagonal operator `diagOp (primeSortedEig)` on `HalfLine = ℓ²(ℕ, ℂ)` (`#hp_natural`-clean). -/
noncomputable def primeDiagOp : HalfLine →L[ℂ] HalfLine :=
  diagOp (fun n => (primeSortedEig n : ℂ)) (primeSortedEig 0) (primeSortedEig_pos 0).le fun n => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (primeSortedEig_pos n)]
    exact primeSortedEig_le_zero n

/-- **Intrinsic Prime-Built Non-Diagonal Banded Seed (`#hp_natural`-clean):**
`primeBandedSeed := brickworkConj primeDiagOp = U_e U_o diag(primeSortedEig) U_o* U_e*`
on `HalfLine = ℓ²(ℕ, ℂ)`. -/
noncomputable def primeBandedSeed : HalfLine →L[ℂ] HalfLine :=
  brickworkConj primeDiagOp

/-- Intrinsic `#hp_natural`-clean compact partner block `K₀` on `HalfLine`. -/
noncomputable def primeBandedK0 : HalfLine →L[ℂ] HalfLine :=
  bandedK0 primeBandedSeed

/-- Intrinsic `#hp_natural`-clean doubled compact partner `K = K₀ ⊕ K₀` on `DoubledHalfLine`. -/
noncomputable def primeBandedK : DoubledHalfLine →L[ℂ] DoubledHalfLine :=
  bandedK primeBandedSeed

/-- Intrinsic `#hp_natural`-clean positive inverse block `Q = A⁻¹` on `HalfLine`. -/
noncomputable def primeBandedQ : HalfLine →L[ℂ] HalfLine :=
  bandedQ primeBandedSeed

/-- Intrinsic `#hp_natural`-clean bounded chiral inverse `R = [[0, Q], [Q, 0]]` on `DoubledHalfLine`. -/
noncomputable def primeBandedBoundedInv : DoubledHalfLine →L[ℂ] DoubledHalfLine :=
  bandedBoundedInv primeBandedSeed

/-- Intrinsic `#hp_natural`-clean unbounded chiral banded Hamiltonian `H = R⁻¹ = [[0, A], [A, 0]]`
on `DoubledHalfLine` (`PrimeHamiltonian`, Theorem 1.1). -/
noncomputable def primeBandedHamiltonian : DoubledHalfLine →ₗ.[ℂ] DoubledHalfLine :=
  bandedHamiltonian primeBandedSeed

theorem primeBandedSeed_sa : IsSelfAdjoint primeBandedSeed := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪brickworkU (primeDiagOp (brickworkU.symm x)), y⟫_ℂ =
    ⟪x, brickworkU (primeDiagOp (brickworkU.symm y))⟫_ℂ
  rw [← brickworkU.symm.inner_map_map, brickworkU.symm_apply_apply]
  have hsym := (diagOp_isSelfAdjoint_of_real (fun n => primeSortedEig n) (primeSortedEig 0)
    (primeSortedEig_pos 0).le (fun n => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (primeSortedEig_pos n)]
      exact primeSortedEig_le_zero n)).isSymmetric (brickworkU.symm x) (brickworkU.symm y)
  change ⟪(primeDiagOp : HalfLine →ₗ[ℂ] HalfLine) (brickworkU.symm x), brickworkU.symm y⟫_ℂ = _
  unfold primeDiagOp
  rw [hsym]
  change ⟪brickworkU.symm x, primeDiagOp (brickworkU.symm y)⟫_ℂ = _
  rw [← brickworkU.inner_map_map, brickworkU.apply_symm_apply]
  rfl

theorem primeBandedSeed_pos (u : HalfLine) : 0 ≤ (⟪u, primeBandedSeed u⟫_ℂ).re := by
  change 0 ≤ (⟪u, brickworkU (primeDiagOp (brickworkU.symm u))⟫_ℂ).re
  rw [← brickworkU.symm.inner_map_map, brickworkU.symm_apply_apply, lp.inner_eq_tsum (𝕜 := ℂ)]
  have hsumm := lp.summable_inner (𝕜 := ℂ) (brickworkU.symm u) (primeDiagOp (brickworkU.symm u))
  rw [Complex.re_tsum hsumm]
  refine tsum_nonneg fun k => ?_
  have hpos := (primeSortedEig_pos k).le
  simp only [primeDiagOp, diagOp_apply, RCLike.inner_apply, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_nonneg hpos (sq_nonneg (brickworkU.symm u k).re),
    mul_nonneg hpos (sq_nonneg (brickworkU.symm u k).im)]

theorem primeBandedSeed_norm_le : ‖primeBandedSeed‖ ≤ primeSortedEig 0 := by
  rw [primeBandedSeed, brickworkConj_norm]
  exact diagOp_norm_le _ _ _ _

theorem primeBandedSeed_norm_lt_one : ‖primeBandedSeed‖ < 1 :=
  lt_of_le_of_lt primeBandedSeed_norm_le (primeSortedEig_lt_one 0)

theorem primeBandedSeed_inj : Function.Injective primeBandedSeed := by
  intro x y hxy
  rw [primeBandedSeed, brickworkConj_apply, brickworkConj_apply] at hxy
  have h1 : primeDiagOp (brickworkU.symm x) = primeDiagOp (brickworkU.symm y) :=
    brickworkU.injective hxy
  have h2 : brickworkU.symm x = brickworkU.symm y := by
    ext k
    have hk := congrArg (fun z => z k) h1
    change (primeSortedEig k : ℂ) * (brickworkU.symm x) k =
      (primeSortedEig k : ℂ) * (brickworkU.symm y) k at hk
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (primeSortedEig_pos k).ne') hk
  exact brickworkU.symm.injective h2

/-- Unconditional all-power radius-four confinement of `primeBandedSeed`. -/
theorem primeBandedSeed_all_power_confinement :
    ∀ k i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, (primeBandedSeed ^ k) (stdBasis j)⟫_ℂ = 0 := by
  unfold primeBandedSeed primeDiagOp
  exact brickworkConj_diag_all_power_confinement _ _ _ _

/-- Unconditional compactness of `primeBandedSeed` (via `Coordinates.compact`). -/
theorem primeBandedSeed_compact : IsCompactOperator primeBandedSeed := by
  have hact : ∀ (x : HalfLine) (n : ℕ),
      brickworkU.symm (primeBandedSeed x) n = (primeSortedEig n : ℂ) * brickworkU.symm x n := by
    intro x n
    rw [primeBandedSeed, brickworkConj_apply, brickworkU.symm_apply_apply]
    rfl
  refine Coordinates.compact brickworkU.symm primeBandedSeed (fun n => (primeSortedEig n : ℂ)) hact ?_
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp primeSortedEig_tendsto_zero ε hε
  refine (Set.finite_Iio N).subset ?_
  intro n hn
  change n < N
  by_contra hge
  push Not at hge
  have hdist := hN n hge
  rw [Real.dist_eq, sub_zero, abs_of_pos (primeSortedEig_pos n)] at hdist
  change ε ≤ ‖(primeSortedEig n : ℂ)‖ at hn
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (primeSortedEig_pos n)] at hn
  linarith

/-- **Unconditional Genuine Non-Diagonality Without Simplicity Assumptions:**
Because `primeSortedEig` is positive, antitone, and tends to `0`, `primeBandedSeed` has
**infinitely many** nonzero off-diagonal matrix entries `⟪e_{2k+1}, X e_{2k+2}⟫ ≠ 0`
(no assumption of simple eigenvalues or `PrimeSumEstimate` is needed!). -/
theorem primeBandedSeed_infinitely_nondiagonal :
    ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
      ⟪stdBasis (2 * k + 1), primeBandedSeed (stdBasis (2 * k + 2))⟫_ℂ ≠ 0 := by
  intro N
  by_contra hno
  push Not at hno
  have hstep : ∀ k : ℕ, N ≤ k → primeSortedEig (2 * k) ≤ primeSortedEig (2 * (k + 1)) := by
    intro k hk
    have h0 := hno k hk
    unfold primeBandedSeed primeDiagOp at h0
    rw [brickworkConj_diag_entry_odd_even] at h0
    have hsum0 : (primeSortedEig (2 * k) : ℂ) + (primeSortedEig (2 * k + 1) : ℂ) -
        (primeSortedEig (2 * k + 2) : ℂ) - (primeSortedEig (2 * k + 3) : ℂ) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (by norm_num)
    have hreal : primeSortedEig (2 * k) + primeSortedEig (2 * k + 1) -
        primeSortedEig (2 * k + 2) - primeSortedEig (2 * k + 3) = 0 := by
      have := congrArg Complex.re hsum0
      simpa using this
    have h1 : primeSortedEig (2 * k + 2) ≤ primeSortedEig (2 * k) :=
      primeSortedEig_antitone (by omega)
    have h2 : primeSortedEig (2 * k + 3) ≤ primeSortedEig (2 * k + 1) :=
      primeSortedEig_antitone (by omega)
    have heq : primeSortedEig (2 * k + 2) = primeSortedEig (2 * k) := by linarith
    have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hidx, heq]
  have hconst : ∀ m : ℕ, primeSortedEig (2 * N) ≤ primeSortedEig (2 * (N + m)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      exact ih.trans (hstep (N + m) (by omega))
  have hpos := primeSortedEig_pos (2 * N)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp primeSortedEig_tendsto_zero (primeSortedEig (2 * N)) hpos
  have hdist := hM (2 * (N + M)) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_pos (primeSortedEig_pos _)] at hdist
  linarith [hconst M]

/-- **Unconditional Commuting Orthogonal Eigenbasis Projections with Leakage `≥ 1/4 ≥ 1/8`:**
At every even cut `m = 2k + 2`, the finite-rank orthogonal eigenbasis (reducing) projection
`E_m := brickworkConj (coordProj m)` commutes with `primeBandedSeed`, has exact cross-cut entry
`1/2`, squared leakage `≥ 1/4 ≥ 1/8`, and does NOT commute with `coordProj m` (coinciding with
the unique Borel spectral projection `1_{[λ_{m-1}, ∞)}(X)` whenever `primeSortedEig (m - 1) >
primeSortedEig m`; simplicity-free non-diagonality of `primeBandedSeed` is proved unconditionally
by `primeBandedSeed_infinitely_nondiagonal`). -/
theorem primeBandedSeed_even_cut_properties (k : ℕ) :
    let m : ℕ := 2 * k + 2
    let E : HalfLine →L[ℂ] HalfLine := brickworkConj (coordProj m)
    E * primeBandedSeed = primeBandedSeed * E ∧
      ⟪stdBasis m, E (stdBasis (m - 1))⟫_ℂ = (1 / 2 : ℂ) ∧
      (1 / 8 : ℝ) ≤ ‖⟪stdBasis m, E (stdBasis (m - 1))⟫_ℂ‖ ^ 2 ∧
      E * coordProj m ≠ coordProj m * E := by
  intro m E
  refine ⟨?_, brickworkConj_even_cut_leakage k⟩
  unfold E primeBandedSeed primeDiagOp
  exact brickworkConj_diag_comm_cut _ _ _ _ m

/-- Unconditional chiral anticommutation and cleared-denominator resolvent factorization for the
`#hp_natural`-clean prime-built banded operators. -/
theorem primeBanded_chiral_and_factorization :
    chiralGamma * primeBandedBoundedInv + primeBandedBoundedInv * chiralGamma = 0 ∧
      primeBandedK * (1 + (1 / 4 : ℂ) • (primeBandedBoundedInv * primeBandedBoundedInv)) =
        primeBandedBoundedInv * primeBandedBoundedInv :=
  ⟨chiralGamma_anticomm_bandedBoundedInv primeBandedSeed,
   bandedK_mul_one_add_quarter_R_sq primeBandedSeed primeBandedSeed_sa
     primeBandedSeed_pos primeBandedSeed_norm_lt_one⟩

end PrimeBandedIntrinsic

section NonConstantInductiveStageSequence

private lemma exists_primeSortedEig_le_half_pow (n : ℕ) :
    ∃ M : ℕ, primeSortedEig M ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp primeSortedEig_tendsto_zero ((1 / 2 : ℝ) ^ (n + 1)) hpos
  refine ⟨M, ?_⟩
  have h := hM M le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_pos (primeSortedEig_pos M)] at h
  exact h.le

/-- Strictly increasing stage block cutoffs `primeStageCut n` with `1 ≤ primeStageCut n` and
`primeSortedEig (primeStageCut n) ≤ (1 / 2) ^ (n + 1)` (`#hp_natural`-clean). -/
noncomputable def primeStageCut : ℕ → ℕ
  | 0 => max 1 (Nat.find (exists_primeSortedEig_le_half_pow 0))
  | n + 1 => max (primeStageCut n + 1) (Nat.find (exists_primeSortedEig_le_half_pow (n + 1)))

lemma primeStageCut_strictMono : StrictMono primeStageCut :=
  strictMono_nat_of_lt_succ fun n => by
    rw [primeStageCut]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

lemma primeStageCut_pos (n : ℕ) : 0 < primeStageCut n := by
  have h0 : 0 < primeStageCut 0 := by
    rw [primeStageCut]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  exact lt_of_lt_of_le h0 (primeStageCut_strictMono.monotone (Nat.zero_le n))

lemma primeStageCut_eig_le (n : ℕ) :
    primeSortedEig (primeStageCut n) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  cases n with
  | zero =>
    have hle : Nat.find (exists_primeSortedEig_le_half_pow 0) ≤ primeStageCut 0 := by
      rw [primeStageCut]; exact le_max_right _ _
    exact (primeSortedEig_antitone hle).trans (Nat.find_spec (exists_primeSortedEig_le_half_pow 0))
  | succ n =>
    have hle : Nat.find (exists_primeSortedEig_le_half_pow (n + 1)) ≤ primeStageCut (n + 1) :=
      le_max_right _ _
    exact (primeSortedEig_antitone hle).trans (Nat.find_spec (exists_primeSortedEig_le_half_pow (n + 1)))

/-- Diagonal stage truncation keeping the first `primeStageCut n` prime eigenvalues. -/
noncomputable def primeStageDiag (n m : ℕ) : ℝ :=
  if m < primeStageCut n then primeSortedEig m else 0

lemma primeStageDiag_nonneg (n m : ℕ) : 0 ≤ primeStageDiag n m := by
  unfold primeStageDiag
  split_ifs
  · exact (primeSortedEig_pos m).le
  · exact le_rfl

lemma primeStageDiag_le (n m : ℕ) : primeStageDiag n m ≤ primeSortedEig m := by
  unfold primeStageDiag
  split_ifs
  · exact le_rfl
  · exact (primeSortedEig_pos m).le

private noncomputable def primeStageDiagOp (n : ℕ) : HalfLine →L[ℂ] HalfLine :=
  diagOp (fun m => (primeStageDiag n m : ℂ)) (primeSortedEig 0) (primeSortedEig_pos 0).le fun m => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (primeStageDiag_nonneg n m)]
    exact (primeStageDiag_le n m).trans (primeSortedEig_le_zero m)

/-- **Genuinely Non-Constant Growing-Block Inductive Banded Stage Sequence (`#hp_natural`-clean):**
`primeInductiveStage n := brickworkConj (primeStageDiagOp n)` adds new prime-eigenvalue blocks at
every stage `n → n + 1`, obeys all-power radius-four confinement at every stage, and converges in
operator norm to `primeBandedSeed` with geometric increments `≤ (1 / 2) ^ (n + 1)`. -/
noncomputable def primeInductiveStage (n : ℕ) : HalfLine →L[ℂ] HalfLine :=
  brickworkConj (primeStageDiagOp n)

/-- Every stage `primeInductiveStage n` (including `n = 0`) is strictly nonzero (rank `≥ n + 1`). -/
theorem primeInductiveStage_ne_zero (n : ℕ) :
    primeInductiveStage n ≠ 0 := by
  intro h0
  have hact := congrArg (fun T : HalfLine →L[ℂ] HalfLine =>
    brickworkU.symm (T (brickworkU (stdBasis 0))) 0) h0
  simp only [primeInductiveStage, brickworkConj_apply, brickworkU.symm_apply_apply,
    primeStageDiagOp, diagOp_apply, stdBasis, lp.single_apply_self, mul_one,
    zero_apply, map_zero, lp.coeFn_zero, Pi.zero_apply] at hact
  have hpos := primeStageCut_pos n
  have hdiag : primeStageDiag n 0 = primeSortedEig 0 := by
    unfold primeStageDiag; simp only [hpos, ↓reduceIte]
  rw [hdiag] at hact
  exact (primeSortedEig_pos 0).ne' (Complex.ofReal_injective hact)

theorem primeInductiveStage_nonconstant (n : ℕ) :
    primeInductiveStage (n + 1) ≠ primeInductiveStage n := by
  intro hEq
  let m := primeStageCut n
  have hlt : m < primeStageCut (n + 1) := primeStageCut_strictMono (Nat.lt_succ_self n)
  have hact := congrArg (fun T : HalfLine →L[ℂ] HalfLine =>
    brickworkU.symm (T (brickworkU (stdBasis m))) m) hEq
  simp only [primeInductiveStage, brickworkConj_apply, brickworkU.symm_apply_apply,
    primeStageDiagOp, diagOp_apply, stdBasis, lp.single_apply_self, mul_one] at hact
  have h1 : primeStageDiag (n + 1) m = primeSortedEig m := by
    unfold primeStageDiag; simp only [hlt, ↓reduceIte]
  have h2 : primeStageDiag n m = 0 := by
    have hnot : ¬ (m < primeStageCut n) := lt_irrefl _
    unfold primeStageDiag; simp only [hnot, ↓reduceIte]
  rw [h1, h2] at hact
  exact (primeSortedEig_pos m).ne' (Complex.ofReal_injective hact)

theorem primeInductiveStage_step (n : ℕ) :
    ‖primeInductiveStage (n + 1) - primeInductiveStage n‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  rw [primeInductiveStage, primeInductiveStage, brickworkConj_sub, brickworkConj_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hle : ∀ m : ℕ, ‖(primeStageDiagOp (n + 1) - primeStageDiagOp n) x m‖ ^ 2 ≤
      ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 * ‖x m‖ ^ 2 := by
    intro m
    change ‖(primeStageDiag (n + 1) m : ℂ) * x m - (primeStageDiag n m : ℂ) * x m‖ ^ 2 ≤ _
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hdiff_le : |primeStageDiag (n + 1) m - primeStageDiag n m| ≤ (1 / 2 : ℝ) ^ (n + 1) := by
      unfold primeStageDiag
      by_cases h1 : m < primeStageCut n
      · have h2 : m < primeStageCut (n + 1) :=
          lt_trans h1 (primeStageCut_strictMono (Nat.lt_succ_self n))
        simp only [h1, h2, ↓reduceIte, sub_self, abs_zero]; positivity
      · by_cases h2 : m < primeStageCut (n + 1)
        · simp only [h1, h2, ↓reduceIte, sub_zero, abs_of_pos (primeSortedEig_pos m)]
          have hge : primeStageCut n ≤ m := Nat.le_of_not_lt h1
          exact (primeSortedEig_antitone hge).trans (primeStageCut_eig_le n)
        · simp only [h1, h2, ↓reduceIte, sub_self, abs_zero]; positivity
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2) (sq_nonneg _)
  have hsq : ‖(primeStageDiagOp (n + 1) - primeStageDiagOp n) x‖ ^ 2 ≤
      ((1 / 2 : ℝ) ^ (n + 1) * ‖x‖) ^ 2 := by
    rw [lp_norm_sq_tsum, mul_pow, lp_norm_sq_tsum x, ← tsum_mul_left]
    exact (lp_summable_sq _).tsum_le_tsum hle ((lp_summable_sq x).mul_left _)
  nlinarith [norm_nonneg ((primeStageDiagOp (n + 1) - primeStageDiagOp n) x),
    mul_nonneg (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) by positivity) (norm_nonneg x)]

theorem primeInductiveStage_tendsto :
    Tendsto primeInductiveStage atTop (𝓝 primeBandedSeed) := by
  have hdist : ∀ n : ℕ, ‖primeBandedSeed - primeInductiveStage n‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    rw [primeBandedSeed, primeInductiveStage, brickworkConj_sub, brickworkConj_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have hle : ∀ m : ℕ, ‖(primeDiagOp - primeStageDiagOp n) x m‖ ^ 2 ≤
        ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 * ‖x m‖ ^ 2 := by
      intro m
      change ‖(primeSortedEig m : ℂ) * x m - (primeStageDiag n m : ℂ) * x m‖ ^ 2 ≤ _
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hdiff_le : |primeSortedEig m - primeStageDiag n m| ≤ (1 / 2 : ℝ) ^ (n + 1) := by
        unfold primeStageDiag
        by_cases h1 : m < primeStageCut n
        · simp only [h1, ↓reduceIte, sub_self, abs_zero]; positivity
        · simp only [h1, ↓reduceIte, sub_zero, abs_of_pos (primeSortedEig_pos m)]
          exact (primeSortedEig_antitone (Nat.le_of_not_lt h1)).trans (primeStageCut_eig_le n)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2) (sq_nonneg _)
    have hsq : ‖(primeDiagOp - primeStageDiagOp n) x‖ ^ 2 ≤
        ((1 / 2 : ℝ) ^ (n + 1) * ‖x‖) ^ 2 := by
      rw [lp_norm_sq_tsum, mul_pow, lp_norm_sq_tsum x, ← tsum_mul_left]
      exact (lp_summable_sq _).tsum_le_tsum hle ((lp_summable_sq x).mul_left _)
    nlinarith [norm_nonneg ((primeDiagOp - primeStageDiagOp n) x),
      mul_nonneg (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) by positivity) (norm_nonneg x)]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hgeom : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hgeom ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_comm, dist_eq_norm]
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
  exact lt_of_le_of_lt (hdist n) h1

theorem primeInductiveStage_col_le (n j : ℕ) :
    ‖primeInductiveStage n (stdBasis j)‖ ≤ primeSortedEig (j - 2) := by
  rw [primeInductiveStage, brickworkConj_apply, brickworkU.norm_map]
  let w := brickworkU.symm (stdBasis j)
  let y := primeStageDiagOp n w
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]
    rw [brickworkU.symm.norm_map]
    unfold stdBasis
    simp [lp.norm_single]
  have hbd_sq : ‖y‖ ^ 2 ≤ (primeSortedEig (j - 2)) ^ 2 := by
    rw [lp_norm_sq_tsum y]
    have h1 : (∑' m : ℕ, ‖w m‖ ^ 2) = 1 := by rw [← lp_norm_sq_tsum w, hw_norm, one_pow]
    have hmul : (primeSortedEig (j - 2)) ^ 2 =
        ∑' m : ℕ, (primeSortedEig (j - 2)) ^ 2 * ‖w m‖ ^ 2 := by
      rw [tsum_mul_left, h1, mul_one]
    rw [hmul]
    refine (lp_summable_sq y).tsum_le_tsum (fun m => ?_) ((lp_summable_sq w).mul_left _)
    by_cases hmj : 2 < Int.natAbs ((m : ℤ) - (j : ℤ))
    · have hw0 : w m = 0 := (brickworkU_support_radius_le_two m j hmj).2
      change ‖(primeStageDiag n m : ℂ) * w m‖ ^ 2 ≤ _
      rw [hw0, mul_zero, norm_zero, zero_pow two_ne_zero]
      positivity
    · have hm_ge : j - 2 ≤ m := by omega
      have hle : primeStageDiag n m ≤ primeSortedEig (j - 2) :=
        (primeStageDiag_le n m).trans (primeSortedEig_antitone hm_ge)
      change ‖(primeStageDiag n m : ℂ) * w m‖ ^ 2 ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (primeStageDiag_nonneg n m), mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (primeStageDiag_nonneg n m) hle 2) (sq_nonneg _)
  nlinarith [norm_nonneg y, (primeSortedEig_pos (j - 2)).le]

/-- **Intrinsic `#hp_natural`-Clean Non-Constant `BandedStageSequence`:**
Assembles `primeBandedSeed` as the norm limit of genuinely non-constant growing-block brickwork
stages `primeInductiveStage n`. -/
noncomputable def primeBandedStageSequence : BandedStageSequence where
  stage := primeInductiveStage
  inc := fun n => (1 / 2 : ℝ) ^ (n + 1)
  ceil := primeSortedEig 0
  ceil_lt_one := primeSortedEig_lt_one 0
  inc_summable := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
    (fun _ _ h => Nat.succ.inj h)
  stage_step := primeInductiveStage_step
  stage_sa := fun n => by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪brickworkU (primeStageDiagOp n (brickworkU.symm x)), y⟫_ℂ =
      ⟪x, brickworkU (primeStageDiagOp n (brickworkU.symm y))⟫_ℂ
    rw [← brickworkU.symm.inner_map_map, brickworkU.symm_apply_apply]
    have hsym := (diagOp_isSelfAdjoint_of_real (fun m => primeStageDiag n m) (primeSortedEig 0)
      (primeSortedEig_pos 0).le (fun m => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (primeStageDiag_nonneg n m)]
        exact (primeStageDiag_le n m).trans (primeSortedEig_le_zero m))).isSymmetric
      (brickworkU.symm x) (brickworkU.symm y)
    change ⟪(primeStageDiagOp n : HalfLine →ₗ[ℂ] HalfLine) (brickworkU.symm x), brickworkU.symm y⟫_ℂ = _
    unfold primeStageDiagOp
    rw [hsym]
    change ⟪brickworkU.symm x, primeStageDiagOp n (brickworkU.symm y)⟫_ℂ = _
    rw [← brickworkU.inner_map_map, brickworkU.apply_symm_apply]
    rfl
  stage_pos := fun n u => by
    change 0 ≤ (⟪u, brickworkU (primeStageDiagOp n (brickworkU.symm u))⟫_ℂ).re
    rw [← brickworkU.symm.inner_map_map, brickworkU.symm_apply_apply, lp.inner_eq_tsum (𝕜 := ℂ)]
    have hsumm := lp.summable_inner (𝕜 := ℂ) (brickworkU.symm u) (primeStageDiagOp n (brickworkU.symm u))
    rw [Complex.re_tsum hsumm]
    refine tsum_nonneg fun k => ?_
    have hnn := primeStageDiag_nonneg n k
    simp only [primeStageDiagOp, diagOp_apply, RCLike.inner_apply, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    nlinarith [mul_nonneg hnn (sq_nonneg (brickworkU.symm u k).re),
      mul_nonneg hnn (sq_nonneg (brickworkU.symm u k).im)]
  stage_norm_le := fun n => by
    rw [primeInductiveStage, brickworkConj_norm]
    exact diagOp_norm_le _ _ _ _
  stage_power_conf := fun n => by
    unfold primeInductiveStage primeStageDiagOp
    exact brickworkConj_diag_all_power_confinement _ _ _ _

/-- The norm limit of the non-constant inductive stage sequence equals `primeBandedSeed`. -/
theorem assembledSeed_primeBandedStageSequence :
    assembledSeed primeBandedStageSequence = primeBandedSeed :=
  tendsto_nhds_unique (assembledSeed_tendsto primeBandedStageSequence) primeInductiveStage_tendsto

end NonConstantInductiveStageSequence

/-! ### Strict `#hp_natural` Dependency & Axiom Verification -/

#hp_natural primeGradedX
#hp_natural primeSortedEig
#hp_natural primeDiagOp
#hp_natural primeBandedSeed
#hp_natural primeBandedK0
#hp_natural primeBandedK
#hp_natural primeBandedQ
#hp_natural primeBandedBoundedInv
#hp_natural primeBandedHamiltonian
#hp_natural primeStageCut
#hp_natural primeInductiveStage
#hp_natural primeBandedStageSequence

#print axioms posEigVal_above_finite
#print axioms eigenspace_finiteDimensional
#print axioms eigRankEquiv_antitone
#print axioms eigRankEquiv_tendsto_zero
#print axioms primeSortedEig_antitone
#print axioms primeSortedEig_tendsto_zero
#print axioms primeBandedSeed_sa
#print axioms primeBandedSeed_pos
#print axioms primeBandedSeed_norm_lt_one
#print axioms primeBandedSeed_inj
#print axioms primeBandedSeed_all_power_confinement
#print axioms primeBandedSeed_compact
#print axioms primeBandedSeed_infinitely_nondiagonal
#print axioms primeBandedSeed_even_cut_properties
#print axioms primeBanded_chiral_and_factorization
#print axioms primeInductiveStage_ne_zero
#print axioms primeInductiveStage_nonconstant
#print axioms primeInductiveStage_tendsto
#print axioms assembledSeed_primeBandedStageSequence

end PrimeHamiltonian.PrimeBandedNatural
