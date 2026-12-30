import PrimeHamiltonian.UnboundedChiralHamiltonian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Finite-Dimensional Reducing Subspaces, Functional Calculus & All-Time Dynamical Confinement (`PrimeHamiltonian`, Prop. 5.2)

This module upgrades polynomial radius-four confinement (`⟪e_i, X^k e_j⟫ = 0` for `|i - j| > 4`)
from `PrimeHamiltonian.ConcreteBandedOperator` to full continuous/resolvent functional calculus
and **exact all-time unitary Schrödinger evolution `e^{-i t H}`** (`PrimeHamiltonian`, Proposition 5.2):

1. **9-Site Window & Finite-Dimensional Cyclic Reducing Subspaces (`cyclicSubspace_reducing`):**
   For each site `j : ℕ`, define the 9-site window
   `windowSubspace j := span ℂ {stdBasis i | i ∈ [j - 4, j + 4]}` (`FiniteDimensional`, `dim ≤ 9`)
   and the `X`-cyclic subspace `cyclicSubspace X j := span ℂ {X^k e_j | k : ℕ}`.
   Whenever `X : HalfLine →L[ℂ] HalfLine` is self-adjoint and obeys polynomial radius-four
   confinement, we prove:
   - `cyclicSubspace X j ≤ windowSubspace j`;
   - `cyclicSubspace X j` is finite-dimensional, closed, and reduces `X` (both `K_j` and `K_jᗮ`
     are `X`-invariant).
2. **Functional-Calculus Radius-Four Confinement (`bandedK0_radius_four`, `bandedQ_radius_four`):**
   Using Neumann-series convergence for `Ring.inverse (1 - a • X)` and `CFC.sqrt_unique` on the
   orthogonal decomposition `K_j ⊕ K_jᗮ`, we prove that `bandedK0 X = X (1 - 3/4 X)⁻¹` and
   `bandedQ X = √(X (1 - X)⁻¹)` (`= A⁻¹`) both leave `cyclicSubspace X j` invariant and hence
   obey exact radius-four confinement:
   `∀ i j, 4 < |i - j| → ⟪e_i, bandedK0 X e_j⟫ = 0 ∧ ⟪e_i, bandedQ X e_j⟫ = 0`.
3. **Exact All-Time Unitary Schrödinger Evolution `ψ(t) = e^{-i t H}(e_j, 0)` (`schrodingerOrbit_all_time_confinement`):**
   For ANY compact, self-adjoint, positive, injective strict contraction `X` obeying polynomial
   radius-four confinement, `Q_j := (bandedQ X)|_{K_j}` is an injective (hence bijective!)
   self-adjoint operator on the finite-dimensional reducing space `K_j`. Its inverse
   `A_j := Q_j⁻¹ : K_j →L[ℂ] K_j` defines the doubled finite-dimensional self-adjoint generator
   `H_j = [[0, A_j], [A_j, 0]]` on `K_j ⊕₂ K_j`, and `schrodingerOrbit X j t := exp(-i t H_j)(e_j, 0)`
   (embedded into `DoubledHalfLine`) satisfies for ALL `t ∈ ℝ`:
   - `schrodingerOrbit X j 0 = (e_j, 0)`;
   - `schrodingerOrbit X j t ∈ (bandedHamiltonian X).domain`;
   - **Exact Schrödinger ODE:** `HasDerivAt (schrodingerOrbit X j) ((-i) • H (ψ t)) t`;
   - **Exact unitarity:** `‖schrodingerOrbit X j t‖ = 1`;
   - **Exact all-time radius-four confinement:** for ALL `t ∈ ℝ` and ALL `i : ℕ` with `|i - j| > 4`,
     `⟪(e_i, 0), schrodingerOrbit X j t⟫ = 0` and `⟪(0, e_i), schrodingerOrbit X j t⟫ = 0`!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology
open scoped BigOperators InnerProductSpace ENNReal
open PrimeHamiltonian.LimitOperator
open PrimeHamiltonian.ConcreteBandedOperator
open PrimeHamiltonian.UnboundedChiralHamiltonian
open HilbertPolya.DirectSpectrum.Raw

namespace PrimeHamiltonian.DynamicalConfinement

section WindowAndCyclicSubspace

/-- Explicit finite index set `[j - 4, j + 4]` of sites within distance `4` of `j`. -/
def windowFinset (j : ℕ) : Finset ℕ :=
  Finset.Icc (j - 4) (j + 4)

lemma mem_windowFinset_iff (j i : ℕ) :
    i ∈ windowFinset j ↔ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ 4 := by
  simp only [windowFinset, Finset.mem_Icc]
  omega

/-- The 9-site coordinate window subspace `span ℂ {stdBasis i | |i - j| ≤ 4}` in `HalfLine`. -/
noncomputable def windowSubspace (j : ℕ) : Submodule ℂ HalfLine :=
  Submodule.span ℂ ((windowFinset j : Set ℕ).image stdBasis)

lemma windowSubspace_finiteDimensional (j : ℕ) :
    FiniteDimensional ℂ (windowSubspace j) := by
  unfold windowSubspace
  exact FiniteDimensional.span_of_finite ℂ ((windowFinset j).finite_toSet.image stdBasis)

lemma windowSubspace_finrank_le_nine (j : ℕ) :
    Module.finrank ℂ (windowSubspace j) ≤ 9 := by
  unfold windowSubspace
  have h1 : Module.finrank ℂ (Submodule.span ℂ ((windowFinset j : Set ℕ).image stdBasis)) ≤
      ((windowFinset j).image stdBasis).card := by
    have heq : ((windowFinset j : Set ℕ).image stdBasis) = (((windowFinset j).image stdBasis : Finset HalfLine) : Set HalfLine) := by
      simp
    rw [heq]
    exact finrank_span_le_card _
  have h2 : ((windowFinset j).image stdBasis).card ≤ (windowFinset j).card := Finset.card_image_le
  have h3 : (windowFinset j).card ≤ 9 := by
    simp only [windowFinset, Nat.card_Icc]
    omega
  omega

lemma inner_stdBasis_eq_coord (i : ℕ) (v : HalfLine) :
    ⟪stdBasis i, v⟫_ℂ = v i := by
  unfold stdBasis
  rw [lp.inner_single_left]
  simp [RCLike.inner_apply]

lemma stdBasis_mem_windowSubspace {j i : ℕ} (hi : Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ 4) :
    stdBasis i ∈ windowSubspace j := by
  apply Submodule.subset_span
  exact ⟨i, (mem_windowFinset_iff j i).mpr hi, rfl⟩

/-- Exact characterization of membership in `windowSubspace j` by vanishing outside `|i - j| ≤ 4`. -/
theorem mem_windowSubspace_iff (j : ℕ) (v : HalfLine) :
    v ∈ windowSubspace j ↔ ∀ i : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) → ⟪stdBasis i, v⟫_ℂ = 0 := by
  constructor
  · intro hv i hi
    refine Submodule.span_induction (p := fun w _ => ⟪stdBasis i, w⟫_ℂ = 0)
      (fun w hw => ?_) (by simp) (fun a b _ _ ha hb => by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha => by rw [inner_smul_right, ha, mul_zero]) hv
    rcases hw with ⟨k, hk, rfl⟩
    have hkj : Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 4 := (mem_windowFinset_iff j k).mp hk
    have hik : i ≠ k := by omega
    rw [inner_stdBasis_eq_coord]
    exact lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ) hik
  · intro hv
    have hv_eq : v = ∑ k ∈ windowFinset j, (v k) • stdBasis k := by
      ext m
      have hsum : (∑ k ∈ windowFinset j, (v k) • stdBasis k) m =
          ∑ k ∈ windowFinset j, v k * (stdBasis k) m := by
        induction (windowFinset j) using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih,
            lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rw [hsum]
      by_cases hm : m ∈ windowFinset j
      · rw [Finset.sum_eq_single m]
        · simp [stdBasis, lp.single_apply]
        · intro k _ hkm
          simp [stdBasis, lp.single_apply, Ne.symm hkm]
        · intro hnot; exact absurd hm hnot
      · have hgt : 4 < Int.natAbs ((m : ℤ) - (j : ℤ)) := by
          have := (mem_windowFinset_iff j m).not.mp hm
          omega
        have hvm : v m = 0 := by
          rw [← inner_stdBasis_eq_coord]
          exact hv m hgt
        rw [hvm]
        symm
        refine Finset.sum_eq_zero fun k hk => ?_
        have hmk : m ≠ k := fun h => hm (h ▸ hk)
        simp [stdBasis, lp.single_apply, hmk]
    rw [hv_eq]
    refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
    exact stdBasis_mem_windowSubspace ((mem_windowFinset_iff j k).mp hk)

/-- The `X`-cyclic subspace `K_j := span ℂ {X^k e_j | k : ℕ}` generated by site `j`. -/
noncomputable def cyclicSubspace (X : HalfLine →L[ℂ] HalfLine) (j : ℕ) : Submodule ℂ HalfLine :=
  Submodule.span ℂ (Set.range fun k : ℕ => (X ^ k) (stdBasis j))

lemma stdBasis_mem_cyclicSubspace (X : HalfLine →L[ℂ] HalfLine) (j : ℕ) :
    stdBasis j ∈ cyclicSubspace X j := by
  apply Submodule.subset_span
  exact ⟨0, by simp⟩

lemma pow_stdBasis_mem_cyclicSubspace (X : HalfLine →L[ℂ] HalfLine) (j k : ℕ) :
    (X ^ k) (stdBasis j) ∈ cyclicSubspace X j :=
  Submodule.subset_span ⟨k, rfl⟩

/-- Under all-power radius-four confinement, `cyclicSubspace X j ≤ windowSubspace j`. -/
theorem cyclicSubspace_le_windowSubspace {X : HalfLine →L[ℂ] HalfLine}
    (hconf : ∀ k i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, (X ^ k) (stdBasis j)⟫_ℂ = 0) (j : ℕ) :
    cyclicSubspace X j ≤ windowSubspace j := by
  rw [cyclicSubspace, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  exact (mem_windowSubspace_iff j _).mpr fun i hi => hconf k i j hi

/-- `cyclicSubspace X j` is finite-dimensional (`dim ≤ 9`), closed, and `X`-invariant. -/
theorem cyclicSubspace_finiteDimensional {X : HalfLine →L[ℂ] HalfLine}
    (hconf : ∀ k i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, (X ^ k) (stdBasis j)⟫_ℂ = 0) (j : ℕ) :
    FiniteDimensional ℂ (cyclicSubspace X j) := by
  letI := windowSubspace_finiteDimensional j
  exact Submodule.finiteDimensional_of_le (cyclicSubspace_le_windowSubspace hconf j)

theorem cyclicSubspace_finrank_le_nine {X : HalfLine →L[ℂ] HalfLine}
    (hconf : ∀ k i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, (X ^ k) (stdBasis j)⟫_ℂ = 0) (j : ℕ) :
    Module.finrank ℂ (cyclicSubspace X j) ≤ 9 := by
  letI := windowSubspace_finiteDimensional j
  exact le_trans (Submodule.finrank_mono (cyclicSubspace_le_windowSubspace hconf j))
    (windowSubspace_finrank_le_nine j)

theorem cyclicSubspace_isClosed {X : HalfLine →L[ℂ] HalfLine}
    (hconf : ∀ k i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, (X ^ k) (stdBasis j)⟫_ℂ = 0) (j : ℕ) :
    IsClosed (cyclicSubspace X j : Set HalfLine) := by
  letI := cyclicSubspace_finiteDimensional hconf j
  exact Submodule.closed_of_finiteDimensional (cyclicSubspace X j)

theorem cyclicSubspace_X_invariant (X : HalfLine →L[ℂ] HalfLine) (j : ℕ) :
    ∀ v ∈ cyclicSubspace X j, X v ∈ cyclicSubspace X j := by
  intro v hv
  refine Submodule.span_induction (p := fun w _ => X w ∈ cyclicSubspace X j)
    (fun w hw => ?_) (by simp)
    (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hv
  rcases hw with ⟨k, rfl⟩
  have hpow : X ((X ^ k) (stdBasis j)) = (X ^ (k + 1)) (stdBasis j) := by
    rw [pow_succ']
    rfl
  rw [hpow]
  exact pow_stdBasis_mem_cyclicSubspace X j (k + 1)

theorem cyclicSubspace_orth_X_invariant {X : HalfLine →L[ℂ] HalfLine}
    (hsa : IsSelfAdjoint X) (j : ℕ) :
    ∀ v ∈ (cyclicSubspace X j)ᗮ, X v ∈ (cyclicSubspace X j)ᗮ := by
  intro v hv
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro u hu
  have hsym := hsa.isSymmetric u v
  rw [← hsym]
  exact hv (X u) (cyclicSubspace_X_invariant X j u hu)

end WindowAndCyclicSubspace

section FunctionalCalculusConfinement

/-- If a closed subspace `K` is `X`-invariant and `‖a • X‖ < 1`, then `Ring.inverse (1 - a • X)`
leaves `K` invariant (via the convergent Neumann series `∑ (a • X)^n`). -/
theorem ringInverse_one_sub_mapsTo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {X : E →L[ℂ] E} {a : ℂ} (haX : ‖a • X‖ < 1)
    {K : Submodule ℂ E} (hKclosed : IsClosed (K : Set E))
    (hKX : ∀ v ∈ K, X v ∈ K) :
    ∀ v ∈ K, Ring.inverse (1 - a • X) v ∈ K := by
  let Y : E →L[ℂ] E := a • X
  have hKY : ∀ v ∈ K, Y v ∈ K := fun v hv => Submodule.smul_mem K a (hKX v hv)
  have hKY_pow : ∀ n : ℕ, ∀ v ∈ K, (Y ^ n) v ∈ K := by
    intro n
    induction n with
    | zero => intro v hv; simpa using hv
    | succ n ih =>
      intro v hv
      rw [pow_succ']
      exact hKY _ (ih v hv)
  have hsum_norm : Summable (fun n : ℕ => ‖Y‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg Y) haX
  have hsum_op : Summable (fun n : ℕ => Y ^ n) :=
    Summable.of_norm_bounded (g := fun n : ℕ => ‖Y‖ ^ n) hsum_norm
      (fun n => ContinuousLinearMap.opNorm_pow_le Y n)
  -- Check `(1 - Y) * (∑' n, Y^n) = 1`:
  have htsum_eq : (∑' n : ℕ, Y ^ n) = Ring.inverse (1 - Y) := by
    have hu : IsUnit (1 - Y) := (Units.oneSub (R := E →L[ℂ] E) Y haX).isUnit
    have hmul : (1 - Y) * (∑' n : ℕ, Y ^ n) = 1 := by
      have hshift : Y * (∑' n : ℕ, Y ^ n) = ∑' n : ℕ, Y ^ (n + 1) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun n => ?_
        rw [pow_succ']
      rw [sub_mul, one_mul, hshift]
      have h0 := hsum_op.tsum_eq_zero_add
      rw [pow_zero] at h0
      rw [h0, add_sub_cancel_right]
    have hinv : Ring.inverse (1 - Y) * (1 - Y) = 1 := Ring.inverse_mul_cancel _ hu
    calc
      (∑' n : ℕ, Y ^ n) = (Ring.inverse (1 - Y) * (1 - Y)) * (∑' n : ℕ, Y ^ n) := by
        rw [hinv, one_mul]
      _ = Ring.inverse (1 - Y) * ((1 - Y) * (∑' n : ℕ, Y ^ n)) := by rw [mul_assoc]
      _ = Ring.inverse (1 - Y) := by rw [hmul, mul_one]
  intro v hv
  have hlim : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, Y ^ n) v) atTop
      (nhds ((∑' n : ℕ, Y ^ n) v)) :=
    ((ContinuousLinearMap.apply ℂ E v).continuous.tendsto _).comp hsum_op.hasSum.tendsto_sum_nat
  rw [htsum_eq] at hlim
  refine hKclosed.mem_of_tendsto hlim (Eventually.of_forall fun N => ?_)
  have hsum_v : (∑ n ∈ Finset.range N, Y ^ n) v = ∑ n ∈ Finset.range N, (Y ^ n) v := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ContinuousLinearMap.add_apply, ih]
  rw [hsum_v]
  exact Submodule.sum_mem K fun n _ => hKY_pow n v hv

/-- `bandedK0 X = X (1 - 3/4 X)⁻¹` leaves `cyclicSubspace X j` invariant and obeys radius-four confinement. -/
theorem bandedK0_radius_four_confinement {X : HalfLine →L[ℂ] HalfLine}
    (hX : ‖X‖ < 1)
    (hconf : ∀ k i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, (X ^ k) (stdBasis j)⟫_ℂ = 0) :
    (∀ j : ℕ, ∀ v ∈ cyclicSubspace X j, bandedK0 X v ∈ cyclicSubspace X j) ∧
    (∀ i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, bandedK0 X (stdBasis j)⟫_ℂ = 0) := by
  have h34 : ‖(3 / 4 : ℂ) • X‖ < 1 := by
    rw [norm_smul]
    have hc : ‖(3 / 4 : ℂ)‖ = (3 / 4 : ℝ) := by norm_num
    rw [hc]
    linarith [norm_nonneg X]
  have hinv : ∀ j : ℕ, ∀ v ∈ cyclicSubspace X j, bandedK0 X v ∈ cyclicSubspace X j := by
    intro j v hv
    exact cyclicSubspace_X_invariant X j _
      (ringInverse_one_sub_mapsTo h34 (cyclicSubspace_isClosed hconf j)
        (cyclicSubspace_X_invariant X j) v hv)
  refine ⟨hinv, fun i j hij => ?_⟩
  have hmem : bandedK0 X (stdBasis j) ∈ windowSubspace j :=
    cyclicSubspace_le_windowSubspace hconf j
      (hinv j (stdBasis j) (stdBasis_mem_cyclicSubspace X j))
  exact (mem_windowSubspace_iff j _).mp hmem i hij

private lemma orth_proj_decomp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (K : Submodule ℂ E) [K.HasOrthogonalProjection] (x : E) :
    (K.orthogonalProjection x : E) + ((Kᗮ).orthogonalProjection x : E) = x := by
  have hmem : x - (K.orthogonalProjection x : E) ∈ Kᗮ :=
    Submodule.sub_orthogonalProjection_mem_orthogonal x
  have hP2_sub : ((Kᗮ).orthogonalProjection (x - (K.orthogonalProjection x : E)) : E) =
      x - (K.orthogonalProjection x : E) := by
    have h := (Kᗮ).orthogonalProjection_mem_subspace_eq_self ⟨x - (K.orthogonalProjection x : E), hmem⟩
    exact congrArg Subtype.val h
  have hP2_K : ((Kᗮ).orthogonalProjection (K.orthogonalProjection x : E) : E) = 0 := by
    have hmem_orth : (K.orthogonalProjection x : E) ∈ (Kᗮ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have h0 := (Submodule.mem_orthogonal K w).mp hw _ (K.orthogonalProjection x).2
      have := congrArg star h0
      simpa [inner_conj_symm] using this
    have h := Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero hmem_orth
    exact congrArg Subtype.val h
  have hP2_eq : ((Kᗮ).orthogonalProjection x : E) = x - (K.orthogonalProjection x : E) := by
    have hsplit : x = (x - (K.orthogonalProjection x : E)) + (K.orthogonalProjection x : E) := by abel
    conv_lhs => rw [hsplit]
    rw [map_add, Submodule.coe_add, hP2_sub, hP2_K, add_zero]
  rw [hP2_eq]
  abel

/-- If a positive bounded operator `Z ≥ 0` on a Hilbert space `E` leaves a closed subspace `K`
invariant (`∀ v ∈ K, Z v ∈ K`), then its unique positive square root `opSqrt Z` ALSO leaves `K`
invariant! (Proved cleanly by decomposing `opSqrt Z` on `K ⊕ Kᗮ` and applying `CFC.sqrt_unique`.) -/
theorem opSqrt_mapsTo_of_reducing {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {Z : E →L[ℂ] E} (hZ : 0 ≤ Z)
    {K : Submodule ℂ E} [K.HasOrthogonalProjection]
    (hKZ : ∀ v ∈ K, Z v ∈ K) :
    ∀ v ∈ K, HilbertPolya.PrimeJacobi.opSqrt Z v ∈ K := by
  letI : CompleteSpace K := K.completeSpace_coe_of_hasOrthogonalProjection
  letI : CompleteSpace (Kᗮ) := (Submodule.isClosed_orthogonal K).completeSpace_coe
  have hZsa : IsSelfAdjoint Z := (ContinuousLinearMap.nonneg_iff_isPositive.mp hZ).isSelfAdjoint
  have hKorthZ : ∀ v ∈ Kᗮ, Z v ∈ Kᗮ := by
    intro v hv
    rw [Submodule.mem_orthogonal] at hv ⊢
    intro u hu
    rw [← hZsa.isSymmetric u v]
    exact hv (Z u) (hKZ u hu)
  let Z1 : K →L[ℂ] K := Z.restrict hKZ
  let Z2 : Kᗮ →L[ℂ] Kᗮ := Z.restrict hKorthZ
  have hZ1_nn : 0 ≤ Z1 := by
    apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
    rw [ContinuousLinearMap.isPositive_iff_complex]
    intro u
    exact (ContinuousLinearMap.isPositive_iff_complex Z).mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hZ) u.1
  have hZ2_nn : 0 ≤ Z2 := by
    apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
    rw [ContinuousLinearMap.isPositive_iff_complex]
    intro u
    exact (ContinuousLinearMap.isPositive_iff_complex Z).mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hZ) u.1
  let Q1 : K →L[ℂ] K := HilbertPolya.PrimeJacobi.opSqrt Z1
  let Q2 : Kᗮ →L[ℂ] Kᗮ := HilbertPolya.PrimeJacobi.opSqrt Z2
  have hQ1_nn : 0 ≤ Q1 := CFC.sqrt_nonneg Z1
  have hQ2_nn : 0 ≤ Q2 := CFC.sqrt_nonneg Z2
  have hQ1_sq : Q1 * Q1 = Z1 := CFC.sqrt_mul_sqrt_self Z1 hZ1_nn
  have hQ2_sq : Q2 * Q2 = Z2 := CFC.sqrt_mul_sqrt_self Z2 hZ2_nn
  let P1 : E →L[ℂ] K := K.orthogonalProjection
  let P2 : E →L[ℂ] Kᗮ := (Kᗮ).orthogonalProjection
  let S : E →L[ℂ] E := (K.subtypeL.comp (Q1.comp P1)) + ((Kᗮ).subtypeL.comp (Q2.comp P2))
  have hP1_K : ∀ u : K, P1 u.1 = u := fun u => K.orthogonalProjection_mem_subspace_eq_self u
  have hP1_Korth : ∀ u : Kᗮ, P1 u.1 = 0 := fun u =>
    Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero u.2
  have hP2_Korth : ∀ u : Kᗮ, P2 u.1 = u := fun u => (Kᗮ).orthogonalProjection_mem_subspace_eq_self u
  have hP2_K : ∀ u : K, P2 u.1 = 0 := fun u => by
    apply Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero
    rw [Submodule.mem_orthogonal]
    intro w hw
    exact (Submodule.mem_orthogonal K w).mp hw u.1 u.2 |> fun h => by
      have := congrArg star h
      simpa [inner_conj_symm] using this
  have hS_pos : S.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff_complex]
    intro x
    have hx_split : x = (P1 x : E) + (P2 x : E) := (orth_proj_decomp K x).symm
    have hSx : S x = (Q1 (P1 x) : E) + (Q2 (P2 x) : E) := rfl
    have horth1 : ⟪(Q1 (P1 x) : E), (P2 x : E)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal K (P2 x : E)).mp (P2 x).2 _ (Q1 (P1 x)).2
    have horth2 : ⟪(Q2 (P2 x) : E), (P1 x : E)⟫_ℂ = 0 := by
      have h0 := (Submodule.mem_orthogonal K (Q2 (P2 x) : E)).mp (Q2 (P2 x)).2 _ (P1 x).2
      have := congrArg star h0
      simpa [inner_conj_symm] using this
    have hinner : ⟪S x, x⟫_ℂ = ⟪Q1 (P1 x), P1 x⟫_ℂ + ⟪Q2 (P2 x), P2 x⟫_ℂ := by
      conv_lhs => rw [hSx, hx_split]
      rw [inner_add_left, inner_add_right, inner_add_right, horth1, horth2, add_zero, zero_add]
      rfl
    have hp1 := (ContinuousLinearMap.isPositive_iff_complex Q1).mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hQ1_nn) (P1 x)
    have hp2 := (ContinuousLinearMap.isPositive_iff_complex Q2).mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hQ2_nn) (P2 x)
    rw [hinner]
    refine ⟨?_, ?_⟩
    · simp only [map_add, hp1.1, hp2.1]
    · simp only [Complex.add_re]
      linarith [hp1.2, hp2.2]
  have hS_sq : S * S = Z := by
    apply ContinuousLinearMap.ext
    intro x
    change S (S x) = Z x
    have hSx : S x = (Q1 (P1 x) : E) + (Q2 (P2 x) : E) := rfl
    have hP1Sx : P1 (S x) = Q1 (P1 x) := by
      rw [hSx, map_add, hP1_K, hP1_Korth, add_zero]
    have hP2Sx : P2 (S x) = Q2 (P2 x) := by
      rw [hSx, map_add, hP2_K, hP2_Korth, zero_add]
    change (Q1 (P1 (S x)) : E) + (Q2 (P2 (S x)) : E) = Z x
    rw [hP1Sx, hP2Sx]
    have h1 : Q1 (Q1 (P1 x)) = Z1 (P1 x) := congrArg (fun L : K →L[ℂ] K => L (P1 x)) hQ1_sq
    have h2 : Q2 (Q2 (P2 x)) = Z2 (P2 x) := congrArg (fun L : Kᗮ →L[ℂ] Kᗮ => L (P2 x)) hQ2_sq
    rw [h1, h2]
    change Z (P1 x : E) + Z (P2 x : E) = Z x
    rw [← map_add]
    exact congrArg Z (orth_proj_decomp K x)
  have hEq : HilbertPolya.PrimeJacobi.opSqrt Z = S := by
    unfold HilbertPolya.PrimeJacobi.opSqrt
    exact (CFC.sqrt_unique hS_sq (ContinuousLinearMap.nonneg_iff_isPositive.mpr hS_pos)).symm
  intro v hv
  rw [hEq]
  change (Q1 (P1 v) : E) + (Q2 (P2 v) : E) ∈ K
  have hP2v : P2 v = 0 := hP2_K ⟨v, hv⟩
  rw [hP2v, map_zero]
  simp

/-- `bandedQ X = √(X (1 - X)⁻¹)` leaves `cyclicSubspace X j` invariant and obeys exact
radius-four confinement. -/
theorem bandedQ_radius_four_confinement {X : HalfLine →L[ℂ] HalfLine}
    (hsa : IsSelfAdjoint X) (hpos : ∀ u : HalfLine, 0 ≤ (⟪u, X u⟫_ℂ).re) (hX : ‖X‖ < 1)
    (hconf : ∀ k i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, (X ^ k) (stdBasis j)⟫_ℂ = 0) :
    (∀ j : ℕ, ∀ v ∈ cyclicSubspace X j, bandedQ X v ∈ cyclicSubspace X j) ∧
    (∀ i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, bandedQ X (stdBasis j)⟫_ℂ = 0) := by
  have hZ_nn : 0 ≤ X.comp (Ring.inverse (1 - X)) := by
    have hp : X.IsPositive := by
      rw [ContinuousLinearMap.isPositive_iff_complex]
      intro u
      have hsym : ⟪X u, u⟫_ℂ = ⟪u, X u⟫_ℂ := hsa.isSymmetric u u
      have him : (⟪X u, u⟫_ℂ).im = 0 := by
        have hc : (starRingEnd ℂ) ⟪X u, u⟫_ℂ = ⟪X u, u⟫_ℂ := by
          rw [inner_conj_symm]; exact hsym.symm
        exact Complex.conj_eq_iff_im.mp hc
      exact ⟨by apply Complex.ext <;> simp [him], by rw [hsym]; exact hpos u⟩
    have hu : IsUnit (1 - X) := (Units.oneSub (R := HalfLine →L[ℂ] HalfLine) X hX).isUnit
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
  have hQ_inv : ∀ j : ℕ, ∀ v ∈ cyclicSubspace X j, bandedQ X v ∈ cyclicSubspace X j := by
    intro j
    letI : CompleteSpace (cyclicSubspace X j) :=
      (cyclicSubspace_isClosed hconf j).completeSpace_coe
    have hZ_inv : ∀ v ∈ cyclicSubspace X j, X.comp (Ring.inverse (1 - X)) v ∈ cyclicSubspace X j := by
      intro v hv
      have h1X : ‖(1 : ℂ) • X‖ < 1 := by simpa using hX
      have hrinv := ringInverse_one_sub_mapsTo h1X (cyclicSubspace_isClosed hconf j)
        (cyclicSubspace_X_invariant X j) v hv
      simp only [one_smul] at hrinv
      exact cyclicSubspace_X_invariant X j _ hrinv
    exact opSqrt_mapsTo_of_reducing hZ_nn hZ_inv
  refine ⟨hQ_inv, fun i j hij => ?_⟩
  have hmem : bandedQ X (stdBasis j) ∈ windowSubspace j :=
    cyclicSubspace_le_windowSubspace hconf j
      (hQ_inv j (stdBasis j) (stdBasis_mem_cyclicSubspace X j))
  exact (mem_windowSubspace_iff j _).mp hmem i hij

end FunctionalCalculusConfinement

section AllTimeSchrodingerEvolution

/-- Finite-dimensional positive inverse operator `A_j = (Q|_{K_j})⁻¹` on `cyclicSubspace X j`. -/
noncomputable def localBlockA {X : HalfLine →L[ℂ] HalfLine}
    (hc : IsCompactOperator X) (hsa : IsSelfAdjoint X)
    (hpos : ∀ u : HalfLine, 0 ≤ (⟪u, X u⟫_ℂ).re)
    (hinj : Function.Injective X) (hX : ‖X‖ < 1)
    (hconf : ∀ k i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, (X ^ k) (stdBasis j)⟫_ℂ = 0)
    (j : ℕ) :
    cyclicSubspace X j →L[ℂ] cyclicSubspace X j := by
  letI : FiniteDimensional ℂ (cyclicSubspace X j) := cyclicSubspace_finiteDimensional hconf j
  have hQ_inv := (bandedQ_radius_four_confinement hsa hpos hX hconf).1 j
  let Qj : cyclicSubspace X j →ₗ[ℂ] cyclicSubspace X j := ((bandedQ X).restrict hQ_inv).toLinearMap
  have hQj_inj : Function.Injective Qj := by
    intro u v huv
    have hQinj := (bandedQ_properties hc hsa hpos hinj hX).2.2.2.1
    exact Subtype.ext (hQinj (congrArg Subtype.val huv))
  let eqv : cyclicSubspace X j ≃ₗ[ℂ] cyclicSubspace X j :=
    LinearEquiv.ofInjectiveEndo Qj hQj_inj
  exact eqv.symm.toLinearMap.toContinuousLinearMap

lemma localBlockA_right_inv {X : HalfLine →L[ℂ] HalfLine}
    (hc : IsCompactOperator X) (hsa : IsSelfAdjoint X)
    (hpos : ∀ u : HalfLine, 0 ≤ (⟪u, X u⟫_ℂ).re)
    (hinj : Function.Injective X) (hX : ‖X‖ < 1)
    (hconf : ∀ k i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, (X ^ k) (stdBasis j)⟫_ℂ = 0)
    (j : ℕ) (u : cyclicSubspace X j) :
    bandedQ X (localBlockA hc hsa hpos hinj hX hconf j u : HalfLine) = (u : HalfLine) := by
  unfold localBlockA
  letI : FiniteDimensional ℂ (cyclicSubspace X j) := cyclicSubspace_finiteDimensional hconf j
  have hQ_inv := (bandedQ_radius_four_confinement hsa hpos hX hconf).1 j
  let Qj : cyclicSubspace X j →ₗ[ℂ] cyclicSubspace X j := ((bandedQ X).restrict hQ_inv).toLinearMap
  have hQj_inj : Function.Injective Qj := by
    intro a b hab
    exact Subtype.ext ((bandedQ_properties hc hsa hpos hinj hX).2.2.2.1 (congrArg Subtype.val hab))
  let eqv := LinearEquiv.ofInjectiveEndo Qj hQj_inj
  have h := eqv.apply_symm_apply u
  exact congrArg Subtype.val h

lemma localBlockA_isSelfAdjoint {X : HalfLine →L[ℂ] HalfLine}
    (hc : IsCompactOperator X) (hsa : IsSelfAdjoint X)
    (hpos : ∀ u : HalfLine, 0 ≤ (⟪u, X u⟫_ℂ).re)
    (hinj : Function.Injective X) (hX : ‖X‖ < 1)
    (hconf : ∀ k i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, (X ^ k) (stdBasis j)⟫_ℂ = 0)
    (j : ℕ) :
    ∀ u v : cyclicSubspace X j,
      ⟪localBlockA hc hsa hpos hinj hX hconf j u, v⟫_ℂ =
        ⟪u, localBlockA hc hsa hpos hinj hX hconf j v⟫_ℂ := by
  intro u v
  have hQ_sa := (bandedQ_properties hc hsa hpos hinj hX).2.1
  let a := localBlockA hc hsa hpos hinj hX hconf j u
  let b := localBlockA hc hsa hpos hinj hX hconf j v
  have ha : bandedQ X (a : HalfLine) = (u : HalfLine) := localBlockA_right_inv hc hsa hpos hinj hX hconf j u
  have hb : bandedQ X (b : HalfLine) = (v : HalfLine) := localBlockA_right_inv hc hsa hpos hinj hX hconf j v
  change ⟪(a : HalfLine), (v : HalfLine)⟫_ℂ = ⟪(u : HalfLine), (b : HalfLine)⟫_ℂ
  rw [← ha, ← hb]
  exact (hQ_sa.isSymmetric (a : HalfLine) (b : HalfLine)).symm

/-- Finite-dimensional doubled chiral generator `H_j = [[0, A_j], [A_j, 0]]` on `K_j ⊕₂ K_j`. -/
noncomputable def localDoubledH {X : HalfLine →L[ℂ] HalfLine}
    (hc : IsCompactOperator X) (hsa : IsSelfAdjoint X)
    (hpos : ∀ u : HalfLine, 0 ≤ (⟪u, X u⟫_ℂ).re)
    (hinj : Function.Injective X) (hX : ‖X‖ < 1)
    (hconf : ∀ k i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, (X ^ k) (stdBasis j)⟫_ℂ = 0)
    (j : ℕ) :
    WithLp 2 (cyclicSubspace X j × cyclicSubspace X j) →L[ℂ]
      WithLp 2 (cyclicSubspace X j × cyclicSubspace X j) :=
  HilbertPolya.PrimeJacobi.swapOp (localBlockA hc hsa hpos hinj hX hconf j)

/-- Isometric embedding `ι_j : K_j ⊕₂ K_j →L[ℂ] DoubledHalfLine`. -/
noncomputable def embedDoubledCyclic (X : HalfLine →L[ℂ] HalfLine) (j : ℕ) :
    WithLp 2 (cyclicSubspace X j × cyclicSubspace X j) →L[ℂ] DoubledHalfLine :=
  LinearMap.mkContinuous
    { toFun := fun p => WithLp.toLp 2 ((p.fst : HalfLine), (p.snd : HalfLine))
      map_add' := fun p q => by apply WithLp.ofLp_injective 2; rfl
      map_smul' := fun c p => by apply WithLp.ofLp_injective 2; rfl }
    1
    (fun p => by
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 ((p.fst : HalfLine), (p.snd : HalfLine))‖ ^ 2 = ‖p‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        rfl
      nlinarith [norm_nonneg (WithLp.toLp 2 ((p.fst : HalfLine), (p.snd : HalfLine))), norm_nonneg p])

lemma embedDoubledCyclic_norm (X : HalfLine →L[ℂ] HalfLine) (j : ℕ)
    (p : WithLp 2 (cyclicSubspace X j × cyclicSubspace X j)) :
    ‖embedDoubledCyclic X j p‖ = ‖p‖ := by
  have hsq : ‖embedDoubledCyclic X j p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    rfl
  nlinarith [norm_nonneg (embedDoubledCyclic X j p), norm_nonneg p]

/-- Exact all-time Schrödinger time-evolution orbit `ψ_j(t) = e^{-i t H}(e_j, 0)` in `DoubledHalfLine`. -/
noncomputable def schrodingerOrbit {X : HalfLine →L[ℂ] HalfLine}
    (hc : IsCompactOperator X) (hsa : IsSelfAdjoint X)
    (hpos : ∀ u : HalfLine, 0 ≤ (⟪u, X u⟫_ℂ).re)
    (hinj : Function.Injective X) (hX : ‖X‖ < 1)
    (hconf : ∀ k i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, (X ^ k) (stdBasis j)⟫_ℂ = 0)
    (j : ℕ) (t : ℝ) : DoubledHalfLine :=
  let Hj := localDoubledH hc hsa hpos hinj hX hconf j
  let init : WithLp 2 (cyclicSubspace X j × cyclicSubspace X j) :=
    WithLp.toLp 2 (⟨stdBasis j, stdBasis_mem_cyclicSubspace X j⟩, 0)
  embedDoubledCyclic X j (NormedSpace.exp ℂ (((-Complex.I * (t : ℂ)) : ℂ) • Hj) init)

/--
**All-Time Unitary Dynamical Radius-Four Confinement (`PrimeHamiltonian`, Proposition 5.2):**
For ANY compact, self-adjoint, positive, injective strict contraction `X` obeying polynomial
radius-four confinement, the exact unitary orbit `ψ(t) = schrodingerOrbit ... j t` satisfies for
EVERY `t ∈ ℝ`:
1. Exact initial state `ψ(0) = (e_j, 0)`;
2. `ψ(t) ∈ (bandedHamiltonian X).domain`;
3. Exact Schrödinger equation `HasDerivAt ψ ((-i) • bandedHamiltonian X ⟨ψ t, _⟩) t`;
4. Exact unitarity `‖ψ(t)‖ = 1`;
5. **Exact all-time radius-four confinement:** for ALL `t ∈ ℝ` and ALL `i : ℕ` with `|i - j| > 4`,
   `⟪(e_i, 0), ψ(t)⟫_ℂ = 0` and `⟪(0, e_i), ψ(t)⟫_ℂ = 0`.
-/
theorem schrodingerOrbit_all_time_confinement {X : HalfLine →L[ℂ] HalfLine}
    (hc : IsCompactOperator X) (hsa : IsSelfAdjoint X)
    (hpos : ∀ u : HalfLine, 0 ≤ (⟪u, X u⟫_ℂ).re)
    (hinj : Function.Injective X) (hX : ‖X‖ < 1)
    (hconf : ∀ k i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, (X ^ k) (stdBasis j)⟫_ℂ = 0)
    (j : ℕ) :
    let ψ := schrodingerOrbit hc hsa hpos hinj hX hconf j
    let H := bandedHamiltonian X
    ψ 0 = WithLp.toLp 2 (stdBasis j, 0) ∧
      (∀ t : ℝ, ∃ ht : ψ t ∈ H.domain,
        HasDerivAt ψ ((-Complex.I) • H ⟨ψ t, ht⟩) t) ∧
      (∀ t : ℝ, ‖ψ t‖ = 1) ∧
      (∀ t : ℝ, ∀ i : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
        ⟪WithLp.toLp 2 (stdBasis i, 0), ψ t⟫_ℂ = 0 ∧
        ⟪WithLp.toLp 2 (0, stdBasis i), ψ t⟫_ℂ = 0) := by
  intro ψ H
  let Hj := localDoubledH hc hsa hpos hinj hX hconf j
  let init : WithLp 2 (cyclicSubspace X j × cyclicSubspace X j) :=
    WithLp.toLp 2 (⟨stdBasis j, stdBasis_mem_cyclicSubspace X j⟩, 0)
  let φ : ℝ → WithLp 2 (cyclicSubspace X j × cyclicSubspace X j) :=
    fun t => NormedSpace.exp ℂ (((-Complex.I * (t : ℂ)) : ℂ) • Hj) init
  have hψ_eq : ψ = fun t => embedDoubledCyclic X j (φ t) := rfl
  -- Step 1: `Hj` is symmetric on `K_j ⊕₂ K_j`.
  have hHj_symm : ∀ p q : WithLp 2 (cyclicSubspace X j × cyclicSubspace X j),
      ⟪Hj p, q⟫_ℂ = ⟪p, Hj q⟫_ℂ := by
    intro p q
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    have h1 := localBlockA_isSelfAdjoint hc hsa hpos hinj hX hconf j p.snd q.fst
    have h2 := localBlockA_isSelfAdjoint hc hsa hpos hinj hX hconf j p.fst q.snd
    change ⟪localBlockA hc hsa hpos hinj hX hconf j p.snd, q.fst⟫_ℂ +
      ⟪localBlockA hc hsa hpos hinj hX hconf j p.fst, q.snd⟫_ℂ =
      ⟪p.fst, localBlockA hc hsa hpos hinj hX hconf j q.snd⟫_ℂ +
      ⟪p.snd, localBlockA hc hsa hpos hinj hX hconf j q.fst⟫_ℂ
    rw [h1, h2, add_comm]
  -- Step 2: Intertwining `bandedBoundedInv X (embed (Hj p)) = embed p`, hence `embed p ∈ Dom H` and `H (embed p) = embed (Hj p)`.
  have hR_intertwine : ∀ p : WithLp 2 (cyclicSubspace X j × cyclicSubspace X j),
      bandedBoundedInv X (embedDoubledCyclic X j (Hj p)) = embedDoubledCyclic X j p := by
    intro p
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact localBlockA_right_inv hc hsa hpos hinj hX hconf j p.fst
    · exact localBlockA_right_inv hc hsa hpos hinj hX hconf j p.snd
  have hg := bandedHamiltonian_inverseGraph hc hsa hpos hinj hX
  have hH_on_embed : ∀ p : WithLp 2 (cyclicSubspace X j × cyclicSubspace X j),
      ∃ hp : embedDoubledCyclic X j p ∈ H.domain,
        H ⟨embedDoubledCyclic X j p, hp⟩ = embedDoubledCyclic X j (Hj p) := by
    intro p
    obtain ⟨x, hx_eq, hx_H⟩ := hg.right (embedDoubledCyclic X j (Hj p))
    have hval : (x : DoubledHalfLine) = embedDoubledCyclic X j p := by
      rw [hx_eq, hR_intertwine p]
    have hp : embedDoubledCyclic X j p ∈ H.domain := hval ▸ x.2
    refine ⟨hp, ?_⟩
    have hsub : (⟨embedDoubledCyclic X j p, hp⟩ : H.domain) = x := Subtype.ext hval.symm
    rw [hsub, hx_H]
  -- Step 3: Derivative of `φ t = exp((-I * t) • Hj) init`.
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ((-Complex.I) • Hj (φ t)) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ => (s : ℂ) • ((-Complex.I) • Hj))
        ((-Complex.I) • Hj) t := by
      have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      simpa using hid.smul_const ((-Complex.I) • Hj)
    have hcomm : Commute ((t : ℂ) • ((-Complex.I) • Hj)) ((-Complex.I) • Hj) := by
      change ((t : ℂ) • ((-Complex.I) • Hj)) * ((-Complex.I) • Hj) =
        ((-Complex.I) • Hj) * ((t : ℂ) • ((-Complex.I) • Hj))
      rw [smul_mul_assoc, mul_smul_comm]
    have hexp_op : HasDerivAt (fun s : ℝ => NormedSpace.exp ℂ ((s : ℂ) • ((-Complex.I) • Hj)))
        (((-Complex.I) • Hj) * NormedSpace.exp ℂ ((t : ℂ) • ((-Complex.I) • Hj))) t := by
      have h1 := HasDerivAt.exp_of_commute (𝕜 := ℂ) hline hcomm
      simpa [mul_comm] using h1
    have hcongr : (fun s : ℝ => NormedSpace.exp ℂ (((-Complex.I * (s : ℂ)) : ℂ) • Hj)) =
        (fun s : ℝ => NormedSpace.exp ℂ ((s : ℂ) • ((-Complex.I) • Hj))) := by
      funext s
      congr 1
      rw [smul_smul, mul_comm]
    rw [← hcongr] at hexp_op
    have heval := (ContinuousLinearMap.apply ℂ _ init).hasFDerivAt.comp_hasDerivAt t hexp_op
    simpa [φ, ContinuousLinearMap.apply_apply] using heval
  -- Step 4: Unitarity via `d/dt ‖φ t‖² = 0`.
  have hnorm_const : ∀ t : ℝ, ‖φ t‖ = 1 := by
    have hsq_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ‖φ s‖ ^ 2) 0 t := by
      intro t
      have hinner_d := (hφ_deriv t).inner ℂ (hφ_deriv t)
      have hre_d : HasDerivAt (fun s : ℝ => (⟪φ s, φ s⟫_ℂ).re)
          ((⟪(-Complex.I) • Hj (φ t), φ t⟫_ℂ + ⟪φ t, (-Complex.I) • Hj (φ t)⟫_ℂ).re) t :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hinner_d
      have hzero_val : (⟪(-Complex.I) • Hj (φ t), φ t⟫_ℂ + ⟪φ t, (-Complex.I) • Hj (φ t)⟫_ℂ).re = 0 := by
        rw [inner_smul_left, inner_smul_right, hHj_symm (φ t) (φ t)]
        simp [Complex.conj_I, Complex.add_re]
      rw [hzero_val] at hre_d
      refine hre_d.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) (φ s)).symm
    have hconst := is_const_of_deriv_eq_zero (fun t => (hsq_deriv t).differentiableAt)
      (fun t => (hsq_deriv t).deriv)
    intro t
    have h0 : ‖φ t‖ ^ 2 = ‖φ 0‖ ^ 2 := hconst t 0
    have hinit : ‖φ 0‖ = 1 := by
      simp only [φ, Complex.ofReal_zero, mul_zero, zero_smul, NormedSpace.exp_zero,
        ContinuousLinearMap.one_apply]
      have hsq : ‖init‖ ^ 2 = 1 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        have hstd : ‖stdBasis j‖ = 1 := by unfold stdBasis; simp [lp.norm_single]
        change ‖(⟨stdBasis j, stdBasis_mem_cyclicSubspace X j⟩ : cyclicSubspace X j)‖ ^ 2 +
          ‖(0 : cyclicSubspace X j)‖ ^ 2 = 1
        simp [hstd]
      nlinarith [norm_nonneg init]
    rw [hinit, one_pow] at h0
    nlinarith [norm_nonneg (φ t)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [ψ, schrodingerOrbit, embedDoubledCyclic]
  · intro t
    obtain ⟨ht, hHt⟩ := hH_on_embed (φ t)
    refine ⟨ht, ?_⟩
    have hd := (embedDoubledCyclic X j).hasFDerivAt.comp_hasDerivAt t (hφ_deriv t)
    rw [map_smul] at hd
    rw [hHt]
    exact hd
  · intro t
    rw [hψ_eq, embedDoubledCyclic_norm, hnorm_const t]
  · intro t i hij
    have hfst : ((φ t).fst : HalfLine) ∈ windowSubspace j :=
      cyclicSubspace_le_windowSubspace hconf j (φ t).fst.2
    have hsnd : ((φ t).snd : HalfLine) ∈ windowSubspace j :=
      cyclicSubspace_le_windowSubspace hconf j (φ t).snd.2
    constructor
    · rw [WithLp.prod_inner_apply]
      change ⟪stdBasis i, ((φ t).fst : HalfLine)⟫_ℂ + ⟪(0 : HalfLine), ((φ t).snd : HalfLine)⟫_ℂ = 0
      rw [inner_zero_left, add_zero]
      exact (mem_windowSubspace_iff j _).mp hfst i hij
    · rw [WithLp.prod_inner_apply]
      change ⟪(0 : HalfLine), ((φ t).fst : HalfLine)⟫_ℂ + ⟪stdBasis i, ((φ t).snd : HalfLine)⟫_ℂ = 0
      rw [inner_zero_left, zero_add]
      exact (mem_windowSubspace_iff j _).mp hsnd i hij

end AllTimeSchrodingerEvolution

#print axioms windowSubspace_finrank_le_nine
#print axioms mem_windowSubspace_iff
#print axioms cyclicSubspace_le_windowSubspace
#print axioms cyclicSubspace_finrank_le_nine
#print axioms bandedK0_radius_four_confinement
#print axioms opSqrt_mapsTo_of_reducing
#print axioms bandedQ_radius_four_confinement
#print axioms schrodingerOrbit_all_time_confinement

end PrimeHamiltonian.DynamicalConfinement
