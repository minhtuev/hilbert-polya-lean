import PrimeHamiltonian.ConcreteBandedOperator
import HilbertPolya.DirectSpectrum.Shifts
import HilbertPolya.DirectSpectrum.SignedTheorem
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Tactic

/-!
# Unbounded Chiral Banded Hamiltonian, Compact Resolvent & Chiral Symmetry (`PrimeHamiltonian`, Thm. 1.1 & §5)

This module upgrades `PrimeHamiltonian.ConcreteBandedOperator` from bounded operator algebra to
the full unbounded self-adjoint operator theory of `bandedHamiltonian X = (bandedBoundedInv X)⁻¹`
on `DoubledHalfLine := WithLp 2 (HalfLine × HalfLine)`:

1. **Compactness Bridge (`isCompactOperator_of_mem_closure_finiteRank`):**
   Every operator in the operator-norm closure of continuous finite-rank operators
   (`closure {F | IsFiniteRankCLM F}`) is a compact operator (`IsCompactOperator`).
2. **Unbounded Chiral Hamiltonian Package (`bandedHamiltonian_full_package`):**
   For ANY compact, self-adjoint, positive, injective strict contraction `X : HalfLine →L[ℂ] HalfLine`
   (`‖X‖ < 1`), we prove unconditionally:
   - `bandedK0 X`, `bandedK X`, `bandedQ X`, and `bandedBoundedInv X` are all compact,
     self-adjoint, and injective (`ker = ⊥`);
   - `bandedHamiltonian X` is densely defined with exact domain
     `LinearMap.range (bandedBoundedInv X)`, self-adjoint (`IsSelfAdjoint`), and satisfies the
     exact two-sided inverse graph `InverseGraph (bandedHamiltonian X) (bandedBoundedInv X)`;
   - Exact two-sided resolvent pair `Paired (bandedHamiltonian X) (bandedK X)` on `Dom H²`
     (`(H² + 1/4 I) K = I` on all of `DoubledHalfLine` and `K (H² + 1/4 I) = I` on `Dom H²`);
   - Pure-point real discrete spectrum with dense eigenvector span, finite-dimensional eigenspaces,
     and compact two-sided shifted resolvents `(H - z I)⁻¹` at every `z` off the point spectrum
     (in particular at `z = i`);
   - **Exact Chiral Spectral Symmetry (`bandedHamiltonian_chiral_symmetry`):**
     `chiralGamma` preserves `H.domain`, anticommutes with `H` on `H.domain`, and induces a linear
     isomorphism `ker (H - z I) ≃ₗ[ℂ] ker (H + z I)`, proving `Point H z ↔ Point H (-z)` and
     equal geometric multiplicities at `±z`.
3. **Eliminating Zero and `I/2` Counterexamples (`InjectiveCompactBandedStageSequence`):**
   Extends `BandedStageSequence` with a uniform decaying column-norm envelope `columnBound j → 0`
   (which proves `IsCompactOperator (assembledSeed S)` via `bandwidth_four_compact_of_column_decay`)
   and injectivity of `assembledSeed S`, ruling out both the `0` and `I/2` degenerate witnesses and
   yielding the full unbounded self-adjoint chiral package for `bandedHamiltonian (assembledSeed S)`.
   Instantiated concretely by `failSafeInjectiveCompactSequence` from the RvM reference diagonal
   (and by a non-diagonal rotated brickwork witness in `PrimeHamiltonian.BandedPrimeRealization`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology
open scoped BigOperators InnerProductSpace ENNReal
open PrimeHamiltonian.LimitOperator
open PrimeHamiltonian.BandedAssembly
open PrimeHamiltonian.ConcreteBandedOperator
open ModularEndpoint.EssentialWall
open HilbertPolya.DirectSpectrum.Raw

namespace PrimeHamiltonian.UnboundedChiralHamiltonian

section CompactnessBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Every continuous finite-rank linear map `F : E →L[ℂ] E` is a compact operator. -/
theorem isCompactOperator_of_isFiniteRankCLM {F : E →L[ℂ] E} (hF : IsFiniteRankCLM F) :
    IsCompactOperator F := by
  let : FiniteDimensional ℂ (LinearMap.range F.toLinearMap) := hF
  let : ProperSpace (LinearMap.range F.toLinearMap) := FiniteDimensional.proper ℂ _
  let Fcod : E →L[ℂ] LinearMap.range F.toLinearMap :=
    F.codRestrict (LinearMap.range F.toLinearMap) (fun x => ⟨x, rfl⟩)
  let emb : LinearMap.range F.toLinearMap →L[ℂ] E := (LinearMap.range F.toLinearMap).subtypeL
  have hcomp : emb.comp Fcod = F := by
    ext x
    rfl
  rw [← hcomp]
  have hcod : IsCompactOperator Fcod := by
    refine ⟨Metric.closedBall (0 : LinearMap.range F.toLinearMap) ‖Fcod‖,
      isCompact_closedBall _ _, ?_⟩
    refine Filter.mem_of_superset
      (Metric.closedBall_mem_nhds (0 : E) (by norm_num : (0 : ℝ) < 1)) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    calc
      ‖Fcod x‖ ≤ ‖Fcod‖ * ‖x‖ := Fcod.le_opNorm x
      _ ≤ ‖Fcod‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg Fcod)
      _ = ‖Fcod‖ := mul_one _
  exact hcod.clm_comp emb

/-- Every operator in the operator-norm closure of continuous finite-rank operators is compact. -/
theorem isCompactOperator_of_mem_closure_finiteRank [CompleteSpace E] {T : E →L[ℂ] E}
    (hT : T ∈ closure {F : E →L[ℂ] E | IsFiniteRankCLM F}) :
    IsCompactOperator T := by
  have hsub : {F : E →L[ℂ] E | IsFiniteRankCLM F} ⊆ {K : E →L[ℂ] E | IsCompactOperator K} :=
    fun _ hF => isCompactOperator_of_isFiniteRankCLM hF
  exact closure_minimal hsub isClosed_setOfPred_isCompactOperator hT

end CompactnessBridge

section GenericChiralUnbounded

private theorem isPositive_of_sa_and_re {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {X : E →L[ℂ] E}
    (hsa : IsSelfAdjoint X) (hpos : ∀ u : E, 0 ≤ (⟪u, X u⟫_ℂ).re) :
    X.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro u
  have hsym : ⟪X u, u⟫_ℂ = ⟪u, X u⟫_ℂ := hsa.isSymmetric u u
  have him : (⟪X u, u⟫_ℂ).im = 0 := by
    have hc : (starRingEnd ℂ) ⟪X u, u⟫_ℂ = ⟪X u, u⟫_ℂ := by
      rw [inner_conj_symm]
      exact hsym.symm
    exact Complex.conj_eq_iff_im.mp hc
  exact ⟨by apply Complex.ext <;> simp [him], by rw [hsym]; exact hpos u⟩

private theorem ratio_props {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {X : E →L[ℂ] E} (hp : X.IsPositive) (hb : ‖X‖ < 1) :
    let Z := X.comp (Ring.inverse (1 - X))
    0 ≤ Z ∧ (1 - X) * Z = X ∧ Z * (1 - X) = X := by
  have hu : IsUnit (1 - X) := (Units.oneSub (R := E →L[ℂ] E) X hb).isUnit
  have hx : 0 ≤ X := ContinuousLinearMap.nonneg_iff_isPositive.mpr hp
  have hd : 0 ≤ 1 - X := sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg X hx).mp hb.le)
  have hr : 0 ≤ Ring.inverse (1 - X) := (CFC.ringInverse_nonneg_iff_nonneg_of_isUnit hu).mpr hd
  have he : (1 - X) * X = X * (1 - X) := by rw [sub_mul, one_mul, mul_sub, mul_one]
  have h1 : (1 - X) * (X * Ring.inverse (1 - X)) = X := by
    rw [← mul_assoc, he, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
  have h2 : (X * Ring.inverse (1 - X)) * (1 - X) = X := by
    rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
  have hcomm : Commute X (Ring.inverse (1 - X)) := by
    change X * Ring.inverse (1 - X) = Ring.inverse (1 - X) * X
    apply hu.mul_left_cancel
    change (1 - X) * (X * Ring.inverse (1 - X)) = (1 - X) * (Ring.inverse (1 - X) * X)
    rw [h1, ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]
  exact ⟨Commute.mul_nonneg hx hr hcomm, h1, h2⟩

private theorem denom_selfAdjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {X : E →L[ℂ] E} (hx : IsSelfAdjoint X) (a : ℝ) :
    IsSelfAdjoint (1 - (a : ℂ) • X) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro v w
  change ⟪v - (a : ℂ) • X v, w⟫_ℂ = ⟪v, w - (a : ℂ) • X w⟫_ℂ
  have h : ⟪X v, w⟫_ℂ = ⟪v, X w⟫_ℂ := hx.isSymmetric v w
  rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, h]

private theorem doubleOp_compact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →L[ℂ] E} (hc : IsCompactOperator T) :
    IsCompactOperator (HilbertPolya.PrimeJacobi.doubleOp T) := by
  obtain ⟨K, hK, hi⟩ := hc.image_closedBall_subset_compact 1
  have ht : Continuous (fun p : E × E => WithLp.toLp 2 p) := by fun_prop
  refine ⟨_, (hK.prod hK).image ht, ?_⟩
  refine Filter.mem_of_superset
    (Metric.closedBall_mem_nhds (0 : WithLp 2 (E × E)) (by norm_num : (0 : ℝ) < 1)) ?_
  intro p hp
  have h : ‖p‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hp
  have hfst : p.fst ∈ Metric.closedBall (0 : E) 1 := by
    simpa [Metric.mem_closedBall] using (WithLp.norm_fst_le (α := E) p).trans h
  have hsnd : p.snd ∈ Metric.closedBall (0 : E) 1 := by
    simpa [Metric.mem_closedBall] using (WithLp.norm_snd_le (α := E) p).trans h
  exact ⟨(T p.fst, T p.snd), ⟨hi ⟨p.fst, hfst, rfl⟩, hi ⟨p.snd, hsnd, rfl⟩⟩, rfl⟩

private theorem doubleOp_selfAdjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {T : E →L[ℂ] E} (hs : IsSelfAdjoint T) :
    IsSelfAdjoint (HilbertPolya.PrimeJacobi.doubleOp T) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro p q
  change ⟪HilbertPolya.PrimeJacobi.doubleOp T p, q⟫_ℂ = ⟪p, HilbertPolya.PrimeJacobi.doubleOp T q⟫_ℂ
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪T p.fst, q.fst⟫_ℂ + ⟪T p.snd, q.snd⟫_ℂ =
    ⟪p.fst, T q.fst⟫_ℂ + ⟪p.snd, T q.snd⟫_ℂ
  exact congrArg₂ (· + ·) (hs.isSymmetric p.fst q.fst) (hs.isSymmetric p.snd q.snd)

private theorem doubleOp_injective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →L[ℂ] E} (hi : Function.Injective T) :
    Function.Injective (HilbertPolya.PrimeJacobi.doubleOp T) := by
  intro x y he
  have hh := congrArg (WithLp.ofLp (p := 2)) he
  rw [HilbertPolya.PrimeJacobi.doubleOp_apply, HilbertPolya.PrimeJacobi.doubleOp_apply] at hh
  exact WithLp.ofLp_injective 2 (Prod.ext (hi (congrArg Prod.fst hh)) (hi (congrArg Prod.snd hh)))

/-- Compactness, self-adjointness, and injectivity of `bandedK0 X`. -/
theorem bandedK0_properties {X : HalfLine →L[ℂ] HalfLine}
    (hc : IsCompactOperator X) (hsa : IsSelfAdjoint X)
    (hinj : Function.Injective X) (hX : ‖X‖ < 1) :
    IsCompactOperator (bandedK0 X) ∧ IsSelfAdjoint (bandedK0 X) ∧
      Function.Injective (bandedK0 X) := by
  have h34_norm : ‖(3 / 4 : ℂ) • X‖ < 1 := by
    rw [norm_smul]
    have hc34 : ‖(3 / 4 : ℂ)‖ = (3 / 4 : ℝ) := by norm_num
    rw [hc34]
    linarith [norm_nonneg X]
  let D : HalfLine →L[ℂ] HalfLine := 1 - (3 / 4 : ℂ) • X
  have hu : IsUnit D := (Units.oneSub (R := HalfLine →L[ℂ] HalfLine) ((3 / 4 : ℂ) • X) h34_norm).isUnit
  have hcommX : D * X = X * D := by
    dsimp only [D]
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  have hdl : D * bandedK0 X = X := by
    change D * (X * Ring.inverse D) = X
    rw [← mul_assoc, hcommX, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
  have hdr : bandedK0 X * D = X := by
    change (X * Ring.inverse D) * D = X
    rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
  have hDsa : IsSelfAdjoint D := by
    simpa [D] using denom_selfAdjoint hsa (3 / 4 : ℝ)
  have hK0_sa : IsSelfAdjoint (bandedK0 X) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    apply hu.mul_left_cancel
    have he : (ContinuousLinearMap.adjoint D).comp (ContinuousLinearMap.adjoint (bandedK0 X)) =
        ContinuousLinearMap.adjoint X :=
      (ContinuousLinearMap.adjoint_comp (bandedK0 X) D).symm.trans
        (congrArg (fun L : HalfLine →L[ℂ] HalfLine => ContinuousLinearMap.adjoint L) hdr)
    rw [hDsa.adjoint_eq, hsa.adjoint_eq] at he
    exact he.trans hdl.symm
  have hK0_inj : Function.Injective (bandedK0 X) := by
    intro u v huv
    have h1 : D (bandedK0 X u) = X u := congrArg (fun L : HalfLine →L[ℂ] HalfLine => L u) hdl
    have h2 : D (bandedK0 X v) = X v := congrArg (fun L : HalfLine →L[ℂ] HalfLine => L v) hdl
    exact hinj (h1.symm.trans ((congrArg D huv).trans h2))
  exact ⟨hc.comp_clm (Ring.inverse D), hK0_sa, hK0_inj⟩

/-- Compactness, self-adjointness, and trivial kernel of `bandedK X`. -/
theorem bandedK_properties {X : HalfLine →L[ℂ] HalfLine}
    (hc : IsCompactOperator X) (hsa : IsSelfAdjoint X)
    (hinj : Function.Injective X) (hX : ‖X‖ < 1) :
    IsCompactOperator (bandedK X) ∧ IsSelfAdjoint (bandedK X) ∧
      LinearMap.ker (bandedK X : DoubledHalfLine →ₗ[ℂ] DoubledHalfLine) = ⊥ := by
  obtain ⟨hc0, hsa0, hinj0⟩ := bandedK0_properties hc hsa hinj hX
  exact ⟨doubleOp_compact hc0, doubleOp_selfAdjoint hsa0,
    LinearMap.ker_eq_bot.mpr (doubleOp_injective hinj0)⟩

/-- Generic positive operator square-root properties (`Q ≥ 0`, `Q * Q = Z`). -/
theorem generic_opSqrt_props {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (Z : E →L[ℂ] E) (hZ : 0 ≤ Z) :
    (HilbertPolya.PrimeJacobi.opSqrt Z).IsPositive ∧
      HilbertPolya.PrimeJacobi.opSqrt Z * HilbertPolya.PrimeJacobi.opSqrt Z = Z :=
  ⟨ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg Z),
   CFC.sqrt_mul_sqrt_self Z hZ⟩

/-- Generic positive operator square-root uniqueness (`S ≥ 0`, `S * S = Z → opSqrt Z = S`). -/
theorem generic_opSqrt_unique {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {Z S : E →L[ℂ] E} (hS_sq : S * S = Z) (hS_pos : S.IsPositive) :
    HilbertPolya.PrimeJacobi.opSqrt Z = S := by
  unfold HilbertPolya.PrimeJacobi.opSqrt
  exact (CFC.sqrt_unique hS_sq (ContinuousLinearMap.nonneg_iff_isPositive.mpr hS_pos)).symm

/-- Nonnegativity of `X (1 - X)⁻¹` for a self-adjoint positive strict contraction `X`. -/
theorem bandedRatio_nonneg {X : HalfLine →L[ℂ] HalfLine}
    (hsa : IsSelfAdjoint X) (hpos : ∀ u : HalfLine, 0 ≤ (⟪u, X u⟫_ℂ).re) (hX : ‖X‖ < 1) :
    0 ≤ X.comp (Ring.inverse (1 - X)) :=
  (ratio_props (isPositive_of_sa_and_re hsa hpos) hX).1

/-- Compactness, self-adjointness, positivity, and injectivity of `bandedQ X = √(X (1 - X)⁻¹)`. -/
theorem bandedQ_properties {X : HalfLine →L[ℂ] HalfLine}
    (hc : IsCompactOperator X) (hsa : IsSelfAdjoint X)
    (hpos : ∀ u : HalfLine, 0 ≤ (⟪u, X u⟫_ℂ).re)
    (hinj : Function.Injective X) (hX : ‖X‖ < 1) :
    IsCompactOperator (bandedQ X) ∧ IsSelfAdjoint (bandedQ X) ∧
      (bandedQ X).IsPositive ∧ Function.Injective (bandedQ X) ∧
      bandedQ X * bandedQ X = X.comp (Ring.inverse (1 - X)) := by
  have hp : X.IsPositive := isPositive_of_sa_and_re hsa hpos
  obtain ⟨hZ_nn, hZ_l, _⟩ := ratio_props hp hX
  let Z : HalfLine →L[ℂ] HalfLine := X.comp (Ring.inverse (1 - X))
  obtain ⟨hQ_pos, hQ_sq⟩ := generic_opSqrt_props Z hZ_nn
  have hQ_sq' : bandedQ X * bandedQ X = Z := hQ_sq
  have hQ_sa : IsSelfAdjoint (bandedQ X) := hQ_pos.isSelfAdjoint
  have hZ_comp : IsCompactOperator Z := hc.comp_clm (Ring.inverse (1 - X))
  have hZ_inj : Function.Injective Z := by
    intro u v huv
    have h1 : (1 - X) (Z u) = X u := congrArg (fun L : HalfLine →L[ℂ] HalfLine => L u) hZ_l
    have h2 : (1 - X) (Z v) = X v := congrArg (fun L : HalfLine →L[ℂ] HalfLine => L v) hZ_l
    exact hinj (h1.symm.trans ((congrArg (fun w : HalfLine => (1 - X) w) huv).trans h2))
  have hQ_comp : IsCompactOperator (bandedQ X) := by
    apply (HilbertPolya.formResolvent_isCompactOperator_iff (bandedQ X)).mp
    rw [HilbertPolya.formResolvent, ← ContinuousLinearMap.star_eq_adjoint, hQ_sa.star_eq]
    change IsCompactOperator (bandedQ X * bandedQ X)
    rw [hQ_sq']
    exact hZ_comp
  have hQ_inj : Function.Injective (bandedQ X) := by
    intro u v huv
    apply hZ_inj
    have h1 : (bandedQ X * bandedQ X) u = (bandedQ X * bandedQ X) v := congrArg (bandedQ X) huv
    rwa [hQ_sq'] at h1
  exact ⟨hQ_comp, hQ_sa, hQ_pos, hQ_inj, hQ_sq'⟩

/-- Compactness, self-adjointness, and trivial kernel of `bandedBoundedInv X = [[0, Q], [Q, 0]]`. -/
theorem bandedBoundedInv_properties {X : HalfLine →L[ℂ] HalfLine}
    (hc : IsCompactOperator X) (hsa : IsSelfAdjoint X)
    (hpos : ∀ u : HalfLine, 0 ≤ (⟪u, X u⟫_ℂ).re)
    (hinj : Function.Injective X) (hX : ‖X‖ < 1) :
    IsCompactOperator (bandedBoundedInv X) ∧ IsSelfAdjoint (bandedBoundedInv X) ∧
      LinearMap.ker (bandedBoundedInv X : DoubledHalfLine →ₗ[ℂ] DoubledHalfLine) = ⊥ := by
  obtain ⟨hcQ, hsaQ, _, hinjQ, _⟩ := bandedQ_properties hc hsa hpos hinj hX
  have hR_sa : IsSelfAdjoint (bandedBoundedInv X) := HilbertPolya.PrimeJacobi.swapOp_isSelfAdjoint hsaQ
  have hR_sq : (bandedBoundedInv X).comp (bandedBoundedInv X) =
      HilbertPolya.PrimeJacobi.doubleOp (bandedQ X * bandedQ X) :=
    HilbertPolya.PrimeJacobi.swapOp_comp_swapOp (bandedQ X)
  have hR_comp : IsCompactOperator (bandedBoundedInv X) := by
    apply (HilbertPolya.formResolvent_isCompactOperator_iff (bandedBoundedInv X)).mp
    rw [HilbertPolya.formResolvent, ← ContinuousLinearMap.star_eq_adjoint, hR_sa.star_eq, hR_sq]
    exact doubleOp_compact (hcQ.comp_clm (bandedQ X))
  have hR_inj : Function.Injective (bandedBoundedInv X) := by
    intro x y hxy
    have hsq_inj : Function.Injective ((bandedBoundedInv X).comp (bandedBoundedInv X)) := by
      rw [hR_sq]
      exact doubleOp_injective (hinjQ.comp hinjQ)
    exact hsq_inj (congrArg (bandedBoundedInv X) hxy)
  exact ⟨hR_comp, hR_sa, LinearMap.ker_eq_bot.mpr hR_inj⟩

/-- Exact two-sided bounded identities `(1 + (1/4) R²) K = R²` and `K (1 + (1/4) R²) = R²`. -/
theorem bandedK_R_sq_two_sided {X : HalfLine →L[ℂ] HalfLine}
    (hsa : IsSelfAdjoint X) (hpos : ∀ u : HalfLine, 0 ≤ (⟪u, X u⟫_ℂ).re) (hX : ‖X‖ < 1) :
    (1 + ((1 / 4 : ℝ) : ℂ) • ((bandedBoundedInv X).comp (bandedBoundedInv X))).comp (bandedK X) =
      (bandedBoundedInv X).comp (bandedBoundedInv X) ∧
    (bandedK X).comp (1 + ((1 / 4 : ℝ) : ℂ) • ((bandedBoundedInv X).comp (bandedBoundedInv X))) =
      (bandedBoundedInv X).comp (bandedBoundedInv X) := by
  have hright : (bandedK X).comp (1 + ((1 / 4 : ℝ) : ℂ) • ((bandedBoundedInv X).comp (bandedBoundedInv X))) =
      (bandedBoundedInv X).comp (bandedBoundedInv X) := by
    simpa [ContinuousLinearMap.mul_def] using bandedK_mul_one_add_quarter_R_sq X hsa hpos hX
  -- Deduce the left product by taking adjoints (all operators are self-adjoint) or directly:
  have hR_sa : IsSelfAdjoint (bandedBoundedInv X) := bandedBoundedInv_isSelfAdjoint X
  have hRsq_sa : IsSelfAdjoint ((bandedBoundedInv X).comp (bandedBoundedInv X)) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    have hsym : ∀ a b : DoubledHalfLine,
        ⟪bandedBoundedInv X a, b⟫_ℂ = ⟪a, bandedBoundedInv X b⟫_ℂ :=
      fun a b => hR_sa.isSymmetric a b
    change ⟪bandedBoundedInv X (bandedBoundedInv X u), v⟫_ℂ =
      ⟪u, bandedBoundedInv X (bandedBoundedInv X v)⟫_ℂ
    rw [hsym, hsym]
  have h34_norm : ‖(3 / 4 : ℂ) • X‖ < 1 := by
    rw [norm_smul]
    have hc34 : ‖(3 / 4 : ℂ)‖ = (3 / 4 : ℝ) := by norm_num
    rw [hc34]
    linarith [norm_nonneg X]
  let D : HalfLine →L[ℂ] HalfLine := 1 - (3 / 4 : ℂ) • X
  have hu : IsUnit D := (Units.oneSub (R := HalfLine →L[ℂ] HalfLine) ((3 / 4 : ℂ) • X) h34_norm).isUnit
  have hcommX : D * X = X * D := by
    dsimp only [D]
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  have hdl : D * bandedK0 X = X := by
    change D * (X * Ring.inverse D) = X
    rw [← mul_assoc, hcommX, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
  have hdr : bandedK0 X * D = X := by
    change (X * Ring.inverse D) * D = X
    rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
  have hK0_sa : IsSelfAdjoint (bandedK0 X) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    apply hu.mul_left_cancel
    have hDsa : IsSelfAdjoint D := by simpa [D] using denom_selfAdjoint hsa (3 / 4 : ℝ)
    have he : (ContinuousLinearMap.adjoint D).comp (ContinuousLinearMap.adjoint (bandedK0 X)) =
        ContinuousLinearMap.adjoint X :=
      (ContinuousLinearMap.adjoint_comp (bandedK0 X) D).symm.trans
        (congrArg (fun L : HalfLine →L[ℂ] HalfLine => ContinuousLinearMap.adjoint L) hdr)
    rw [hDsa.adjoint_eq, hsa.adjoint_eq] at he
    exact he.trans hdl.symm
  have hK_sa : IsSelfAdjoint (bandedK X) := doubleOp_selfAdjoint hK0_sa
  have hfac_sa : IsSelfAdjoint (1 + ((1 / 4 : ℝ) : ℂ) • ((bandedBoundedInv X).comp (bandedBoundedInv X))) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    have hsym : ⟪((bandedBoundedInv X).comp (bandedBoundedInv X)) u, v⟫_ℂ =
        ⟪u, ((bandedBoundedInv X).comp (bandedBoundedInv X)) v⟫_ℂ := hRsq_sa.isSymmetric u v
    change ⟪u + ((1 / 4 : ℝ) : ℂ) • ((bandedBoundedInv X).comp (bandedBoundedInv X)) u, v⟫_ℂ =
      ⟪u, v + ((1 / 4 : ℝ) : ℂ) • ((bandedBoundedInv X).comp (bandedBoundedInv X)) v⟫_ℂ
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hsym]
  have hleft : (1 + ((1 / 4 : ℝ) : ℂ) • ((bandedBoundedInv X).comp (bandedBoundedInv X))).comp (bandedK X) =
      (bandedBoundedInv X).comp (bandedBoundedInv X) := by
    have hadj := congrArg (fun L : DoubledHalfLine →L[ℂ] DoubledHalfLine => ContinuousLinearMap.adjoint L) hright
    rw [ContinuousLinearMap.adjoint_comp, hfac_sa.adjoint_eq, hK_sa.adjoint_eq, hRsq_sa.adjoint_eq] at hadj
    exact hadj
  exact ⟨hleft, hright⟩

/-- Exact inverse graph `InverseGraph (bandedHamiltonian X) (bandedBoundedInv X)`. -/
theorem bandedHamiltonian_inverseGraph {X : HalfLine →L[ℂ] HalfLine}
    (hc : IsCompactOperator X) (hsa : IsSelfAdjoint X)
    (hpos : ∀ u : HalfLine, 0 ≤ (⟪u, X u⟫_ℂ).re)
    (hinj : Function.Injective X) (hX : ‖X‖ < 1) :
    InverseGraph (bandedHamiltonian X) (bandedBoundedInv X) := by
  have hker := (bandedBoundedInv_properties hc hsa hpos hinj hX).2.2
  refine ⟨?_, ?_⟩
  · intro y
    have hy : bandedBoundedInv X y ∈ (bandedHamiltonian X).domain := by
      rw [bandedHamiltonian, HilbertPolya.PrimeJacobi.inverse_toPMap_top_domain]
      exact ⟨y, rfl⟩
    exact ⟨⟨bandedBoundedInv X y, hy⟩, rfl, HilbertPolya.PrimeJacobi.inverse_toPMap_top_apply hker y⟩
  · intro x
    have hx : (x : DoubledHalfLine) ∈ LinearMap.range (bandedBoundedInv X : DoubledHalfLine →ₗ[ℂ] DoubledHalfLine) := by
      rw [← HilbertPolya.PrimeJacobi.inverse_toPMap_top_domain]
      exact x.2
    obtain ⟨v, hv⟩ := hx
    have he : bandedHamiltonian X x = v :=
      LinearPMap.inverse_apply_eq (HilbertPolya.PrimeJacobi.toPMap_top_ker_eq_bot hker) (x := ⟨v, trivial⟩) hv
    change bandedBoundedInv X (bandedHamiltonian X x) = (x : DoubledHalfLine)
    rw [he]
    exact hv

/--
**Exact Chiral Spectral Symmetry (`PrimeHamiltonian`, §1 & §6):**
The grading involution `chiralGamma` preserves `(bandedHamiltonian X).domain`, anticommutes with
`bandedHamiltonian X` on its domain, and induces a `ℂ`-linear isomorphism between the `+z` and `-z`
eigenspaces of `bandedHamiltonian X`.
-/
theorem bandedHamiltonian_chiral_symmetry {X : HalfLine →L[ℂ] HalfLine}
    (hc : IsCompactOperator X) (hsa : IsSelfAdjoint X)
    (hpos : ∀ u : HalfLine, 0 ≤ (⟪u, X u⟫_ℂ).re)
    (hinj : Function.Injective X) (hX : ‖X‖ < 1) :
    let H := bandedHamiltonian X
    (∀ x : H.domain, ∃ hx : chiralGamma (x : DoubledHalfLine) ∈ H.domain,
      H ⟨chiralGamma (x : DoubledHalfLine), hx⟩ = -(chiralGamma (H x))) ∧
    (∀ z : ℂ, Point H z ↔ Point H (-z)) ∧
    (∀ z : ℂ,
      Module.finrank ℂ (LinearMap.ker (H.toFun - z • H.domain.subtype)) =
        Module.finrank ℂ (LinearMap.ker (H.toFun - (-z) • H.domain.subtype))) := by
  intro H
  have hg := bandedHamiltonian_inverseGraph hc hsa hpos hinj hX
  have hanti : ∀ p : DoubledHalfLine,
      chiralGamma (bandedBoundedInv X p) = -(bandedBoundedInv X (chiralGamma p)) := by
    intro p
    have h0 := congrArg (fun L : DoubledHalfLine →L[ℂ] DoubledHalfLine => L p)
      (chiralGamma_anticomm_bandedBoundedInv X)
    change chiralGamma (bandedBoundedInv X p) + bandedBoundedInv X (chiralGamma p) = 0 at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hanti_H : ∀ x : H.domain, ∃ hx : chiralGamma (x : DoubledHalfLine) ∈ H.domain,
      H ⟨chiralGamma (x : DoubledHalfLine), hx⟩ = -(chiralGamma (H x)) := by
    intro x
    obtain ⟨y, hy_eq, hy_H⟩ := hg.right (-(chiralGamma (H x)))
    have hval : (y : DoubledHalfLine) = chiralGamma (x : DoubledHalfLine) := by
      rw [hy_eq, map_neg, ← hanti (H x), ← hg.left x]
    have hx_mem : chiralGamma (x : DoubledHalfLine) ∈ H.domain := hval ▸ y.2
    refine ⟨hx_mem, ?_⟩
    have hsub : (⟨chiralGamma (x : DoubledHalfLine), hx_mem⟩ : H.domain) = y := Subtype.ext hval.symm
    rw [hsub, hy_H]
  have hpt : ∀ z : ℂ, Point H z ↔ Point H (-z) := by
    suffices hdir : ∀ z : ℂ, Point H z → Point H (-z) by
      intro z
      exact ⟨hdir z, fun h => by simpa [neg_neg] using hdir (-z) h⟩
    rintro z ⟨x, hx_ne, hx_eig⟩
    obtain ⟨hx_mem, hx_anti⟩ := hanti_H x
    refine ⟨⟨chiralGamma (x : DoubledHalfLine), hx_mem⟩, ?_, ?_⟩
    · intro h0
      have hval0 : chiralGamma (x : DoubledHalfLine) = 0 := congrArg Subtype.val h0
      have hsq := congrArg (fun L : DoubledHalfLine →L[ℂ] DoubledHalfLine => L (x : DoubledHalfLine)) chiralGamma_sq
      change chiralGamma (chiralGamma (x : DoubledHalfLine)) = (x : DoubledHalfLine) at hsq
      rw [hval0, map_zero] at hsq
      exact hx_ne (Subtype.ext hsq.symm)
    · rw [hx_anti, hx_eig, map_smul, neg_smul]
  have hfin : ∀ z : ℂ,
      Module.finrank ℂ (LinearMap.ker (H.toFun - z • H.domain.subtype)) =
        Module.finrank ℂ (LinearMap.ker (H.toFun - (-z) • H.domain.subtype)) := by
    intro z
    -- Build explicit linear equivalence via `chiralGamma` on the eigenspaces
    let A := LinearMap.ker (H.toFun - z • H.domain.subtype)
    let B := LinearMap.ker (H.toFun - (-z) • H.domain.subtype)
    have hmap : ∀ w : ℂ, ∀ v : LinearMap.ker (H.toFun - w • H.domain.subtype),
        ∃ hv : chiralGamma (v.1 : DoubledHalfLine) ∈ H.domain,
          (⟨chiralGamma (v.1 : DoubledHalfLine), hv⟩ : H.domain) ∈
            LinearMap.ker (H.toFun - (-w) • H.domain.subtype) := by
      intro w v
      obtain ⟨hv_mem, hv_anti⟩ := hanti_H v.1
      refine ⟨hv_mem, ?_⟩
      have hv_eq : H v.1 = w • (v.1 : DoubledHalfLine) := by
        have hker := v.2
        simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
          Submodule.subtype_apply, sub_eq_zero] at hker
        exact hker
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        Submodule.subtype_apply, sub_eq_zero]
      change H ⟨chiralGamma (v.1 : DoubledHalfLine), hv_mem⟩ = (-w) • chiralGamma (v.1 : DoubledHalfLine)
      rw [hv_anti, hv_eq, map_smul, neg_smul]
    let toF : A →ₗ[ℂ] B :=
      { toFun := fun v => ⟨⟨chiralGamma (v.1 : DoubledHalfLine), (hmap z v).1⟩, (hmap z v).2⟩
        map_add' := fun u v => by
          apply Subtype.ext; apply Subtype.ext
          exact map_add chiralGamma (u.1 : DoubledHalfLine) (v.1 : DoubledHalfLine)
        map_smul' := fun c v => by
          apply Subtype.ext; apply Subtype.ext
          exact map_smul chiralGamma c (v.1 : DoubledHalfLine) }
    let invF : B →ₗ[ℂ] A :=
      { toFun := fun v =>
          ⟨⟨chiralGamma (v.1 : DoubledHalfLine), (hmap (-z) v).1⟩, by
            have h2 := (hmap (-z) v).2
            rwa [neg_neg] at h2⟩
        map_add' := fun u v => by
          apply Subtype.ext; apply Subtype.ext
          exact map_add chiralGamma (u.1 : DoubledHalfLine) (v.1 : DoubledHalfLine)
        map_smul' := fun c v => by
          apply Subtype.ext; apply Subtype.ext
          exact map_smul chiralGamma c (v.1 : DoubledHalfLine) }
    let e : A ≃ₗ[ℂ] B :=
      LinearEquiv.ofLinearMap toF invF
        (by
          ext v
          change chiralGamma (chiralGamma (v.1 : DoubledHalfLine)) = (v.1 : DoubledHalfLine)
          exact congrArg (fun L : DoubledHalfLine →L[ℂ] DoubledHalfLine => L (v.1 : DoubledHalfLine)) chiralGamma_sq)
        (by
          ext v
          change chiralGamma (chiralGamma (v.1 : DoubledHalfLine)) = (v.1 : DoubledHalfLine)
          exact congrArg (fun L : DoubledHalfLine →L[ℂ] DoubledHalfLine => L (v.1 : DoubledHalfLine)) chiralGamma_sq)
    exact e.finrank_eq
  exact ⟨hanti_H, hpt, hfin⟩

/--
**Full Unbounded Chiral Banded Hamiltonian Package (`PrimeHamiltonian`, Theorem 1.1 & §5):**
For ANY compact, self-adjoint, positive, injective strict contraction `X : HalfLine →L[ℂ] HalfLine`
(`‖X‖ < 1`), proves simultaneously:
1. `IsSelfAdjoint (bandedHamiltonian X)` and dense domain `Dom H = ran (bandedBoundedInv X)`;
2. Exact two-sided inverse graph `InverseGraph (bandedHamiltonian X) (bandedBoundedInv X)` with
   `bandedBoundedInv X` compact, self-adjoint, injective;
3. Exact two-sided resolvent pair `Paired (bandedHamiltonian X) (bandedK X)` (`K = (H² + 1/4 I)⁻¹`)
   on `Dom H²`, with `bandedK X` compact, self-adjoint, injective;
4. Pure-point real discrete spectrum with dense eigenvector span, finite-dimensional eigenspaces,
   compact two-sided shifted resolvents `(H - z I)⁻¹` off the point spectrum (including at `z = i`),
   and exact chiral `±z` spectral symmetry via `chiralGamma`.
-/
theorem bandedHamiltonian_full_package {X : HalfLine →L[ℂ] HalfLine}
    (hc : IsCompactOperator X) (hsa : IsSelfAdjoint X)
    (hpos : ∀ u : HalfLine, 0 ≤ (⟪u, X u⟫_ℂ).re)
    (hinj : Function.Injective X) (hX : ‖X‖ < 1) :
    let H := bandedHamiltonian X
    let R := bandedBoundedInv X
    let K := bandedK X
    IsSelfAdjoint H ∧
      Dense (H.domain : Set DoubledHalfLine) ∧
      InverseGraph H R ∧
      IsCompactOperator R ∧
      IsSelfAdjoint R ∧
      HilbertPolya.DirectSpectrum.Direct.Paired H K ∧
      IsCompactOperator K ∧
      IsSelfAdjoint K ∧
      LinearMap.ker (K : DoubledHalfLine →ₗ[ℂ] DoubledHalfLine) = ⊥ ∧
      Dense ((Submodule.span ℂ (Vectors H) : Submodule ℂ DoubledHalfLine) : Set DoubledHalfLine) ∧
      (∀ z : ℂ, (¬ ∃ S : DoubledHalfLine →L[ℂ] DoubledHalfLine, Shift H z S) ↔ Point H z) ∧
      (∀ z : ℂ, Point H z → starRingEnd ℂ z = z) ∧
      (∀ z : ℂ, FiniteDimensional ℂ (LinearMap.ker (H.toFun - z • H.domain.subtype))) ∧
      (∀ z : ℂ, ¬ Point H z →
        ∃ S : DoubledHalfLine →L[ℂ] DoubledHalfLine, Shift H z S ∧ IsCompactOperator S) ∧
      (∃ S : DoubledHalfLine →L[ℂ] DoubledHalfLine, Shift H Complex.I S ∧ IsCompactOperator S) ∧
      (∀ z : ℂ, Point H z ↔ Point H (-z)) := by
  intro H R K
  obtain ⟨hcR, hsaR, hkerR⟩ := bandedBoundedInv_properties hc hsa hpos hinj hX
  obtain ⟨hcK, hsaK, hkerK⟩ := bandedK_properties hc hsa hinj hX
  obtain ⟨hlKR, hrKR⟩ := bandedK_R_sq_two_sided hsa hpos hX
  have hH_sa : IsSelfAdjoint H := HilbertPolya.PrimeJacobi.isSelfAdjoint_inverse_of_selfAdjoint_injective hsaR hkerR
  have hH_dense : Dense (H.domain : Set DoubledHalfLine) := by
    rw [show H.domain = LinearMap.range (R : DoubledHalfLine →ₗ[ℂ] DoubledHalfLine) from
      HilbertPolya.PrimeJacobi.inverse_toPMap_top_domain R]
    exact HilbertPolya.PrimeJacobi.dense_range_of_selfAdjoint_injective hsaR hkerR
  have hg : InverseGraph H R := bandedHamiltonian_inverseGraph hc hsa hpos hinj hX
  have hpaired : HilbertPolya.DirectSpectrum.Direct.Paired H K :=
    ⟨HilbertPolya.PrimeJacobi.inverse_comp_right hkerR hlKR,
     HilbertPolya.PrimeJacobi.inverse_comp_left hkerR hrKR⟩
  have hchiral := (bandedHamiltonian_chiral_symmetry hc hsa hpos hinj hX).2.1
  exact ⟨hH_sa, hH_dense, hg, hcR, hsaR, hpaired, hcK, hsaK, hkerK,
    hg.dense hcR hsaR, hg.full hcR, fun _ hp => hg.real hsaR hp,
    hg.finite hcR, hg.shifts hcR, hg.atI hcR hsaR, hchiral⟩

end GenericChiralUnbounded

section InjectiveCompactStages

/--
An **injective, compact banded stage sequence** (`PrimeHamiltonian`, §§4–5):
Strengthens `BandedStageSequence` by adding a uniform decaying column-norm bound
`‖stage n (stdBasis j)‖ ≤ columnBound j` (`columnBound j → 0`), which guarantees compactness of
`assembledSeed` via `bandwidth_four_compact_of_column_decay`, together with injectivity of
`assembledSeed`, ruling out the degenerate `0` and `I/2` stage sequences.
-/
structure InjectiveCompactBandedStageSequence extends BandedStageSequence where
  columnBound : ℕ → ℝ
  columnBound_tendsto : Tendsto columnBound atTop (nhds 0)
  stage_col_le : ∀ n j : ℕ, ‖stage n (stdBasis j)‖ ≤ columnBound j
  assembled_inj : Function.Injective (assembledSeed toBandedStageSequence)

/-- The assembled seed of every `InjectiveCompactBandedStageSequence` is a compact operator on `HalfLine`. -/
theorem assembledSeed_isCompactOperator (S : InjectiveCompactBandedStageSequence) :
    IsCompactOperator (assembledSeed S.toBandedStageSequence) := by
  have hprop := assembledSeed_properties S.toBandedStageSequence
  have hlim := assembledSeed_tendsto S.toBandedStageSequence
  have hband : ∀ i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, assembledSeed S.toBandedStageSequence (stdBasis j)⟫_ℂ = 0 := by
    intro i j hij
    simpa [pow_one] using hprop.2.2.2 1 i j hij
  have hcol_le : ∀ j : ℕ, ‖assembledSeed S.toBandedStageSequence (stdBasis j)‖ ≤ S.columnBound j := by
    intro j
    have heval : Tendsto (fun n => S.stage n (stdBasis j)) atTop
        (nhds (assembledSeed S.toBandedStageSequence (stdBasis j))) :=
      ((ContinuousLinearMap.apply ℂ HalfLine (stdBasis j)).continuous.tendsto _).comp hlim
    have hnorm : Tendsto (fun n => ‖S.stage n (stdBasis j)‖) atTop
        (nhds ‖assembledSeed S.toBandedStageSequence (stdBasis j)‖) :=
      (continuous_norm.tendsto _).comp heval
    exact le_of_tendsto' hnorm (fun n => S.stage_col_le n j)
  have hcol_decay : Tendsto (fun j : ℕ => ‖assembledSeed S.toBandedStageSequence (stdBasis j)‖)
      atTop (nhds 0) :=
    squeeze_zero (fun j => norm_nonneg _) hcol_le S.columnBound_tendsto
  have hmem := (bandwidth_four_compact_of_column_decay
    (assembledSeed S.toBandedStageSequence) hband hcol_decay).2
  exact isCompactOperator_of_mem_closure_finiteRank hmem

/-- Every `InjectiveCompactBandedStageSequence` produces a genuinely unbounded self-adjoint chiral
Hamiltonian `bandedHamiltonian (assembledSeed S)` with compact resolvent, `K = (H² + 1/4 I)⁻¹`,
pure-point real spectrum, and chiral `±z` symmetry. -/
theorem assembledHamiltonian_full_package (S : InjectiveCompactBandedStageSequence) :
    let X := assembledSeed S.toBandedStageSequence
    let H := bandedHamiltonian X
    let R := bandedBoundedInv X
    let K := bandedK X
    IsCompactOperator X ∧
      IsSelfAdjoint H ∧
      Dense (H.domain : Set DoubledHalfLine) ∧
      InverseGraph H R ∧
      IsCompactOperator R ∧
      HilbertPolya.DirectSpectrum.Direct.Paired H K ∧
      IsCompactOperator K ∧
      Dense ((Submodule.span ℂ (Vectors H) : Submodule ℂ DoubledHalfLine) : Set DoubledHalfLine) ∧
      (∀ z : ℂ, (¬ ∃ T : DoubledHalfLine →L[ℂ] DoubledHalfLine, Shift H z T) ↔ Point H z) ∧
      (∀ z : ℂ, Point H z → starRingEnd ℂ z = z) ∧
      (∀ z : ℂ, FiniteDimensional ℂ (LinearMap.ker (H.toFun - z • H.domain.subtype))) ∧
      (∀ z : ℂ, ¬ Point H z →
        ∃ T : DoubledHalfLine →L[ℂ] DoubledHalfLine, Shift H z T ∧ IsCompactOperator T) ∧
      (∀ z : ℂ, Point H z ↔ Point H (-z)) := by
  intro X H R K
  have hprop := assembledSeed_properties S.toBandedStageSequence
  have hcX : IsCompactOperator X := assembledSeed_isCompactOperator S
  have hpkg := bandedHamiltonian_full_package hcX hprop.1 hprop.2.1 S.assembled_inj hprop.2.2.1
  exact ⟨hcX, hpkg.1, hpkg.2.1, hpkg.2.2.1, hpkg.2.2.2.1, hpkg.2.2.2.2.2.1,
    hpkg.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.2.2.1,
    hpkg.2.2.2.2.2.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- The RvM reference diagonal sequence `rvmDiagSeq j` diverges to `+∞`. -/
theorem rvmDiagSeq_tendsto_atTop : Tendsto rvmDiagSeq atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  -- For `j ≥ 2`, `rvmDiagSeq j ≥ 2π (j + 1) / log (j + 1) ≥ 2π √(j + 1)` since `log x ≤ √x`:
  have hsqrt_le : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ 2 * Real.sqrt x := by
    intro x hx
    have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
    have h2 : Real.log (Real.sqrt x) = Real.log x / 2 := by
      rw [Real.log_sqrt (by linarith)]
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((max M 0) ^ 2 + 4)
  refine ⟨max N 2, fun j hj => ?_⟩
  have hj2 : 2 ≤ j := le_trans (le_max_right N 2) hj
  have hjN : N ≤ j := le_trans (le_max_left N 2) hj
  have hlow := rvmDiagSeq_ge_two_pi_div_log hj2
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hj1_ge3 : (3 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ j + 1 by omega)
  have hlog_pos : 0 < Real.log ((j + 1 : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hlog_le : Real.log ((j + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((j + 1 : ℕ) : ℝ) :=
    hsqrt_le _ (by linarith)
  have hdiv_ge : Real.pi * Real.sqrt ((j + 1 : ℕ) : ℝ) ≤
      2 * Real.pi * ((j + 1 : ℕ) : ℝ) / Real.log ((j + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    have hsq : Real.sqrt ((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    calc
      Real.pi * Real.sqrt ((j + 1 : ℕ) : ℝ) * Real.log ((j + 1 : ℕ) : ℝ)
          ≤ Real.pi * Real.sqrt ((j + 1 : ℕ) : ℝ) * (2 * Real.sqrt ((j + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 2 * Real.pi * (Real.sqrt ((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) := by ring
      _ = 2 * Real.pi * ((j + 1 : ℕ) : ℝ) := by rw [hsq]
  have hsqrt_ge : max M 0 ≤ Real.sqrt ((j + 1 : ℕ) : ℝ) := by
    rw [Real.le_sqrt (le_max_right M 0) (by positivity)]
    have hN' : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hjN
    push_cast
    linarith
  have hpi_ge : (1 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.pi_gt_three.le
  calc
    M ≤ max M 0 := le_max_left M 0
    _ = 1 * max M 0 := (one_mul _).symm
    _ ≤ Real.pi * Real.sqrt ((j + 1 : ℕ) : ℝ) :=
          mul_le_mul hpi_ge hsqrt_ge (le_max_right M 0) (by positivity)
    _ ≤ 2 * Real.pi * ((j + 1 : ℕ) : ℝ) / Real.log ((j + 1 : ℕ) : ℝ) := hdiv_ge
    _ ≤ rvmDiagSeq j := hlow

/-- `(1 + (rvmDiagSeq j)²)⁻¹ → 0` as `j → ∞`. -/
theorem failSafeSeed_rvm_col_tendsto :
    Tendsto (fun j : ℕ => (1 + (rvmDiagSeq j) ^ 2)⁻¹) atTop (nhds 0) := by
  have hsq : Tendsto (fun j : ℕ => 1 + (rvmDiagSeq j) ^ 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp rvmDiagSeq_tendsto_atTop (max M 1)
    refine ⟨N, fun j hj => ?_⟩
    have h1 := hN j hj
    have hge1 : 1 ≤ rvmDiagSeq j := le_trans (le_max_right M 1) h1
    have hgeM : M ≤ rvmDiagSeq j := le_trans (le_max_left M 1) h1
    nlinarith
  exact tendsto_inv_atTop_zero.comp hsq

/-- Concrete `InjectiveCompactBandedStageSequence` witness from the RvM fail-safe diagonal. -/
noncomputable def failSafeInjectiveCompactSequence : InjectiveCompactBandedStageSequence where
  toBandedStageSequence := failSafeStageSequence
  columnBound := fun j => (1 + (rvmDiagSeq j) ^ 2)⁻¹
  columnBound_tendsto := failSafeSeed_rvm_col_tendsto
  stage_col_le := fun _ j => by
    change ‖failSafeSeed rvmDiagSeq (2 * Real.pi * Real.exp 1) (by positivity)
      (fun k => (rvmDiagSeq_gt k).le) (stdBasis j)‖ ≤ (1 + (rvmDiagSeq j) ^ 2)⁻¹
    have heq : failSafeSeed rvmDiagSeq (2 * Real.pi * Real.exp 1) (by positivity)
        (fun k => (rvmDiagSeq_gt k).le) (stdBasis j) =
        (((1 + (rvmDiagSeq j) ^ 2)⁻¹ : ℝ) : ℂ) • stdBasis j := by
      ext m
      simp only [failSafeSeed, ModularEndpoint.SpectralEndpoint.diagOp_apply, stdBasis,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hmj : m = j
      · subst hmj; simp [lp.single_apply]
      · simp [lp.single_apply, hmj]
    rw [heq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hstd : ‖stdBasis j‖ = 1 := by unfold stdBasis; simp [lp.norm_single]
    rw [hstd, mul_one]
  assembled_inj := by
    have hlim := assembledSeed_tendsto failSafeStageSequence
    have hconst : Tendsto (fun _ : ℕ => failSafeSeed rvmDiagSeq (2 * Real.pi * Real.exp 1)
        (by positivity) (fun k => (rvmDiagSeq_gt k).le)) atTop
        (nhds (failSafeSeed rvmDiagSeq (2 * Real.pi * Real.exp 1) (by positivity)
          (fun k => (rvmDiagSeq_gt k).le))) := tendsto_const_nhds
    have hEq : assembledSeed failSafeStageSequence =
        failSafeSeed rvmDiagSeq (2 * Real.pi * Real.exp 1) (by positivity)
          (fun k => (rvmDiagSeq_gt k).le) :=
      tendsto_nhds_unique hlim hconst
    rw [hEq]
    exact failSafeSeed_injective _ _ _ _

end InjectiveCompactStages

#print axioms isCompactOperator_of_isFiniteRankCLM
#print axioms isCompactOperator_of_mem_closure_finiteRank
#print axioms bandedK0_properties
#print axioms bandedK_properties
#print axioms bandedQ_properties
#print axioms bandedBoundedInv_properties
#print axioms bandedHamiltonian_chiral_symmetry
#print axioms bandedHamiltonian_full_package
#print axioms assembledSeed_isCompactOperator
#print axioms assembledHamiltonian_full_package
#print axioms rvmDiagSeq_tendsto_atTop
#print axioms failSafeInjectiveCompactSequence

end PrimeHamiltonian.UnboundedChiralHamiltonian
