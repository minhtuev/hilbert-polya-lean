import HilbertPolya.DirectSpectrum.Graded
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.RingInverseOrder

/-!
# `HilbertPolya.DirectSpectrum.Pair`

Unconditional inverse-graph self-adjointness of `H = R^{-1}` and exact resolvent pair `K = (H^2 + 1/4 I)^{-1}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped InnerProductSpace
open ContinuousLinearMap

namespace HilbertPolya.DirectSpectrum.Raw
open PrimeJacobi

section Generic
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem double_compact {T : E →L[ℂ] E} (hc : IsCompactOperator T) :
    IsCompactOperator (doubleOp T) := by
  obtain ⟨K,hK,hi⟩ := hc.image_closedBall_subset_compact 1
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
  exact ⟨(T p.fst, T p.snd), ⟨hi ⟨p.fst,hfst,rfl⟩, hi ⟨p.snd,hsnd,rfl⟩⟩, rfl⟩

private theorem double_inj {T : E →L[ℂ] E} (hi : Function.Injective T) :
    Function.Injective (doubleOp T) := by
  intro x y he
  have hh := congrArg (WithLp.ofLp (p := 2)) he
  rw [doubleOp_apply,doubleOp_apply] at hh
  exact WithLp.ofLp_injective 2 (Prod.ext (hi (congrArg Prod.fst hh)) (hi (congrArg Prod.snd hh)))

variable [CompleteSpace E]

private theorem double_self {T : E →L[ℂ] E} (hs : IsSelfAdjoint T) :
    IsSelfAdjoint (doubleOp T) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro p q
  change ⟪doubleOp T p,q⟫_ℂ = ⟪p,doubleOp T q⟫_ℂ
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  change ⟪T p.fst,q.fst⟫_ℂ + ⟪T p.snd,q.snd⟫_ℂ =
    ⟪p.fst,T q.fst⟫_ℂ + ⟪p.snd,T q.snd⟫_ℂ
  exact congrArg₂ (· + ·) (hs.isSymmetric p.fst q.fst) (hs.isSymmetric p.snd q.snd)

private theorem ratio {X : E →L[ℂ] E} (hp : X.IsPositive) (hb : ‖X‖ < 1)
    (hu : IsUnit (1-X)) :
    let Z := X * Ring.inverse (1-X)
    0 ≤ Z ∧ (1-X)*Z = X ∧ Z*(1-X) = X := by
  let D := 1-X
  have hx : 0 ≤ X := ContinuousLinearMap.nonneg_iff_isPositive.mpr hp
  have hd : 0 ≤ D := sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg X hx).mp hb.le)
  have hr : 0 ≤ Ring.inverse D := (CFC.ringInverse_nonneg_iff_nonneg_of_isUnit hu).mpr hd
  have he : D*X = X*D := by
    unfold D
    rw [sub_mul,one_mul,mul_sub,mul_one]
  have h1 : D * (X * Ring.inverse D) = X := by
    rw [← mul_assoc,he,mul_assoc,Ring.mul_inverse_cancel _ hu,mul_one]
  have h2 : (X * Ring.inverse D) * D = X := by
    rw [mul_assoc,Ring.inverse_mul_cancel _ hu,mul_one]
  have hcomm : Commute X (Ring.inverse D) := by
    change X * Ring.inverse D = Ring.inverse D * X
    apply hu.mul_left_cancel
    change D * (X * Ring.inverse D) = D * (Ring.inverse D * X)
    rw [h1,← mul_assoc,Ring.mul_inverse_cancel _ hu,one_mul]
  exact ⟨Commute.mul_nonneg hx hr hcomm,h1,h2⟩

private theorem pair_algebra (X K Z : E →L[ℂ] E)
    (hu : IsUnit (1-X)) (hl : (1-X)*Z = X) (hr : Z*(1-X) = X)
    (hkl : (1-((3/4 : ℝ) : ℂ) • X)*K = X)
    (hkr : K*(1-((3/4 : ℝ) : ℂ) • X) = X) :
    (1+((1/4 : ℝ) : ℂ) • Z)*K = Z ∧ K*(1+((1/4 : ℝ) : ℂ) • Z) = Z := by
  have hs : 1-X+((1/4 : ℝ) : ℂ) • X = 1-((3/4 : ℝ) : ℂ) • X := by
    have ha : ((3/4 : ℝ) : ℂ) = (1 : ℂ) - ((1/4 : ℝ) : ℂ) := by norm_num
    rw [ha,sub_smul,one_smul]
    abel
  constructor
  · apply hu.mul_left_cancel
    rw [← mul_assoc,mul_add,mul_one,mul_smul_comm,hl,hs,hkl]
  · apply hu.mul_right_cancel
    rw [mul_assoc,add_mul,one_mul,smul_mul_assoc,hr,hs,hkr]

private theorem double_algebra (K Z : E →L[ℂ] E)
    (hl : (1+((1/4 : ℝ) : ℂ) • Z)*K = Z)
    (hr : K*(1+((1/4 : ℝ) : ℂ) • Z) = Z) :
    (1 + ((1/4 : ℝ) : ℂ) • doubleOp Z).comp (doubleOp K) = doubleOp Z ∧
    (doubleOp K).comp (1 + ((1/4 : ℝ) : ℂ) • doubleOp Z) = doubleOp Z := by
  constructor
  · apply ContinuousLinearMap.ext
    intro p
    apply WithLp.ofLp_injective 2
    exact Prod.ext (congrArg (fun L : E →L[ℂ] E => L p.fst) hl)
      (congrArg (fun L : E →L[ℂ] E => L p.snd) hl)
  · apply ContinuousLinearMap.ext
    intro p
    apply WithLp.ofLp_injective 2
    exact Prod.ext (congrArg (fun L : E →L[ℂ] E => L p.fst) hr)
      (congrArg (fun L : E →L[ℂ] E => L p.snd) hr)

private theorem denominator_self (X : E →L[ℂ] E) (hx : IsSelfAdjoint X) (a : ℝ) :
    IsSelfAdjoint (1 - (a : ℂ) • X) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro v w
  change ⟪v - (a : ℂ) • X v, w⟫_ℂ = ⟪v, w - (a : ℂ) • X w⟫_ℂ
  have h : ⟪X v, w⟫_ℂ = ⟪v, X w⟫_ℂ := hx.isSymmetric v w
  rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, h]

private theorem injective_of_left_product (D K X : E →L[ℂ] E)
    (hl : D * K = X) (hi : Function.Injective X) : Function.Injective K := by
  have h (v : E) : D (K v) = X v := congrArg (fun L : E →L[ℂ] E => L v) hl
  intro v w he
  exact hi ((h v).symm.trans ((congrArg D he).trans (h w)))

private theorem self_of_products (D K X : E →L[ℂ] E)
    (hl : D * K = X) (hr : K * D = X) (hu : IsUnit D)
    (hd : IsSelfAdjoint D) (hx : IsSelfAdjoint X) : IsSelfAdjoint K := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  apply hu.mul_left_cancel
  have he : (adjoint D).comp (adjoint K) = adjoint X :=
    (ContinuousLinearMap.adjoint_comp K D).symm.trans
      (congrArg (fun L : E →L[ℂ] E => adjoint L) hr)
  rw [hd.adjoint_eq, hx.adjoint_eq] at he
  exact he.trans hl.symm

private theorem sqrt_facts (Z : E →L[ℂ] E) (hz : 0 ≤ Z) :
    IsSelfAdjoint (opSqrt Z) ∧ opSqrt Z * opSqrt Z = Z := by
  have hp : (opSqrt Z).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg Z)
  exact ⟨hp.isSelfAdjoint, CFC.sqrt_mul_sqrt_self Z hz⟩

/- Keep the square-root calculation at an abstract Hilbert space. In
   particular the substitution through the four properties of the square
   uses one congruence before specializing to the closed grade space. -/
set_option maxHeartbeats 1600000 in
private theorem square_of_ratio (X : E →L[ℂ] E)
    (hx : IsCompactOperator X ∧ X.IsPositive ∧ Function.Injective X ∧ ‖X‖ < 1)
    (hu : IsUnit (1-X)) :
    let Y := opSqrt (X.comp (Ring.inverse (1-X)))
    IsSelfAdjoint Y ∧ IsCompactOperator (Y.comp Y) ∧ Function.Injective (Y.comp Y) ∧
      (1-X)*(Y * Y) = X ∧ (Y * Y)*(1-X) = X := by
  let Z := X.comp (Ring.inverse (1-X))
  have hz : 0 ≤ Z ∧ (1-X)*Z = X ∧ Z*(1-X) = X :=
    ratio hx.2.1 hx.2.2.2 hu
  have hy := sqrt_facts Z hz.1
  let P : (E →L[ℂ] E) → Prop := fun W =>
    IsCompactOperator W ∧ Function.Injective W ∧ (1-X)*W = X ∧ W*(1-X) = X
  have hc : IsCompactOperator Z := (hx.1).comp_clm (Ring.inverse (1-X))
  have hi : Function.Injective Z := injective_of_left_product (1-X) Z X hz.2.1 hx.2.2.1
  have hZ : P Z := ⟨hc,hi,hz.2⟩
  have hY : P (opSqrt Z * opSqrt Z) := Eq.mpr (congrArg P hy.2) hZ
  exact ⟨hy.1, hY⟩

end Generic

abbrev Full (m : ℕ → ℝ) := DoubledSpace (primeJacobiJ m) (primeJacobiB m)

theorem half_compact (m : ℕ → ℝ) :
    let K := gradedK0 (primeJacobiJ m) (primeJacobiB m)
    IsCompactOperator K ∧ IsSelfAdjoint K ∧ Function.Injective K := by
  let X := gradedX (primeJacobiJ m) (primeJacobiB m)
  let K := gradedK0 (primeJacobiJ m) (primeJacobiB m)
  let D := 1 - ((3/4 : ℝ) : ℂ) • X
  have hl : D*K = X := denom_mul_gradedK0 (norm_primeJacobiJ_lt_one m)
  have hr : K*D = X := gradedK0_mul_denom (norm_primeJacobiJ_lt_one m)
  have hu : IsUnit D := isUnit_one_sub_three_fourths_gradedX (norm_primeJacobiJ_lt_one m)
  have hx : IsSelfAdjoint X := gradedX_isSelfAdjoint (primeJacobiJ_isSelfAdjoint m) _
  have hd : IsSelfAdjoint D := denominator_self X hx (3/4)
  have hc : IsCompactOperator K := (graded_compact m).comp_clm (Ring.inverse D)
  exact ⟨hc, self_of_products D K X hl hr hu hd hx,
    injective_of_left_product D K X hl (graded_kernel m)⟩

set_option maxHeartbeats 1600000 in
theorem half_square (m : ℕ → ℝ) :
    let X := gradedX (primeJacobiJ m) (primeJacobiB m)
    let Y := gradedY (primeJacobiJ m) (primeJacobiB m)
    IsSelfAdjoint Y ∧ IsCompactOperator (Y.comp Y) ∧ Function.Injective (Y.comp Y) ∧
      (1-X)*(Y * Y) = X ∧ (Y * Y)*(1-X) = X :=
  square_of_ratio (gradedX (primeJacobiJ m) (primeJacobiB m)) (graded_properties m)
    (isUnit_one_sub_gradedX (B := primeJacobiB m) (norm_primeJacobiJ_lt_one m))

theorem compact_properties (m : ℕ → ℝ) :
    IsCompactOperator (primeJacobiCompactOp m) ∧ IsSelfAdjoint (primeJacobiCompactOp m) ∧
      LinearMap.ker (primeJacobiCompactOp m : Full m →ₗ[ℂ] Full m) = ⊥ := by
  obtain ⟨hc,hs,hi⟩ := half_compact m
  exact ⟨double_compact hc, double_self hs, LinearMap.ker_eq_bot.mpr (double_inj hi)⟩

theorem inverse_properties (m : ℕ → ℝ) :
    IsCompactOperator (primeJacobiBoundedInv m) ∧ IsSelfAdjoint (primeJacobiBoundedInv m) ∧
      LinearMap.ker (primeJacobiBoundedInv m : Full m →ₗ[ℂ] Full m) = ⊥ := by
  obtain ⟨hs,hc,hi,_⟩ := half_square m
  let Y := gradedY (primeJacobiJ m) (primeJacobiB m)
  let R := primeJacobiBoundedInv m
  have hr : IsSelfAdjoint R := swapOp_isSelfAdjoint hs
  have he : R.comp R = doubleOp (Y.comp Y) := swapOp_comp_swapOp Y
  have hrc : IsCompactOperator R := by
    apply (formResolvent_isCompactOperator_iff R).mp
    rw [formResolvent,← ContinuousLinearMap.star_eq_adjoint,hr.star_eq,he]
    exact double_compact hc
  refine ⟨hrc,hr,LinearMap.ker_eq_bot.mpr ?_⟩
  intro x y h
  have hj : Function.Injective (R.comp R) := he.symm ▸ double_inj hi
  exact hj (congrArg R h)

theorem bounded_identities (m : ℕ → ℝ) :
    let R := primeJacobiBoundedInv m
    let K := primeJacobiCompactOp m
    (1 + ((1/4 : ℝ) : ℂ) • (R.comp R)).comp K = R.comp R ∧
    K.comp (1 + ((1/4 : ℝ) : ℂ) • (R.comp R)) = R.comp R := by
  let Y := gradedY (primeJacobiJ m) (primeJacobiB m)
  let X := gradedX (primeJacobiJ m) (primeJacobiB m)
  let K := gradedK0 (primeJacobiJ m) (primeJacobiB m)
  obtain ⟨_,_,_,hl,hr⟩ := half_square m
  have hu : IsUnit (1-X) := isUnit_one_sub_gradedX (norm_primeJacobiJ_lt_one m)
  obtain ⟨h1,h2⟩ := pair_algebra X K (Y.comp Y) hu hl hr
    (denom_mul_gradedK0 (norm_primeJacobiJ_lt_one m)) (gradedK0_mul_denom (norm_primeJacobiJ_lt_one m))
  dsimp only [primeJacobiBoundedInv,primeJacobiCompactOp]
  rw [swapOp_comp_swapOp]
  exact double_algebra K (Y.comp Y) h1 h2

theorem hamiltonian_properties (m : ℕ → ℝ) :
    IsSelfAdjoint (primeJacobiHamiltonianOp m) ∧
    Dense ((primeJacobiHamiltonianOp m).domain : Set (Full m)) := by
  obtain ⟨_,hs,hk⟩ := inverse_properties m
  refine ⟨isSelfAdjoint_inverse_of_selfAdjoint_injective hs hk,?_⟩
  rw [primeJacobiHamiltonianOp,inverse_toPMap_top_domain]
  exact dense_range_of_selfAdjoint_injective hs hk

/-- The bounded compact operator is an actual two-sided inverse at zero. -/
theorem inverse_at_zero (m : ℕ → ℝ) :
    let R := primeJacobiBoundedInv m
    let H := primeJacobiHamiltonianOp m
    (∀ x : Full m, ∃ hx : R x ∈ H.domain, H ⟨R x,hx⟩ = x) ∧
    (∀ x : H.domain, R (H x) = (x : Full m)) := by
  have hk := (inverse_properties m).2.2
  let R := primeJacobiBoundedInv m
  let H := primeJacobiHamiltonianOp m
  constructor
  · intro x
    have hx : R x ∈ H.domain := by
      rw [show H.domain = LinearMap.range (R : Full m →ₗ[ℂ] Full m) from
        inverse_toPMap_top_domain R]
      exact ⟨x,rfl⟩
    exact ⟨hx,inverse_toPMap_top_apply hk x⟩
  · intro x
    have hx : (x : Full m) ∈ LinearMap.range (R : Full m →ₗ[ℂ] Full m) := by
      rw [← inverse_toPMap_top_domain]
      exact x.2
    obtain ⟨v,hv⟩ := hx
    have he : H x = v := LinearPMap.inverse_apply_eq (toPMap_top_ker_eq_bot hk)
      (x := ⟨v,trivial⟩) hv
    change R (H x) = (x : Full m)
    rw [he]
    exact hv

/-- The two identities use precisely the domains of H and H squared. -/
theorem inverse_identities (m : ℕ → ℝ) :
    let K := primeJacobiCompactOp m
    let H := primeJacobiHamiltonianOp m
    (∀ x : Full m, ∃ (hx1 : K x ∈ H.domain) (hx2 : H ⟨K x,hx1⟩ ∈ H.domain),
      H ⟨H ⟨K x,hx1⟩,hx2⟩ + ((1/4 : ℝ) : ℂ) • K x = x) ∧
    (∀ (x : H.domain) (hx2 : H x ∈ H.domain),
      K (H ⟨H x,hx2⟩ + ((1/4 : ℝ) : ℂ) • (x : Full m)) = (x : Full m)) :=
  ⟨inverse_comp_right (inverse_properties m).2.2 (bounded_identities m).1,
    inverse_comp_left (inverse_properties m).2.2 (bounded_identities m).2⟩

/-- Only the original prime operators occur here. No spectrum comparison. -/
theorem prime_pair :
    IsCompactOperator primeJacobiCompact ∧ IsSelfAdjoint primeJacobiCompact ∧
    LinearMap.ker (primeJacobiCompact : primeJacobiSpace →ₗ[ℂ] primeJacobiSpace) = ⊥ ∧
    IsSelfAdjoint primeJacobiHamiltonian ∧ Dense (primeJacobiHamiltonian.domain : Set primeJacobiSpace) ∧
    IsCompactOperator (primeJacobiBoundedInv primeJacobiMoment) ∧
    (∀ x : primeJacobiSpace, ∃ hx : primeJacobiBoundedInv primeJacobiMoment x ∈ primeJacobiHamiltonian.domain,
      primeJacobiHamiltonian ⟨primeJacobiBoundedInv primeJacobiMoment x,hx⟩ = x) ∧
    (∀ x : primeJacobiHamiltonian.domain, primeJacobiBoundedInv primeJacobiMoment (primeJacobiHamiltonian x) =
      (x : primeJacobiSpace)) ∧
    (∀ x : primeJacobiSpace, ∃ (hx1 : primeJacobiCompact x ∈ primeJacobiHamiltonian.domain)
        (hx2 : primeJacobiHamiltonian ⟨primeJacobiCompact x,hx1⟩ ∈ primeJacobiHamiltonian.domain),
      primeJacobiHamiltonian ⟨primeJacobiHamiltonian ⟨primeJacobiCompact x,hx1⟩,hx2⟩ +
        ((1/4 : ℝ) : ℂ) • primeJacobiCompact x = x) ∧
    (∀ (x : primeJacobiHamiltonian.domain) (hx2 : primeJacobiHamiltonian x ∈ primeJacobiHamiltonian.domain),
      primeJacobiCompact (primeJacobiHamiltonian ⟨primeJacobiHamiltonian x,hx2⟩ +
        ((1/4 : ℝ) : ℂ) • (x : primeJacobiSpace)) = (x : primeJacobiSpace)) := by
  obtain ⟨hc,hs,hk⟩ := compact_properties primeJacobiMoment
  obtain ⟨ha,hd⟩ := hamiltonian_properties primeJacobiMoment
  obtain ⟨hu,hv⟩ := inverse_at_zero primeJacobiMoment
  exact ⟨hc,hs,hk,ha,hd,(inverse_properties primeJacobiMoment).1,hu,hv,
    inverse_identities primeJacobiMoment⟩

#hp_natural HilbertPolya.PrimeJacobi.primeJacobiCompact
#hp_natural HilbertPolya.PrimeJacobi.primeJacobiHamiltonian
#hp_natural HilbertPolya.DirectSpectrum.Raw.compact_properties
#hp_natural HilbertPolya.DirectSpectrum.Raw.inverse_properties
#hp_natural HilbertPolya.DirectSpectrum.Raw.hamiltonian_properties
#hp_natural HilbertPolya.DirectSpectrum.Raw.inverse_at_zero
#hp_natural HilbertPolya.DirectSpectrum.Raw.inverse_identities
#hp_natural HilbertPolya.DirectSpectrum.Raw.prime_pair
#print axioms HilbertPolya.DirectSpectrum.Raw.compact_properties
#print axioms HilbertPolya.DirectSpectrum.Raw.inverse_properties
#print axioms HilbertPolya.DirectSpectrum.Raw.hamiltonian_properties
#print axioms HilbertPolya.DirectSpectrum.Raw.inverse_at_zero
#print axioms HilbertPolya.DirectSpectrum.Raw.inverse_identities
#print axioms HilbertPolya.DirectSpectrum.Raw.prime_pair

end HilbertPolya.DirectSpectrum.Raw
