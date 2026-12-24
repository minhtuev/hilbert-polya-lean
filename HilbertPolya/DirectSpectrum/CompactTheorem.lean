import HilbertPolya.DirectSpectrum.Data
import HilbertPolya.DirectSpectrum.Coordinates

/-!
# `HilbertPolya.DirectSpectrum.CompactTheorem`

Direct coordinate proof of the conditional compact spectral theorem (`compact_statement`, `witnessed`) for `primeJacobiCompact`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Classical InnerProductSpace
namespace HilbertPolya.DirectSpectrum.Direct
open PrimeJacobi

abbrev Tag : Type := (Σ q : Level, Fin q.d) × Bool

noncomputable def node (q : Level) : ℂ := ((1 / (1/4 + q.y^2) : ℝ) : ℂ)
noncomputable def weight (i : Tag) : ℂ := node i.1.1

/-- Unitary diagonalizing chart from `primeJacobiSpace` to `ℓ²(Tag)` under `PrimeSumEstimate` (Proposition 5.1 / Theorem 1.1). -/
noncomputable def chart (h : PrimeEstimate.PrimeSumEstimate) :
    primeJacobiSpace ≃ₗᵢ[ℂ] lp (fun _ : Tag => ℂ) 2 :=
  (dataOfEstimate h).doubledUnitary

lemma fraction (q : Level) :
    ((q.x / (1 - 3 * q.x / 4) : ℝ) : ℂ) = node q := by
  unfold node Level.x
  apply congrArg Complex.ofReal
  have h1 : (0 : ℝ) < 1 + q.y^2 := by positivity
  have h2 : (0 : ℝ) < 1/4 + q.y^2 := by positivity
  have he : 1 - 3 * (1 / (1 + q.y^2)) / 4 = (1/4 + q.y^2) / (1 + q.y^2) := by
    field_simp [h1.ne']
    ring
  rw [he]
  field_simp [h1.ne', h2.ne']

/-- Coordinate action of `primeJacobiCompact`: multiplication by `(1/4 + t^2)⁻¹` on every grade and doubled copy. -/
theorem action (h : PrimeEstimate.PrimeSumEstimate) (p : primeJacobiSpace) (i : Tag) :
    chart h (primeJacobiCompact p) i = weight i * chart h p i := by
  calc
    _ = ((i.1.1.x / (1 - 3 * i.1.1.x / 4) : ℝ) : ℂ) * chart h p i :=
      (dataOfEstimate h).doubledUnitary_doubleOp_gradedK0
        (norm_primeJacobiJ_lt_one primeJacobiMoment) p i
    _ = _ := congrArg (fun z : ℂ => z * chart h p i) (fraction i.1.1)

lemma real_weight (i : Tag) : starRingEnd ℂ (weight i) = weight i := by
  rw [weight, node, Complex.conj_ofReal]

lemma nonzero_weight (i : Tag) : weight i ≠ 0 := by
  unfold weight node
  exact Complex.ofReal_ne_zero.mpr (by positivity)

lemma node_inj : Function.Injective node := by
  intro q r he
  have h : (1 : ℝ) / (1/4 + q.y^2) = 1 / (1/4 + r.y^2) :=
    Complex.ofReal_injective he
  have he' : 1/4 + q.y^2 = 1/4 + r.y^2 := by simpa [one_div] using h
  apply Level.y_inj
  clear h
  nlinarith [q.y_pos, r.y_pos]

lemma finite_large (ε : ℝ) (hε : 0 < ε) :
    {i : Tag | ε ≤ ‖weight i‖}.Finite := by
  have hs : {q : Level | ε ≤ ‖node q‖}.Finite := by
    refine (Level.below_finite (1/ε + 1)).subset ?_
    intro q hq
    change ε ≤ ‖node q‖ at hq
    rw [node, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (1/4 + q.y^2))] at hq
    have hb : 1/4 + q.y^2 ≤ 1/ε := by
      rw [le_div_iff₀ hε, mul_comm]
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < 1/4 + q.y^2)).mp hq
    change q.y < 1/ε + 1
    nlinarith [sq_nonneg (q.y - 1/2)]
  let S := {q : Level // ε ≤ ‖node q‖}
  letI : Finite S := hs.to_subtype
  let e : {i : Tag // ε ≤ ‖weight i‖} ≃ ((Σ q : S, Fin q.1.d) × Bool) :=
    { toFun := fun i => (⟨⟨i.1.1.1, i.2⟩, i.1.1.2⟩, i.1.2)
      invFun := fun a => ⟨(⟨a.1.1.1, a.1.2⟩, a.2), a.1.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI : Finite {i : Tag // ε ≤ ‖weight i‖} := Finite.of_equiv _ e.symm
  exact Set.toFinite _

theorem intrinsic_properties (h : PrimeEstimate.PrimeSumEstimate) :
    IsCompactOperator primeJacobiCompact ∧ IsSelfAdjoint primeJacobiCompact ∧
      LinearMap.ker (primeJacobiCompact : primeJacobiSpace →ₗ[ℂ] primeJacobiSpace) = ⊥ :=
  ⟨Coordinates.compact (chart h) primeJacobiCompact weight (action h) finite_large,
    Coordinates.selfAdjoint (chart h) primeJacobiCompact weight (action h) real_weight,
    Coordinates.kernel (chart h) primeJacobiCompact weight (action h) nonzero_weight⟩

noncomputable def fibre (q : Level) :
    (Fin q.d × Bool) ≃ {i : Tag // weight i = node q} := by
  let f : (Fin q.d × Bool) → {i : Tag // weight i = node q} :=
    fun a => ⟨(⟨q, a.1⟩, a.2), rfl⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    have hh := congrArg
      (fun z : {i : Tag // weight i = node q} => (z.1.1.2.val, z.1.2)) hab
    have hfst := congrArg (fun z : ℕ × Bool => z.1) hh
    have hsnd := congrArg (fun z : ℕ × Bool => z.2) hh
    exact Prod.ext (Fin.ext hfst) hsnd
  · rintro ⟨⟨⟨r,k⟩,b⟩,he⟩
    have hr : r = q := node_inj he
    subst r
    exact ⟨(k,b), rfl⟩

theorem rank_node (h : PrimeEstimate.PrimeSumEstimate) (q : Level) :
    Module.finrank ℂ
      (Module.End.eigenspace (primeJacobiCompact : primeJacobiSpace →ₗ[ℂ] primeJacobiSpace) (node q)) =
      q.d + q.d := by
  letI : Fintype {i : Tag // weight i = node q} := Fintype.ofEquiv _ (fibre q)
  rw [Coordinates.dimension (chart h) primeJacobiCompact weight (action h),
    Fintype.card_congr (fibre q).symm]
  simp [Nat.mul_two]

lemma mapped_site (y : ℝ) :
    mu (site y) = ((1 / (1/4 + y^2) : ℝ) : ℂ) := by
  have he : site y * (1 - site y) = ((1/4 + y^2 : ℝ) : ℂ) := by
    unfold site
    push_cast
    linear_combination -(y : ℂ)^2 * Complex.I_sq
  rw [mu, he, Complex.ofReal_div, Complex.ofReal_one]

lemma mapped_neg (q : Level) : mu q.neg = node q := by
  change mu (site (-q.y)) = ((1 / (1/4 + q.y^2) : ℝ) : ℂ)
  rw [mapped_site, neg_sq]

lemma mapped_pos (q : Level) : mu q.pos = node q := mapped_site q.y

lemma split_root (h : PrimeEstimate.PrimeSumEstimate) (ρ μ : ℂ) :
    (IsNontrivialZero ρ ∧ mu ρ = μ) ↔
      ∃ q : Level, node q = μ ∧ (q.pos = ρ ∨ q.neg = ρ) := by
  constructor
  · rintro ⟨hρ,he⟩
    obtain ⟨q, _, hq⟩ := root_parts h (xiEntire_eq_zero_iff.mpr hρ)
    refine ⟨q, ?_, hq⟩
    rcases hq with hq | hq
    · rw [← hq, mapped_pos] at he
      exact he
    · rw [← hq, mapped_neg] at he
      exact he
  · rintro ⟨q,hq,hρ | hρ⟩
    · rw [← hρ, mapped_pos]
      exact ⟨xiEntire_eq_zero_iff.mp q.is_root, hq⟩
    · rw [← hρ, mapped_neg]
      exact ⟨xiEntire_eq_zero_iff.mp q.is_root_neg, hq⟩

theorem hit (h : PrimeEstimate.PrimeSumEstimate) (μ : ℂ) :
    Module.End.HasEigenvalue (primeJacobiCompact : primeJacobiSpace →ₗ[ℂ] primeJacobiSpace) μ ↔
      ∃ ρ, IsNontrivialZero ρ ∧ mu ρ = μ := by
  rw [Coordinates.eigen (chart h) primeJacobiCompact weight (action h)]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i.1.1.pos, (split_root h _ _).mpr ⟨i.1.1,hi,Or.inl rfl⟩⟩
  · rintro ⟨ρ,hρ⟩
    obtain ⟨q,hq,_⟩ := (split_root h _ _).mp hρ
    exact ⟨(⟨q,⟨0,q.d_pos⟩⟩,false), hq⟩

/-- Reduce the target's two nested finite sums on any exactly specified fibre. -/
lemma sum_at (μ : ℂ) (S : Finset ℂ)
    (hs : ∀ ρ : ℂ, ρ ∈ S ↔ IsNontrivialZero ρ ∧ mu ρ = μ) :
    (∑ᶠ (ρ : ℂ) (_ : IsNontrivialZero ρ ∧ mu ρ = μ), zeroOrder ρ) =
      ∑ ρ ∈ S, zeroOrder ρ := by
  have hsupp : Function.support
      (fun ρ : ℂ => ∑ᶠ (_ : IsNontrivialZero ρ ∧ mu ρ = μ), zeroOrder ρ) ⊆
      (S : Set ℂ) := by
    intro ρ hρ
    rw [Function.mem_support] at hρ
    rw [Finset.mem_coe, hs]
    by_contra hn
    have : IsEmpty (IsNontrivialZero ρ ∧ mu ρ = μ) := ⟨hn⟩
    exact hρ (finsum_of_isEmpty _)
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have : Unique (IsNontrivialZero ρ ∧ mu ρ = μ) :=
    uniqueOfSubsingleton ((hs ρ).mp hρ)
  exact finsum_unique (f := fun _ : IsNontrivialZero ρ ∧ mu ρ = μ => zeroOrder ρ)

lemma sum_node (h : PrimeEstimate.PrimeSumEstimate) (q : Level) :
    (∑ᶠ (ρ : ℂ) (_ : IsNontrivialZero ρ ∧ mu ρ = node q), zeroOrder ρ) =
      q.d + q.d := by
  have hs (ρ : ℂ) : ρ ∈ ({q.pos, q.neg} : Finset ℂ) ↔
      IsNontrivialZero ρ ∧ mu ρ = node q := by
    rw [Finset.mem_insert, Finset.mem_singleton, split_root h]
    constructor
    · rintro (hp | hn)
      · exact ⟨q, rfl, Or.inl hp.symm⟩
      · exact ⟨q, rfl, Or.inr hn.symm⟩
    · rintro ⟨r,hr,he⟩
      have hq := node_inj hr
      subst r
      exact he.imp Eq.symm Eq.symm
  have hne : q.pos ≠ q.neg := by
    intro he
    have hi : q.y = -q.y := site_injective he
    linarith [q.y_pos]
  rw [sum_at _ _ hs, Finset.sum_pair hne]
  change zeroOrder (site q.y) + zeroOrder (site (-q.y)) =
    zeroOrder (site q.y) + zeroOrder (site q.y)
  rw [zeroOrder_reflect q.y q.is_root]

/-- Exact geometric multiplicity formula `dim ker(K - μ I) = ∑_{1/(ρ(1-ρ))=μ} ord_ρ ζ` (Theorem 1.1, compact part). -/
theorem orders (h : PrimeEstimate.PrimeSumEstimate) (μ : ℂ) :
    Module.finrank ℂ
      (Module.End.eigenspace (primeJacobiCompact : primeJacobiSpace →ₗ[ℂ] primeJacobiSpace) μ) =
      ∑ᶠ (ρ : ℂ) (_ : IsNontrivialZero ρ ∧ mu ρ = μ), zeroOrder ρ := by
  by_cases hm : ∃ q : Level, node q = μ
  · obtain ⟨q,rfl⟩ := hm
    exact (rank_node h q).trans (sum_node h q).symm
  · have hs (ρ : ℂ) : ρ ∈ (∅ : Finset ℂ) ↔ IsNontrivialZero ρ ∧ mu ρ = μ := by
      rw [split_root h]
      constructor
      · intro he
        exact (Finset.notMem_empty ρ he).elim
      · rintro ⟨q,hq,_⟩
        exact (hm ⟨q,hq⟩).elim
    letI : IsEmpty {i : Tag // weight i = μ} := ⟨fun z => hm ⟨z.1.1.1,z.2⟩⟩
    letI : Fintype {i : Tag // weight i = μ} := Fintype.ofIsEmpty
    rw [Coordinates.dimension (chart h) primeJacobiCompact weight (action h),
      sum_at _ _ hs, Finset.sum_empty, Fintype.card_ofIsEmpty]

/-- Direct coordinate proof that `primeJacobiCompact` satisfies `IsHilbertPolyaCompact` under `PrimeSumEstimate` (Theorem 1.1). -/
theorem compact_statement (h : PrimeEstimate.PrimeSumEstimate) :
    IsHilbertPolyaCompact primeJacobiCompact := by
  obtain ⟨hc,ha,hk⟩ := intrinsic_properties h
  exact ⟨hc,ha,hk,fun μ => ⟨hit h μ, orders h μ⟩⟩

/-- Existential witness of `Challenge.lean:77` via `primeJacobiCompact` under `PrimeSumEstimate`. -/
theorem witnessed (h : PrimeEstimate.PrimeSumEstimate) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (K : E →L[ℂ] E), IsHilbertPolyaCompact K :=
  ⟨primeJacobiSpace, inferInstance, inferInstance, inferInstance, primeJacobiCompact, compact_statement h⟩

#hp_natural HilbertPolya.PrimeJacobi.primeJacobiCompact
#print axioms HilbertPolya.DirectSpectrum.Direct.intrinsic_properties
#print axioms HilbertPolya.DirectSpectrum.Direct.rank_node
#print axioms HilbertPolya.DirectSpectrum.Direct.orders
#print axioms HilbertPolya.DirectSpectrum.Direct.compact_statement
#print axioms HilbertPolya.DirectSpectrum.Direct.witnessed

end HilbertPolya.DirectSpectrum.Direct
