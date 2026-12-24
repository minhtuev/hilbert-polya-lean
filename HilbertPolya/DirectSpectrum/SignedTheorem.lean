import HilbertPolya.DirectSpectrum.CompactTheorem
import HilbertPolya.DirectSpectrum.Root
import HilbertPolya.DirectSpectrum.Shifts
import HilbertPolya.PrimeEstimate.Resolvent

/-!
# `HilbertPolya.DirectSpectrum.SignedTheorem`

Direct coordinate proof of the conditional signed unbounded spectral theorem (`both_forms`) for `primeJacobiHamiltonian`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Classical InnerProductSpace

namespace HilbertPolya.DirectSpectrum.Direct
open PrimeJacobi PrimeEstimateResolvent

abbrev Half := GradedSpace (primeJacobiJ primeJacobiMoment) (primeJacobiB primeJacobiMoment)
noncomputable def Y := gradedY (primeJacobiJ primeJacobiMoment) (primeJacobiB primeJacobiMoment)
noncomputable def R := primeJacobiBoundedInv primeJacobiMoment

noncomputable def freq (q : Level) (b : Bool) : ℝ := if b then -q.y else q.y

lemma freq_ne (q : Level) (b : Bool) : freq q b ≠ 0 := by
  cases b
  · exact q.y_pos.ne'
  · exact neg_ne_zero.mpr q.y_pos.ne'

lemma freq_eq {q r : Level} {b a : Bool} (he : (freq q b : ℂ) = (freq r a : ℂ)) :
    q = r ∧ b = a := by
  have hh := Complex.ofReal_injective he
  cases b <;> cases a
  · exact ⟨Level.y_inj hh,rfl⟩
  · change q.y = -r.y at hh
    exfalso
    linarith [q.y_pos,r.y_pos]
  · change -q.y = r.y at hh
    exfalso
    linarith [q.y_pos,r.y_pos]
  · change -q.y = -r.y at hh
    exact ⟨Level.y_inj (neg_inj.mp hh),rfl⟩

lemma order_sign (q : Level) (b : Bool) :
    IsNontrivialZero (site (freq q b)) ∧ zeroOrder (site (freq q b)) = q.d := by
  cases b
  · exact ⟨xiEntire_eq_zero_iff.mp q.is_root,rfl⟩
  · exact ⟨xiEntire_eq_zero_iff.mp q.is_root_neg,zeroOrder_reflect q.y q.is_root⟩

lemma identify (h : PrimeEstimate.PrimeSumEstimate) (z : ℂ) :
    IsNontrivialZero (1/2 + z * Complex.I) ↔
      ∃ (q : Level) (b : Bool), (freq q b : ℂ) = z := by
  constructor
  · intro hr
    obtain ⟨q,_,he⟩ := root_parts h (xiEntire_eq_zero_iff.mpr hr)
    rcases he with he | he
    · refine ⟨q,false,?_⟩
      exact mul_right_cancel₀ Complex.I_ne_zero
        (add_left_cancel (show 1/2 + (freq q false : ℂ) * Complex.I =
          1/2 + z * Complex.I from he))
    · refine ⟨q,true,?_⟩
      exact mul_right_cancel₀ Complex.I_ne_zero
        (add_left_cancel (show 1/2 + (freq q true : ℂ) * Complex.I =
          1/2 + z * Complex.I from he))
  · rintro ⟨q,b,rfl⟩
    exact (order_sign q b).1

noncomputable def signedChart (h : PrimeEstimate.PrimeSumEstimate) :
    primeJacobiSpace ≃ₗᵢ[ℂ] lp (fun _ : Tag => ℂ) 2 :=
  (sumDiffUnitary Half).trans (chart h)

variable (h : PrimeEstimate.PrimeSumEstimate)

lemma positive_chart :
    IsSelfAdjoint Y ∧ ∀ (f : Half) (i : (dataOfEstimate h).LiftedIndex),
      (dataOfEstimate h).gradeUnitary (Y f) i =
      ((1 / i.1.val : ℝ) : ℂ) * (dataOfEstimate h).gradeUnitary f i := by
  let D := dataOfEstimate h
  apply root_of_ratio D.gradeUnitary (gradedX (primeJacobiJ primeJacobiMoment) (primeJacobiB primeJacobiMoment))
    (fun i => i.1.val) (fun i => i.1.property.1) D.hc_lt
  · intro i
    have he : 1 ≤ (D.d i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (D.hd_pos i.1)
    exact (le_mul_of_one_le_left (D.hx_pos i.1).le he).trans (D.dx_le_c i.1)
  · exact isUnit_one_sub_gradedX (norm_primeJacobiJ_lt_one _)
  · exact D.gradeUnitary_gradedX

lemma signed_inverse (p : primeJacobiSpace) (i : Tag) :
    signedChart h (R p) i =
      ((1/freq i.1.1 i.2 : ℝ) : ℂ) * signedChart h p i := by
  obtain ⟨⟨q,k⟩,b⟩ := i
  cases b
  · change (dataOfEstimate h).gradeUnitary
      (sumDiffUnitary Half (swapOp Y p)).fst ⟨q,k⟩ =
      ((1/q.val : ℝ) : ℂ) *
        (dataOfEstimate h).gradeUnitary (sumDiffUnitary Half p).fst ⟨q,k⟩
    rw [sumDiffUnitary_swapOp_fst,(positive_chart h).2]
  · change (dataOfEstimate h).gradeUnitary
      (sumDiffUnitary Half (swapOp Y p)).snd ⟨q,k⟩ =
      ((1/ -q.val : ℝ) : ℂ) *
        (dataOfEstimate h).gradeUnitary (sumDiffUnitary Half p).snd ⟨q,k⟩
    rw [sumDiffUnitary_swapOp_snd]
    have hn := congrArg
      (fun z : lp (fun _ : (dataOfEstimate h).LiftedIndex => ℂ) 2 => z ⟨q,k⟩)
      (map_neg (dataOfEstimate h).gradeUnitary (Y (sumDiffUnitary Half p).snd))
    refine hn.trans ?_
    change -((dataOfEstimate h).gradeUnitary
      (Y (sumDiffUnitary Half p).snd) ⟨q,k⟩) = _
    rw [(positive_chart h).2,div_neg,Complex.ofReal_neg,neg_mul]

noncomputable def scaledWeight (z : ℂ) (i : Tag) : ℂ :=
  z * ((1 / freq i.1.1 i.2 : ℝ) : ℂ)

lemma scaled_action (z : ℂ) (p : primeJacobiSpace) (i : Tag) :
    signedChart h ((z • R : primeJacobiSpace →L[ℂ] primeJacobiSpace) p) i =
      scaledWeight z i * signedChart h p i := by
  change signedChart h (z • R p) i = _
  rw [map_smul,lp.coeFn_smul,Pi.smul_apply]
  change z * signedChart h (R p) i = _
  rw [signed_inverse,scaledWeight,mul_assoc]

lemma scaled_iff (z : ℂ) (i : Tag) :
    scaledWeight z i = 1 ↔ (freq i.1.1 i.2 : ℂ) = z := by
  have hn := Complex.ofReal_ne_zero.mpr (freq_ne i.1.1 i.2)
  rw [scaledWeight,Complex.ofReal_div,Complex.ofReal_one,← mul_div_assoc,mul_one,
    div_eq_iff hn,one_mul,eq_comm]

noncomputable def signed_fibre (q : Level) (b : Bool) :
    Fin q.d ≃ {i : Tag // scaledWeight (freq q b : ℂ) i = 1} := by
  let f : Fin q.d → {i : Tag // scaledWeight (freq q b : ℂ) i = 1} :=
    fun k => ⟨(⟨q,k⟩,b),(scaled_iff (freq q b : ℂ) (⟨q,k⟩,b)).mpr rfl⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro k l he
    exact Fin.ext (congrArg
      (fun v : {i : Tag // scaledWeight (freq q b : ℂ) i = 1} => v.1.1.2.val) he)
  · rintro ⟨⟨⟨r,k⟩,a⟩,he⟩
    have hh : (freq r a : ℂ) = (freq q b : ℂ) := (scaled_iff _ _).mp he
    obtain ⟨hr,ha⟩ := freq_eq hh
    subst r
    subst a
    exact ⟨k,rfl⟩

theorem graph : Raw.InverseGraph primeJacobiHamiltonian R := Raw.raw_graph primeJacobiMoment

include h in
theorem signed_hit (z : ℂ) :
    Raw.Point primeJacobiHamiltonian z ↔ IsNontrivialZero (1/2 + z * Complex.I) := by
  rw [graph.point z,
    Coordinates.eigen (signedChart h) (z • R) (scaledWeight z) (scaled_action h z),
    identify h]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i.1.1,i.2,(scaled_iff z i).mp hi⟩
  · rintro ⟨q,b,he⟩
    refine ⟨(⟨q,⟨0,q.d_pos⟩⟩,b),?_⟩
    exact (scaled_iff z (⟨q,⟨0,q.d_pos⟩⟩,b)).mpr he

include h in
theorem signed_card (z : ℂ) [Fintype {i : Tag // scaledWeight z i = 1}] :
    Module.finrank ℂ (LinearMap.ker
      (primeJacobiHamiltonian.toFun - z • primeJacobiHamiltonian.domain.subtype)) =
      Fintype.card {i : Tag // scaledWeight z i = 1} :=
  (graph.fibreEquiv z).finrank_eq.trans
    (Coordinates.dimension (signedChart h) (z • R) (scaledWeight z) (scaled_action h z) 1)

include h in
theorem signed_orders (z : ℂ) :
    Module.finrank ℂ (LinearMap.ker
      (primeJacobiHamiltonian.toFun - z • primeJacobiHamiltonian.domain.subtype)) =
    if IsNontrivialZero (1/2 + z * Complex.I)
      then zeroOrder (1/2 + z * Complex.I) else 0 := by
  by_cases hz : IsNontrivialZero (1/2 + z * Complex.I)
  · rw [if_pos hz]
    obtain ⟨q,b,rfl⟩ := (identify h z).mp hz
    letI : Fintype {i : Tag // scaledWeight (freq q b : ℂ) i = 1} :=
      Fintype.ofEquiv _ (signed_fibre q b)
    rw [signed_card h,Fintype.card_congr (signed_fibre q b).symm,Fintype.card_fin]
    exact (order_sign q b).2.symm
  · rw [if_neg hz]
    letI : IsEmpty {i : Tag // scaledWeight z i = 1} :=
      ⟨fun v => hz ((identify h z).mpr
        ⟨v.1.1.1,v.1.2,(scaled_iff z v.1).mp v.2⟩)⟩
    letI : Fintype {i : Tag // scaledWeight z i = 1} := Fintype.ofIsEmpty
    rw [signed_card h,Fintype.card_ofIsEmpty]

/-- The two identities have the original domains and orders of composition. -/
def Paired {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : E →ₗ.[ℂ] E) (K : E →L[ℂ] E) : Prop :=
  (∀ x : E, ∃ (hx1 : K x ∈ H.domain) (hx2 : H ⟨K x,hx1⟩ ∈ H.domain),
    H ⟨H ⟨K x,hx1⟩,hx2⟩ + ((1/4 : ℝ) : ℂ) • K x = x) ∧
  (∀ (x : H.domain) (hx2 : H x ∈ H.domain),
    K (H ⟨H x,hx2⟩ + ((1/4 : ℝ) : ℂ) • (x : E)) = (x : E))

/-- Unconditional exact resolvent pair `K = (H^2 + 1/4 I)⁻¹` on `Dom H^2` (Proposition 2.2(4)). -/
theorem resolvent_pair : Paired primeJacobiHamiltonian primeJacobiCompact :=
  Raw.inverse_identities primeJacobiMoment

include h in
/-- Compactness and injectivity use the raw theorem. The arithmetic premise
is confined to the equality of spectra and the dimensions of the fibres. -/
theorem compact_with_raw_proof : IsHilbertPolyaCompact primeJacobiCompact := by
  obtain ⟨hc,hs,hk⟩ := Raw.compact_properties primeJacobiMoment
  exact ⟨hc,hs,hk,fun μ => ⟨hit h μ,orders h μ⟩⟩

include h in
/-- Flagship direct coordinate theorem (Theorem 1.1): under `PrimeSumEstimate`, proves both the compact
spectral theorem for `primeJacobiCompact`, the exact resolvent pair `K = (H^2 + 1/4 I)⁻¹`, the signed
strip spectrum and exact geometric multiplicities of `primeJacobiHamiltonian`, and compact shifted
resolvents off the spectrum. -/
theorem both_forms :
    IsHilbertPolyaCompact primeJacobiCompact ∧
    Paired primeJacobiHamiltonian primeJacobiCompact ∧
    IsHilbertPolyaUnboundedStrip primeJacobiHamiltonian ∧
    (∀ z, z ∈ fullSpectrum primeJacobiHamiltonian ↔ IsNontrivialZero (1/2 + z * Complex.I)) ∧
    (∀ z, z ∉ fullSpectrum primeJacobiHamiltonian →
      ∃ R : primeJacobiSpace →L[ℂ] primeJacobiSpace,
        ShiftInverse primeJacobiHamiltonian z R ∧ IsCompactOperator R) ∧
    (∃ R : primeJacobiSpace →L[ℂ] primeJacobiSpace,
      ShiftInverse primeJacobiHamiltonian Complex.I R ∧ IsCompactOperator R) := by
  obtain ⟨ha,_,hd,hf,_,_,hs,hi⟩ := Raw.raw_spectrum primeJacobiMoment
  refine ⟨compact_with_raw_proof h,resolvent_pair,
    ⟨ha,signed_hit h,signed_orders h,hd⟩,?_,?_,hi⟩
  · intro z
    exact (hf z).trans (signed_hit h z)
  · intro z hn
    exact hs z (fun hp => hn ((hf z).mpr hp))

#hp_natural HilbertPolya.PrimeJacobi.primeJacobiCompact
#hp_natural HilbertPolya.PrimeJacobi.primeJacobiHamiltonian
#hp_natural HilbertPolya.DirectSpectrum.Direct.graph
#hp_natural HilbertPolya.DirectSpectrum.Direct.resolvent_pair
#print axioms HilbertPolya.DirectSpectrum.Direct.signed_hit
#print axioms HilbertPolya.DirectSpectrum.Direct.signed_orders
#print axioms HilbertPolya.DirectSpectrum.Direct.compact_with_raw_proof
#print axioms HilbertPolya.DirectSpectrum.Direct.both_forms

end HilbertPolya.DirectSpectrum.Direct
