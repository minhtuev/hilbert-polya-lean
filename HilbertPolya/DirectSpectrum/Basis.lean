/-
Square-cyclic basis and the exact PrimeJacobi operator.
No moment determinacy or abstract choice of a spectral basis is required.
-/
import HilbertPolya.DirectSpectrum.Chain
import HilbertPolya.DirectSpectrum.Walks

/-!
# `HilbertPolya.DirectSpectrum.Basis`

Construction of the even orthonormal basis `evenBasis`, intertwining identity `intertwines` (`V_e J V_e^* = T^2`), and power moments `even_power` assuming cap inactivity `hb` (proved in `Cyclic.lean` and `Data.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped InnerProductSpace ComplexConjugate

namespace HilbertPolya.DirectSpectrum.Chain
open PrimeJacobi
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {T : E →L[ℂ] E} {u : E} (C : Chain T u)

lemma even_dense (hc : CyclicSq T u) :
    ⊤ ≤ (Submodule.span ℂ (Set.range fun k => C.v (2*k))).topologicalClosure := by
  let M := Submodule.span ℂ (Set.range fun k => C.v (2*k))
  let W := M.topologicalClosure
  have hv (k : ℕ) : C.v (2*k) ∈ W :=
    M.le_topologicalClosure (Submodule.subset_span ⟨k,rfl⟩)
  have ho (k : ℕ) : T (C.v (2*k+1)) ∈ W := by
    rw [C.next,show 2*k+2 = 2*(k+1) by omega]
    exact W.add_mem (W.smul_mem _ (hv k)) (W.smul_mem _ (hv (k+1)))
  have hgen (k : ℕ) : T (T (C.v (2*k))) ∈ W := by
    cases k with
    | zero =>
      rw [Nat.mul_zero,C.first,map_smul]
      exact W.smul_mem _ (ho 0)
    | succ k =>
      rw [show 2*(k+1) = (2*k+1)+1 by omega, C.next,map_add,map_smul,map_smul]
      rw [show 2*k+1+2 = 2*(k+1)+1 by omega]
      exact W.add_mem (W.smul_mem _ (ho k)) (W.smul_mem _ (ho (k+1)))
  have hpre : M ≤ W.comap (T.comp T).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k,rfl⟩
    exact hgen k
  have hclosed : IsClosed (W : Set E) := isClosed_closure
  have hpres := M.topologicalClosure_minimal hpre (hclosed.preimage (T.comp T).continuous)
  have ht : W = ⊤ := hc W hclosed (by rw [← C.init]; exact hv 0) fun _ hx => hpres hx
  exact ht.ge

lemma even_orth (hs : ∀ x y, ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ) :
    Orthonormal ℂ (fun n : ℕ => C.v (2*n)) := by
  simpa using C.orth hs 0

variable [CompleteSpace E]
variable (hs : ∀ x y, ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ) (hc : CyclicSq T u)

noncomputable def evenBasis : HilbertBasis ℕ ℂ E :=
  HilbertBasis.mk (C.even_orth hs) (C.even_dense hc)

lemma coeff (f : E) (k : ℕ) : (C.evenBasis hs hc).repr f k = ⟪C.v (2*k),f⟫_ℂ := by
  rw [HilbertBasis.repr_apply_apply,evenBasis,HilbertBasis.coe_mk]

lemma seed : (C.evenBasis hs hc).repr.symm (stdBasis 0) = u := by
  rw [stdBasis, HilbertBasis.repr_symm_single, evenBasis, HilbertBasis.coe_mk, Nat.mul_zero]
  exact C.init

variable {m : ℕ → ℝ} (hb : ∀ k, cappedB m k = (C.a k)^2)

omit [CompleteSpace E] in
include hb in
lemma sqrt_cap (k : ℕ) : Real.sqrt (cappedB m k) = C.a k := by
  rw [hb, Real.sqrt_sq (C.pos k).le]

include hb in
lemma odd_coeff (f : E) (k : ℕ) :
    (ContinuousLinearMap.adjoint (primeJacobiL0 m)) ((C.evenBasis hs hc).repr f) k =
      ⟪C.v (2*k+1),T f⟫_ℂ := by
  rw [primeJacobiL0,bidiagOp_adjoint_apply,C.sqrt_cap hb,C.sqrt_cap hb,
    C.coeff,C.coeff,← hs,C.next,inner_add_left,inner_smul_left,inner_smul_left,
    Complex.conj_ofReal, Complex.conj_ofReal,show 2*k+2 = 2*(k+1) by omega]

include hb in
theorem repr_intertwines (f : E) :
    primeJacobiJ m ((C.evenBasis hs hc).repr f) = (C.evenBasis hs hc).repr (T (T f)) := by
  let z := (ContinuousLinearMap.adjoint (primeJacobiL0 m)) ((C.evenBasis hs hc).repr f)
  have hz (k : ℕ) : z k = ⟪C.v (2*k+1), T f⟫_ℂ := C.odd_coeff hs hc hb f k
  change primeJacobiL0 m z = _
  apply lp.ext
  funext k
  rw [C.coeff, ← hs (C.v (2*k)) (T f)]
  cases k with
  | zero =>
    rw [Nat.mul_zero,primeJacobiL0,bidiagOp_apply_zero, C.sqrt_cap hb, hz,
      Nat.mul_zero, Nat.zero_add, C.first, inner_smul_left, Complex.conj_ofReal]
  | succ k =>
    rw [primeJacobiL0,bidiagOp_apply_succ,C.sqrt_cap hb,C.sqrt_cap hb,hz,hz,
      show 2*(k+1) = 2*k+1+1 by omega, C.next (2*k+1),inner_add_left,inner_smul_left,
      inner_smul_left,Complex.conj_ofReal,Complex.conj_ofReal,
      show 2*k+1+2 = 2*(k+1)+1 by omega,show 2*k+1+1 = 2*(k+1) by omega,add_comm]

include hb in
theorem intertwines (x : HalfLine) :
    (C.evenBasis hs hc).repr.symm (primeJacobiJ m x) =
    T (T ((C.evenBasis hs hc).repr.symm x)) := by
  have h := C.repr_intertwines hs hc hb ((C.evenBasis hs hc).repr.symm x)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  rw [h,LinearIsometryEquiv.symm_apply_apply]

noncomputable def powerVec (T : E →L[ℂ] E) (u : E) : ℕ → E
  | 0 => u
  | n+1 => T (powerVec T u n)

omit [CompleteSpace E] in
lemma powerVec_next (n : ℕ) : powerVec T u (n+1) = T (powerVec T u n) := by
  rw [powerVec]

include hs in
lemma power_coeff (n k : ℕ) (hp : (n+k)%2 = 0) :
    ⟪C.v k,powerVec T u n⟫_ℂ = (walk C.a 0 n k : ℂ) := by
  induction n generalizing k with
  | zero =>
    rw [powerVec]
    have hu : ⟪C.v k,u⟫_ℂ = ⟪C.v k,C.v 0⟫_ℂ := by rw [C.init]
    rw [hu]
    by_cases hk : k = 0
    · subst k
      rw [C.self_ip]
      simp [walk]
    · rw [C.ip_zero hs k 0 hk hp]
      simp [walk,hk]
  | succ n ih =>
    rw [powerVec,← hs]
    cases k with
    | zero =>
      rw [C.first, inner_smul_left, Complex.conj_ofReal, ih 1 (by omega),
        walk_floor, Complex.ofReal_mul]
    | succ k =>
      rw [C.next,inner_add_left,inner_smul_left,inner_smul_left,Complex.conj_ofReal,
        Complex.conj_ofReal,ih k (by omega),ih (k+2) (by omega),
        walk_up, Nat.zero_add, Complex.ofReal_add,
        Complex.ofReal_mul,Complex.ofReal_mul]

include hs in
theorem even_power (n : ℕ) :
    ⟪u,powerVec T u (2*n)⟫_ℂ = (walkRow C.a 0 n : ℂ) := by
  have he := C.power_coeff hs (2*n) 0 (by omega)
  rw [C.init] at he
  exact he

#print axioms even_dense
#print axioms intertwines
#print axioms even_power

end HilbertPolya.DirectSpectrum.Chain
