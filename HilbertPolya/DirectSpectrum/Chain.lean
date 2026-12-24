/-
Alternating Krylov vectors. Same-parity orthogonality suffices.
The square-cyclicity assumption will be used twice, first for nontermination,
then for completeness of the even family.
-/
import HilbertPolya.PrimeJacobi.CompactOperator

/-!
# `HilbertPolya.DirectSpectrum.Chain`

Alternating Golub--Kahan bidiagonalization recurrence on `ell^2` of the zero ordinates.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped InnerProductSpace ComplexConjugate

namespace HilbertPolya.DirectSpectrum
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def CyclicSq (T : E →L[ℂ] E) (u : E) : Prop :=
  ∀ W : Submodule ℂ E, IsClosed (W : Set E) → u ∈ W →
    (∀ x ∈ W, T (T x) ∈ W) → W = ⊤

structure Chain (T : E →L[ℂ] E) (u : E) where
  v : ℕ → E
  a : ℕ → ℝ
  init : v 0 = u
  unit : ∀ n, ‖v n‖ = 1
  pos : ∀ n, 0 < a n
  first : T (v 0) = (a 0 : ℂ) • v 1
  next : ∀ n, T (v (n+1)) = (a n : ℂ) • v n + (a (n+1) : ℂ) • v (n+2)

variable (T : E →L[ℂ] E) (u : E)
noncomputable def state : ℕ → E × E
  | 0 => (u,0)
  | n+1 =>
    let p := state n
    let z := T p.1 - p.2
    (((‖z‖⁻¹ : ℝ) : ℂ) • z, (‖z‖ : ℂ) • p.1)

noncomputable def vec (n : ℕ) := (state T u n).1
noncomputable def residue (n : ℕ) := T (vec T u n) - (state T u n).2
noncomputable def edge (n : ℕ) := ‖residue T u n‖

lemma vec_zero : vec T u 0 = u := rfl

lemma vec_succ (n : ℕ) :
    vec T u (n+1) = (((edge T u n)⁻¹ : ℝ) : ℂ) • residue T u n := by
  rw [vec, state]; rfl

lemma edge_smul (n : ℕ) : (edge T u n : ℂ) • vec T u (n+1) = residue T u n := by
  by_cases h : residue T u n = 0
  · rw [vec_succ,h,smul_zero,smul_zero]
  · have he : edge T u n ≠ 0 := norm_ne_zero_iff.mpr h
    rw [vec_succ, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ he,
      Complex.ofReal_one, one_smul]

lemma vec_recur (n : ℕ) :
    T (vec T u n) = (state T u n).2 + (edge T u n : ℂ) • vec T u (n+1) := by
  rw [edge_smul,residue,add_sub_cancel]

theorem edge_pos (hc : CyclicSq T u) (hi : ¬FiniteDimensional ℂ E) (N : ℕ) :
    0 < edge T u N := by
  by_contra h
  have hz : edge T u N = 0 := le_antisymm (le_of_not_gt h) (norm_nonneg _)
  let S := vec T u '' Set.Iic N
  let W : Submodule ℂ E := Submodule.span ℂ S
  have hfin : FiniteDimensional ℂ W :=
    Module.Finite.span_of_finite ℂ ((Set.finite_Iic N).image (vec T u))
  have hv (k : ℕ) (hk : k ≤ N) : vec T u k ∈ W :=
    Submodule.subset_span ⟨k,hk,rfl⟩
  have hinv : W ≤ W.comap T.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k,hk,rfl⟩
    change k ≤ N at hk
    change T (vec T u k) ∈ W
    rw [vec_recur]
    refine W.add_mem ?_ ?_
    · cases k with
      | zero => exact W.zero_mem
      | succ k =>
        change (edge T u k : ℂ) • vec T u k ∈ W
        exact W.smul_mem _ (hv k (by omega))
    · rcases lt_or_eq_of_le hk with hl|rfl
      · exact W.smul_mem _ (hv (k+1) hl)
      · rw [hz, Complex.ofReal_zero, zero_smul]
        exact W.zero_mem
  have ht := hc W (by
    let _ : FiniteDimensional ℂ W := hfin
    exact W.isClosed_of_finiteDimensional) (hv 0 (Nat.zero_le _)) fun x hx =>
    hinv (show T x ∈ W from hinv hx)
  apply hi
  have : FiniteDimensional ℂ (⊤ : Submodule ℂ E) := ht ▸ hfin
  exact (Submodule.topEquiv : (⊤ : Submodule ℂ E) ≃ₗ[ℂ] E).finiteDimensional

noncomputable def makeChain (hc : CyclicSq T u) (hi : ¬FiniteDimensional ℂ E)
    (hu : ‖u‖ = 1) : Chain T u where
  v := vec T u
  a := edge T u
  init := vec_zero T u
  pos := edge_pos T u hc hi
  unit := by
    intro n
    cases n with
    | zero => exact hu
    | succ n =>
      have he := edge_pos T u hc hi n
      rw [vec_succ,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
      exact inv_mul_cancel₀ he.ne'
  first := by rw [vec_recur]; exact zero_add _
  next n := vec_recur T u (n+1)

namespace Chain
variable {T : E →L[ℂ] E} {u : E} (C : Chain T u)

lemma self_ip (k : ℕ) : ⟪C.v k, C.v k⟫_ℂ = 1 := by
  simp [inner_self_eq_norm_sq_to_K,C.unit]

lemma ip_lt (hs : ∀ x y, ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ) (n k : ℕ)
    (hk : k < n) (hp : (n+k)%2 = 0) : ⟪C.v k,C.v n⟫_ℂ = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    obtain _|n := n
    · omega
    obtain _|n := n
    · omega
    have he := hs (C.v k) (C.v (n+1))
    rw [C.next n, inner_add_right,inner_smul_right,inner_smul_right] at he
    have hleft : ⟪T (C.v k),C.v (n+1)⟫_ℂ =
        (C.a k : ℂ) * ⟪C.v (k+1),C.v (n+1)⟫_ℂ := by
      cases k with
      | zero => rw [C.first,inner_smul_left,Complex.conj_ofReal]
      | succ i =>
        rw [C.next,inner_add_left,inner_smul_left,inner_smul_left,
          Complex.conj_ofReal,Complex.conj_ofReal,
          ih (n+1) (by omega) i (by omega) (by omega),mul_zero,zero_add]
    rw [hleft] at he
    have heq : (C.a k : ℂ) * ⟪C.v (k+1),C.v (n+1)⟫_ℂ =
        (C.a n : ℂ) * ⟪C.v k,C.v n⟫_ℂ := by
      by_cases hkn : k = n
      · subst k; rw [C.self_ip,C.self_ip]
      · rw [ih (n+1) (by omega) (k+1) (by omega) (by omega),
          ih n (by omega) k (by omega) (by omega),mul_zero,mul_zero]
    rw [heq, eq_comm, add_eq_left] at he
    exact (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr (C.pos (n+1)).ne')

lemma ip_zero (hs : ∀ x y, ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ) (k n : ℕ)
    (hne : k ≠ n) (hp : (n+k)%2 = 0) : ⟪C.v k,C.v n⟫_ℂ = 0 := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact C.ip_lt hs n k h hp
  · rw [← inner_conj_symm, C.ip_lt hs k n h (by omega),map_zero]

lemma orth (hs : ∀ x y, ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ) (j : ℕ) :
    Orthonormal ℂ (fun n : ℕ => C.v (2*n+j)) := by
  refine ⟨fun i => C.unit _, ?_⟩
  intro i k h
  exact C.ip_zero hs _ _ (by omega) (by omega)

end Chain

#print axioms makeChain
#print axioms Chain.orth

end HilbertPolya.DirectSpectrum
