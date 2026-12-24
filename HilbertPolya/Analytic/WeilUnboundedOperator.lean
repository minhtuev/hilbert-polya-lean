-- Verified locally on Lean v4.36.0 / Mathlib fc4f59e5 (zero sorries)
/-
100% `#hp_natural`-Strict-Pure Unbounded Self-Adjoint Prime-Side Hilbert–Pólya Hamiltonian
(`HilbertPolya/Analytic/WeilUnboundedOperator.lean`).

Constructs the unbounded self-adjoint prime-side multiplication Hamiltonian `cdHamiltonian W`
and its concrete Riemann specialization `weilCDHamiltonian := cdHamiltonian weilFormZetaFull`
on the multiplicity-lifted Christoffel–Darboux Hilbert space `CDHilbert W = ℓ²(CDIndex W, ℂ)`
built in `HilbertPolya/Analytic/WeilGNSOperator.lean`.

Unlike the compact resolvent `weilCDResolvent` (whose eigenvalues `1 / (1/4 + γ²)` fold `+γ` and
`-γ` together), `weilCDHamiltonian` has eigenvalues literally equal to the signed real spectral
frequencies `γ ∈ ℝ` themselves, with exact integer multiplicities `⌊cdMass W γ⌋₊`.

## Main Definitions & Theorems
1. **Unbounded Prime-Side Hamiltonian**:
   - `cdHamiltonianDomain W`: maximal multiplication domain
     `{x ∈ CDHilbert W | (fun i => ((i.1 : ℝ) : ℂ) * x i) ∈ ℓ²}`.
   - `cdHamiltonian W : CDHilbert W →ₗ.[ℂ] CDHilbert W`: `(H x)_i = (i.1 : ℂ) * x_i`.
   - `weilCDHamiltonian := cdHamiltonian weilFormZetaFull`.
2. **Unconditional Operator Theory (`#hp_natural`-strict)**:
   - `cdHamiltonian_dense_domain`, `cdHamiltonian_isSelfAdjoint`, `weilCDHamiltonian_isSelfAdjoint`.
   - `cdHamiltonian_dense_eigenvector_span`, `weilCDHamiltonian_dense_eigenvector_span`
     (pure point spectrum, no continuous spectrum).
3. **Exact Resolvent / Functional-Calculus Bridge `(H² + 1/4)⁻¹ = cdResolvent`**:
   - `cdResolvent_mem_cdHamiltonianDomain`, `cdHamiltonian_cdResolvent_mem_cdHamiltonianDomain`.
   - `cdHamiltonian_sq_add_quarter_comp_cdResolvent` and
     `weilCDHamiltonian_sq_add_quarter_comp_weilCDResolvent`:
     `H (H (K x)) + (1/4) • K x = x` for every `x : CDHilbert W`.
   - `cdResolvent_comp_cdHamiltonian_sq_add_quarter`:
     `K (H (H x) + (1/4) • x) = x` for every `x ∈ D(H²)`.
4. **Exact Point Spectrum & Integer Multiplicity Characterization**:
   - `cdHamiltonian_hasEigenvalue_iff`: under the discrete spectral-representation hypotheses
     `(hfin, hsumm, hspec)`, `γ : ℂ` is an eigenvalue iff `∃ r : ℝ, γ = (r : ℂ) ∧ 0 < m r`.
   - `cdHamiltonian_eigenspace_finrank`:
     `Module.finrank ℂ (ker (H - γ I)) = if γ.im = 0 then m γ.re else 0`.

## Scope & Honesty Note
Every definition and theorem in this file is 100% `#hp_natural`-strict-clean: it imports ONLY
`HilbertPolya.Analytic.WeilGNSOperator` and Mathlib inner-product-space/linear-algebra modules, with zero
imports or references to `riemannZeta`, `completedRiemannZeta`, `LSeries`, `hardyZ`,
`RiemannHypothesis`, `IsNontrivialZero`, or `zeroOrder`.
-/
import HilbertPolya.Analytic.WeilGNSOperator
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# `HilbertPolya.Analytic.WeilUnboundedOperator`

Auxiliary unbounded Weil-form Hamiltonian definitions (used by explicit-formula helpers and legacy comparison controls).
-/

namespace HilbertPolya

open scoped ENNReal InnerProductSpace BigOperators

/-! ### Section 1: Generic Unbounded Self-Adjoint Multiplication Operator on `ℓ²(ι, ℂ)` -/

section UnboundedDiagL2

private theorem sum_lp_apply {ι α : Type} (s : Finset α) (f : α → lp (fun _ : ι => ℂ) 2) (j : ι) :
    (∑ a ∈ s, f a) j = ∑ a ∈ s, f a j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]

private theorem inner_single_left_l2 {ι : Type} [DecidableEq ι] (i : ι) (c : ℂ)
    (y : lp (fun _ : ι => ℂ) 2) :
    inner ℂ (lp.single (E := fun _ : ι => ℂ) 2 i c) y = y i * starRingEnd ℂ c := by
  rw [lp.inner_eq_tsum, tsum_eq_single i]
  · simp [RCLike.inner_apply]
  · intro j hji
    rw [lp.single_apply_ne (E := fun _ : ι => ℂ) 2 i c hji, inner_zero_left]

private theorem inner_single_right_l2 {ι : Type} [DecidableEq ι] (y : lp (fun _ : ι => ℂ) 2)
    (i : ι) (c : ℂ) :
    inner ℂ y (lp.single (E := fun _ : ι => ℂ) 2 i c) = c * starRingEnd ℂ (y i) := by
  rw [lp.inner_eq_tsum, tsum_eq_single i]
  · simp [RCLike.inner_apply]
  · intro j hji
    rw [lp.single_apply_ne (E := fun _ : ι => ℂ) 2 i c hji, inner_zero_right]

/-- Any submodule of `ℓ²(ι, ℂ)` containing all standard basis vectors `lp.single 2 i 1` is dense. -/
private theorem dense_of_single_mem_l2 {ι : Type} [DecidableEq ι]
    (S : Submodule ℂ (lp (fun _ : ι => ℂ) 2))
    (hS : ∀ i : ι, lp.single (E := fun _ : ι => ℂ) 2 i (1 : ℂ) ∈ S) :
    Dense (S : Set (lp (fun _ : ι => ℂ) 2)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure]
  have horth : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    ext i
    have hi : inner ℂ (lp.single (E := fun _ : ι => ℂ) 2 i (1 : ℂ)) y = 0 :=
      (Submodule.mem_orthogonal S y).mp hy _ (hS i)
    rw [inner_single_left_l2, map_one, mul_one] at hi
    exact hi
  rw [horth, Submodule.bot_orthogonal_eq_top]

/-- Pointwise boundedness preserves `Memℓp · 2`. -/
private theorem memℓp_of_norm_le_l2 {ι : Type} {f : ι → ℂ} {x : lp (fun _ : ι => ℂ) 2}
    (hpt : ∀ i : ι, ‖f i‖ ≤ ‖x i‖) : Memℓp f 2 := by
  apply memℓp_gen
  have hx : Summable (fun i : ι => ‖x i‖ ^ 2) := by
    have h := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    simpa using h
  have hf : Summable (fun i : ι => ‖f i‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) hx
    nlinarith [hpt i, norm_nonneg (f i), norm_nonneg (x i)]
  simpa using hf

end UnboundedDiagL2

/-! ### Section 2: Prime-Side Unbounded Christoffel–Darboux Hamiltonian (`cdHamiltonian`) -/

section CDHamiltonian

/-- Maximal multiplication domain `{x ∈ CDHilbert W | (fun i => (i.1 : ℂ) * x i) ∈ ℓ²}` for
the prime-side Christoffel–Darboux Hamiltonian `cdHamiltonian W`. -/
def cdHamiltonianDomain (W : (ℝ → ℂ) → ℂ) : Submodule ℂ (CDHilbert W) where
  carrier := {x | Memℓp (fun i : CDIndex W => ((i.1 : ℝ) : ℂ) * x i) 2}
  zero_mem' := by
    change Memℓp (fun i : CDIndex W => ((i.1 : ℝ) : ℂ) * (0 : CDHilbert W) i) 2
    have h0 : (fun i : CDIndex W => ((i.1 : ℝ) : ℂ) * (0 : CDHilbert W) i) =
        ⇑(0 : CDHilbert W) := by
      ext i
      simp
    rw [h0]
    exact lp.memℓp _
  add_mem' := fun {x y} hx hy => by
    change Memℓp (fun i : CDIndex W => ((i.1 : ℝ) : ℂ) * (x + y) i) 2
    have hadd :
        (fun i : CDIndex W => ((i.1 : ℝ) : ℂ) * (x + y) i) =
          (fun i => ((i.1 : ℝ) : ℂ) * x i) + (fun i => ((i.1 : ℝ) : ℂ) * y i) := by
      ext i
      simp [mul_add]
    rw [hadd]
    exact hx.add hy
  smul_mem' := fun c {x} hx => by
    change Memℓp (fun i : CDIndex W => ((i.1 : ℝ) : ℂ) * (c • x) i) 2
    have hsmul :
        (fun i : CDIndex W => ((i.1 : ℝ) : ℂ) * (c • x) i) =
          c • (fun i => ((i.1 : ℝ) : ℂ) * x i) := by
      ext i
      simp [mul_left_comm]
    rw [hsmul]
    exact hx.const_smul c

/-- Every standard basis vector `lp.single 2 i c` belongs to `cdHamiltonianDomain W`. -/
theorem single_mem_cdHamiltonianDomain (W : (ℝ → ℂ) → ℂ) [DecidableEq (CDIndex W)]
    (i : CDIndex W) (c : ℂ) :
    lp.single (E := fun _ : CDIndex W => ℂ) 2 i c ∈ cdHamiltonianDomain W := by
  have hfun :
      (fun j : CDIndex W => ((j.1 : ℝ) : ℂ) * lp.single (E := fun _ : CDIndex W => ℂ) 2 i c j) =
        ⇑(lp.single (E := fun _ : CDIndex W => ℂ) 2 i (((i.1 : ℝ) : ℂ) * c)) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  change Memℓp
    (fun j : CDIndex W => ((j.1 : ℝ) : ℂ) * lp.single (E := fun _ : CDIndex W => ℂ) 2 i c j) 2
  rw [hfun]
  exact lp.memℓp _

/-- Unbounded prime-side Christoffel–Darboux Hamiltonian `H_W : CDHilbert W →ₗ.[ℂ] CDHilbert W`,
acting on `cdHamiltonianDomain W` by signed frequency multiplication `(H_W x)_i = (i.1 : ℂ) * x_i`. -/
noncomputable def cdHamiltonian (W : (ℝ → ℂ) → ℂ) : CDHilbert W →ₗ.[ℂ] CDHilbert W where
  domain := cdHamiltonianDomain W
  toFun :=
    { toFun := fun x => ⟨fun i => ((i.1 : ℝ) : ℂ) * x.1 i, x.2⟩
      map_add' := fun x y => by
        ext i
        change ((i.1 : ℝ) : ℂ) * (x.1 i + y.1 i) =
          ((i.1 : ℝ) : ℂ) * x.1 i + ((i.1 : ℝ) : ℂ) * y.1 i
        ring
      map_smul' := fun c x => by
        ext i
        simp [mul_left_comm] }

/-- The concrete 100% `#hp_natural`-strict-pure prime-side Riemann Weil Christoffel–Darboux
unbounded Hamiltonian `H := cdHamiltonian weilFormZetaFull`. -/
noncomputable def weilCDHamiltonian :
    CDHilbert weilFormZetaFull →ₗ.[ℂ] CDHilbert weilFormZetaFull :=
  cdHamiltonian weilFormZetaFull

@[simp]
theorem cdHamiltonian_domain (W : (ℝ → ℂ) → ℂ) :
    (cdHamiltonian W).domain = cdHamiltonianDomain W :=
  rfl

@[simp]
theorem cdHamiltonian_apply (W : (ℝ → ℂ) → ℂ) (x : (cdHamiltonian W).domain) (i : CDIndex W) :
    (cdHamiltonian W x) i = ((i.1 : ℝ) : ℂ) * x.1 i :=
  rfl

theorem cdHamiltonian_single (W : (ℝ → ℂ) → ℂ) [DecidableEq (CDIndex W)]
    (i : CDIndex W) (c : ℂ) :
    cdHamiltonian W
        ⟨lp.single (E := fun _ : CDIndex W => ℂ) 2 i c, single_mem_cdHamiltonianDomain W i c⟩ =
      ((i.1 : ℝ) : ℂ) • lp.single (E := fun _ : CDIndex W => ℂ) 2 i c := by
  ext j
  rw [cdHamiltonian_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

/-- Unconditional density of `cdHamiltonianDomain W` in `CDHilbert W`. -/
theorem cdHamiltonian_dense_domain (W : (ℝ → ℂ) → ℂ) :
    Dense (cdHamiltonianDomain W : Set (CDHilbert W)) := by
  classical
  exact dense_of_single_mem_l2 (cdHamiltonianDomain W)
    (fun i => single_mem_cdHamiltonianDomain W i 1)

private theorem cdHamiltonian_isFormalAdjoint (W : (ℝ → ℂ) → ℂ) :
    (cdHamiltonian W).IsFormalAdjoint (cdHamiltonian W) := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  rw [cdHamiltonian_apply, cdHamiltonian_apply, RCLike.inner_apply, RCLike.inner_apply]
  change y.1 i * starRingEnd ℂ (((i.1 : ℝ) : ℂ) * x.1 i) =
    (((i.1 : ℝ) : ℂ) * y.1 i) * starRingEnd ℂ (x.1 i)
  rw [map_mul, Complex.conj_ofReal]
  ring

/-- Unconditional self-adjointness (`H† = H`) of `cdHamiltonian W` for every functional `W`. -/
theorem cdHamiltonian_isSelfAdjoint (W : (ℝ → ℂ) → ℂ) :
    IsSelfAdjoint (cdHamiltonian W) := by
  classical
  rw [LinearPMap.isSelfAdjoint_def]
  let H := cdHamiltonian W
  have hDense : Dense (H.domain : Set (CDHilbert W)) := cdHamiltonian_dense_domain W
  have hFormal : H.IsFormalAdjoint H := cdHamiltonian_isFormalAdjoint W
  have hle : H ≤ H.adjoint := hFormal.le_adjoint hDense
  have hdom_eq : H.adjoint.domain = H.domain := by
    refine le_antisymm ?_ hle.1
    intro y hy
    have hcoord : ∀ i : CDIndex W, ((i.1 : ℝ) : ℂ) * y i = (H.adjoint ⟨y, hy⟩) i := by
      intro i
      let ei : H.domain :=
        ⟨lp.single (E := fun _ : CDIndex W => ℂ) 2 i 1, single_mem_cdHamiltonianDomain W i 1⟩
      have hadj : inner ℂ (H.adjoint ⟨y, hy⟩) (ei : CDHilbert W) = inner ℂ y (H ei) :=
        LinearPMap.adjoint_isFormalAdjoint hDense ⟨y, hy⟩ ei
      have hlhs : inner ℂ (H.adjoint ⟨y, hy⟩) (ei : CDHilbert W) =
          starRingEnd ℂ ((H.adjoint ⟨y, hy⟩) i) := by
        simpa [ei] using inner_single_right_l2 (H.adjoint ⟨y, hy⟩) i 1
      have hHei : H ei = lp.single (E := fun _ : CDIndex W => ℂ) 2 i ((i.1 : ℝ) : ℂ) := by
        have h1 := cdHamiltonian_single W i 1
        simpa [H, ei, ← lp.single_smul] using h1
      have hrhs : inner ℂ y (H ei) = ((i.1 : ℝ) : ℂ) * starRingEnd ℂ (y i) := by
        rw [hHei]
        exact inner_single_right_l2 y i ((i.1 : ℝ) : ℂ)
      have heq : starRingEnd ℂ ((H.adjoint ⟨y, hy⟩) i) =
          ((i.1 : ℝ) : ℂ) * starRingEnd ℂ (y i) := by
        rw [← hlhs, ← hrhs, hadj]
      have hconj := congrArg (starRingEnd ℂ) heq
      simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_mul,
        Complex.conj_ofReal] at hconj
      exact hconj.symm
    change Memℓp (fun i : CDIndex W => ((i.1 : ℝ) : ℂ) * y i) 2
    have hfun : (fun i : CDIndex W => ((i.1 : ℝ) : ℂ) * y i) = ⇑(H.adjoint ⟨y, hy⟩) :=
      funext hcoord
    rw [hfun]
    exact lp.memℓp _
  refine LinearPMap.ext hdom_eq fun x hx1 hx2 => ?_
  exact (hle.2 (x := ⟨x, hx2⟩) (y := ⟨x, hx1⟩) rfl).symm

/-- Unconditional self-adjointness of the concrete prime-side Hamiltonian `weilCDHamiltonian`. -/
theorem weilCDHamiltonian_isSelfAdjoint : IsSelfAdjoint weilCDHamiltonian :=
  cdHamiltonian_isSelfAdjoint weilFormZetaFull

/-! ### Section 3: Exact Resolvent / Functional-Calculus Bridge `(H² + 1/4)⁻¹ = cdResolvent` -/

/-- For every `x : CDHilbert W`, `cdResolvent W x` lies in `cdHamiltonianDomain W`. -/
theorem cdResolvent_mem_cdHamiltonianDomain (W : (ℝ → ℂ) → ℂ) (x : CDHilbert W) :
    cdResolvent W x ∈ cdHamiltonianDomain W := by
  change Memℓp (fun i : CDIndex W => ((i.1 : ℝ) : ℂ) * cdResolvent W x i) 2
  refine memℓp_of_norm_le_l2 (x := x) fun i => ?_
  rw [cdResolvent_apply, ← mul_assoc, norm_mul, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have hden : (0 : ℝ) < (1 / 4 : ℝ) + i.1 ^ 2 := by positivity
  have hmul : |i.1 * (1 / ((1 / 4 : ℝ) + i.1 ^ 2))| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((1 / 4 : ℝ) + i.1 ^ 2)), mul_one_div,
      div_le_one hden]
    nlinarith [sq_nonneg (|i.1| - 1 / 2), sq_abs i.1]
  simpa using mul_le_mul_of_nonneg_right hmul (norm_nonneg (x i))

/-- For every `x : CDHilbert W`, `cdHamiltonian W (cdResolvent W x)` again lies in
`cdHamiltonianDomain W` (i.e. `cdResolvent W` maps `CDHilbert W` into `D(H²)`). -/
theorem cdHamiltonian_cdResolvent_mem_cdHamiltonianDomain (W : (ℝ → ℂ) → ℂ) (x : CDHilbert W) :
    cdHamiltonian W ⟨cdResolvent W x, cdResolvent_mem_cdHamiltonianDomain W x⟩ ∈
      cdHamiltonianDomain W := by
  change Memℓp (fun i : CDIndex W =>
    ((i.1 : ℝ) : ℂ) *
      (cdHamiltonian W ⟨cdResolvent W x, cdResolvent_mem_cdHamiltonianDomain W x⟩) i) 2
  refine memℓp_of_norm_le_l2 (x := x) fun i => ?_
  rw [cdHamiltonian_apply, cdResolvent_apply]
  have hrew :
      ((i.1 : ℝ) : ℂ) * (((i.1 : ℝ) : ℂ) * (((1 / ((1 / 4 : ℝ) + i.1 ^ 2) : ℝ) : ℂ) * x i)) =
        (((i.1 ^ 2 / ((1 / 4 : ℝ) + i.1 ^ 2) : ℝ) : ℂ)) * x i := by
    push_cast
    ring
  rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hden : (0 : ℝ) < (1 / 4 : ℝ) + i.1 ^ 2 := by positivity
  have hratio_le : |i.1 ^ 2 / ((1 / 4 : ℝ) + i.1 ^ 2)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one hden]
    linarith
  simpa using mul_le_mul_of_nonneg_right hratio_le (norm_nonneg (x i))

/-- **Exact Resolvent Identity (`(H² + 1/4) ∘ K = I`)**:
For every `x : CDHilbert W`,
`cdHamiltonian W (cdHamiltonian W (cdResolvent W x)) + (1/4) • cdResolvent W x = x`. -/
theorem cdHamiltonian_sq_add_quarter_comp_cdResolvent (W : (ℝ → ℂ) → ℂ) (x : CDHilbert W) :
    cdHamiltonian W
        ⟨cdHamiltonian W ⟨cdResolvent W x, cdResolvent_mem_cdHamiltonianDomain W x⟩,
          cdHamiltonian_cdResolvent_mem_cdHamiltonianDomain W x⟩ +
      ((1 / 4 : ℝ) : ℂ) • cdResolvent W x = x := by
  ext i
  rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    cdHamiltonian_apply, cdHamiltonian_apply, cdResolvent_apply]
  have hden : ((1 / 4 : ℝ) + i.1 ^ 2) ≠ 0 := (by positivity : (0 : ℝ) < (1 / 4 : ℝ) + i.1 ^ 2).ne'
  calc
    ((i.1 : ℝ) : ℂ) * (((i.1 : ℝ) : ℂ) * (((1 / ((1 / 4 : ℝ) + i.1 ^ 2) : ℝ) : ℂ) * x i)) +
        ((1 / 4 : ℝ) : ℂ) * (((1 / ((1 / 4 : ℝ) + i.1 ^ 2) : ℝ) : ℂ) * x i)
      = ((((1 / 4 : ℝ) + i.1 ^ 2 : ℝ) : ℂ) * ((1 / ((1 / 4 : ℝ) + i.1 ^ 2) : ℝ) : ℂ)) * x i := by
          push_cast; ring
    _ = 1 * x i := by
          rw [← Complex.ofReal_mul, mul_one_div_cancel hden, Complex.ofReal_one]
    _ = x i := one_mul _

/-- **Exact Left-Inverse Resolvent Identity (`K ∘ (H² + 1/4) = I` on `D(H²)`)**:
For every `x ∈ D(H)` with `H x ∈ D(H)`,
`cdResolvent W (H (H x) + (1/4) • x) = x`. -/
theorem cdResolvent_comp_cdHamiltonian_sq_add_quarter (W : (ℝ → ℂ) → ℂ)
    (x : (cdHamiltonian W).domain) (hx2 : cdHamiltonian W x ∈ cdHamiltonianDomain W) :
    cdResolvent W (cdHamiltonian W ⟨cdHamiltonian W x, hx2⟩ + ((1 / 4 : ℝ) : ℂ) • (x : CDHilbert W)) =
      (x : CDHilbert W) := by
  ext i
  rw [cdResolvent_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    cdHamiltonian_apply, cdHamiltonian_apply]
  have hden : ((1 / 4 : ℝ) + i.1 ^ 2) ≠ 0 := (by positivity : (0 : ℝ) < (1 / 4 : ℝ) + i.1 ^ 2).ne'
  calc
    ((1 / ((1 / 4 : ℝ) + i.1 ^ 2) : ℝ) : ℂ) *
        (((i.1 : ℝ) : ℂ) * (((i.1 : ℝ) : ℂ) * x.1 i) + ((1 / 4 : ℝ) : ℂ) * x.1 i)
      = (((1 / ((1 / 4 : ℝ) + i.1 ^ 2) : ℝ) : ℂ) * (((1 / 4 : ℝ) + i.1 ^ 2 : ℝ) : ℂ)) * x.1 i := by
          push_cast; ring
    _ = 1 * x.1 i := by
          rw [← Complex.ofReal_mul, one_div_mul_cancel hden, Complex.ofReal_one]
    _ = x.1 i := one_mul _

/-- Concrete specialization of `(H² + 1/4) ∘ K = I` to `weilCDHamiltonian` and `weilCDResolvent`. -/
theorem weilCDHamiltonian_sq_add_quarter_comp_weilCDResolvent (x : CDHilbert weilFormZetaFull) :
    weilCDHamiltonian
        ⟨weilCDHamiltonian
            ⟨weilCDResolvent x, cdResolvent_mem_cdHamiltonianDomain weilFormZetaFull x⟩,
          cdHamiltonian_cdResolvent_mem_cdHamiltonianDomain weilFormZetaFull x⟩ +
      ((1 / 4 : ℝ) : ℂ) • weilCDResolvent x = x :=
  cdHamiltonian_sq_add_quarter_comp_cdResolvent weilFormZetaFull x

/-! ### Section 4: Exact Point Spectrum, Multiplicity & Spectral Completeness -/

private theorem cdHamiltonian_mem_ker_iff (W : (ℝ → ℂ) → ℂ) (γ : ℂ)
    (x : (cdHamiltonian W).domain) :
    x ∈ LinearMap.ker ((cdHamiltonian W).toFun - γ • (cdHamiltonian W).domain.subtype) ↔
      ∀ i : CDIndex W, ((i.1 : ℝ) : ℂ) ≠ γ → x.1 i = 0 := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype,
    sub_eq_zero]
  constructor
  · intro hx i hgi
    have hcoord : ((i.1 : ℝ) : ℂ) * x.1 i = γ * x.1 i :=
      congrArg (fun f : CDHilbert W => f i) hx
    have hsub : (((i.1 : ℝ) : ℂ) - γ) * x.1 i = 0 := by linear_combination hcoord
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hgi)
  · intro hx
    ext i
    change ((i.1 : ℝ) : ℂ) * x.1 i = γ * x.1 i
    by_cases hgi : ((i.1 : ℝ) : ℂ) = γ
    · rw [hgi]
    · rw [hx i hgi, mul_zero, mul_zero]

private theorem cdHamiltonian_ker_finrank_of_finite (W : (ℝ → ℂ) → ℂ) (γ : ℂ)
    (hfin : {i : CDIndex W | ((i.1 : ℝ) : ℂ) = γ}.Finite) :
    Module.finrank ℂ
      (LinearMap.ker ((cdHamiltonian W).toFun - γ • (cdHamiltonian W).domain.subtype)) =
      hfin.toFinset.card := by
  classical
  let F : Finset (CDIndex W) := hfin.toFinset
  let V := LinearMap.ker ((cdHamiltonian W).toFun - γ • (cdHamiltonian W).domain.subtype)
  let e : V ≃ₗ[ℂ] (F → ℂ) :=
    { toFun := fun x i => x.1.1 i.1
      map_add' := fun _ _ => by ext i; rfl
      map_smul' := fun _ _ => by ext i; rfl
      invFun := fun f =>
        ⟨⟨∑ i : F, lp.single (E := fun _ : CDIndex W => ℂ) 2 i.1 (f i),
          Submodule.sum_mem _ fun i _ => single_mem_cdHamiltonianDomain W i.1 (f i)⟩, by
          rw [cdHamiltonian_mem_ker_iff]
          intro j hgj
          rw [sum_lp_apply]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hji : j ≠ i.1 := by
            intro hEq
            have hi : ((i.1.1 : ℝ) : ℂ) = γ := hfin.mem_toFinset.mp i.2
            exact hgj (hEq ▸ hi)
          exact lp.single_apply_ne (E := fun _ : CDIndex W => ℂ) 2 i.1 (f i) hji⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply Subtype.ext
        ext j
        change (∑ i : F, lp.single (E := fun _ : CDIndex W => ℂ) 2 i.1 (x.1.1 i.1)) j = x.1.1 j
        rw [sum_lp_apply]
        by_cases hj : j ∈ F
        · rw [Finset.sum_eq_single (⟨j, hj⟩ : F)]
          · simp
          · intro i _ hij
            have hji : j ≠ i.1 := fun hEq => hij (Subtype.ext hEq.symm)
            exact lp.single_apply_ne (E := fun _ : CDIndex W => ℂ) 2 i.1 _ hji
          · intro hnot
            exact absurd (Finset.mem_univ (⟨j, hj⟩ : F)) hnot
        · have hgj : ((j.1 : ℝ) : ℂ) ≠ γ := fun hEq => hj (hfin.mem_toFinset.mpr hEq)
          rw [(cdHamiltonian_mem_ker_iff W γ x.1).mp x.2 j hgj]
          refine Finset.sum_eq_zero fun i _ => ?_
          exact lp.single_apply_ne (E := fun _ : CDIndex W => ℂ) 2 i.1 _
            (fun hEq => hj (hEq ▸ i.2))
      right_inv := fun f => by
        ext j
        change (∑ i : F, lp.single (E := fun _ : CDIndex W => ℂ) 2 i.1 (f i)) j.1 = f j
        rw [sum_lp_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          have hji : j.1 ≠ i.1 := fun hEq => hij (Subtype.ext hEq.symm)
          exact lp.single_apply_ne (E := fun _ : CDIndex W => ℂ) 2 i.1 (f i) hji
        · intro hnot
          exact absurd (Finset.mem_univ j) hnot }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

/-- Unconditional point-spectrum characterization of `cdHamiltonian W` in terms of `cdMass W`. -/
theorem cdHamiltonian_hasEigenvalue_iff_floor (W : (ℝ → ℂ) → ℂ) (γ : ℂ) :
    (∃ x : (cdHamiltonian W).domain, x ≠ 0 ∧ cdHamiltonian W x = γ • (x : CDHilbert W)) ↔
      ∃ r : ℝ, γ = (r : ℂ) ∧ 0 < Nat.floor (cdMass W r) := by
  classical
  constructor
  · rintro ⟨x, hx0, hHx⟩
    have hxker : x ∈ LinearMap.ker
        ((cdHamiltonian W).toFun - γ • (cdHamiltonian W).domain.subtype) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype,
        sub_eq_zero]
      exact hHx
    have hex : ∃ i : CDIndex W, x.1 i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx0 (Subtype.ext (by ext i; exact hall i))
    rcases hex with ⟨i, hxi⟩
    have hgi : ((i.1 : ℝ) : ℂ) = γ := by
      by_contra hne
      exact hxi ((cdHamiltonian_mem_ker_iff W γ x).mp hxker i hne)
    exact ⟨i.1, hgi.symm, Fin.pos i.2⟩
  · rintro ⟨r, rfl, hpos⟩
    let i : CDIndex W := ⟨r, ⟨0, hpos⟩⟩
    refine ⟨⟨lp.single (E := fun _ : CDIndex W => ℂ) 2 i 1,
      single_mem_cdHamiltonianDomain W i 1⟩, ?_, ?_⟩
    · intro h0
      have hval := congrArg (fun x : (cdHamiltonian W).domain => x.1 i) h0
      simp at hval
    · simpa [i] using cdHamiltonian_single W i 1

open scoped Classical in
/-- Unconditional eigenspace dimension of `cdHamiltonian W` for every `γ : ℂ`. -/
theorem cdHamiltonian_eigenspace_finrank_eq_floor (W : (ℝ → ℂ) → ℂ) (γ : ℂ) :
    Module.finrank ℂ
      (LinearMap.ker ((cdHamiltonian W).toFun - γ • (cdHamiltonian W).domain.subtype)) =
      if γ.im = 0 then Nat.floor (cdMass W γ.re) else 0 := by
  by_cases hγ : γ.im = 0
  · simp only [hγ, ↓reduceIte]
    have hγeq : ((γ.re : ℝ) : ℂ) = γ := Complex.ext (by simp) (by simp [hγ])
    let eγ : {i : CDIndex W // ((i.1 : ℝ) : ℂ) = γ} ≃ Fin (Nat.floor (cdMass W γ.re)) :=
      { toFun := fun i =>
          Fin.cast (congrArg (fun r : ℝ => Nat.floor (cdMass W r))
            (Complex.ofReal_injective (i.2.trans hγeq.symm))) i.1.2
        invFun := fun k => ⟨⟨γ.re, k⟩, hγeq⟩
        left_inv := fun i => by
          apply Subtype.ext
          rcases i with ⟨⟨r, k⟩, hr⟩
          have hrEq : r = γ.re := Complex.ofReal_injective (hr.trans hγeq.symm)
          subst hrEq
          rfl
        right_inv := fun k => by
          apply Fin.ext
          rfl }
    have hfin : {i : CDIndex W | ((i.1 : ℝ) : ℂ) = γ}.Finite := by
      have : Finite {i : CDIndex W // ((i.1 : ℝ) : ℂ) = γ} := Finite.of_equiv _ eγ.symm
      exact Set.toFinite _
    rw [cdHamiltonian_ker_finrank_of_finite W γ hfin]
    let : Fintype {i : CDIndex W // ((i.1 : ℝ) : ℂ) = γ} := Fintype.ofEquiv _ eγ.symm
    calc
      hfin.toFinset.card = Fintype.card {i : CDIndex W // ((i.1 : ℝ) : ℂ) = γ} := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun x => ⟨x.1, hfin.mem_toFinset.mp x.2⟩
            invFun := fun x => ⟨x.1, hfin.mem_toFinset.mpr x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      _ = Fintype.card (Fin (Nat.floor (cdMass W γ.re))) := Fintype.card_congr eγ
      _ = Nat.floor (cdMass W γ.re) := Fintype.card_fin _
  · simp only [hγ, ↓reduceIte]
    have hempty : {i : CDIndex W | ((i.1 : ℝ) : ℂ) = γ} = ∅ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hEq
      have him := congrArg Complex.im hEq
      simp at him
      exact hγ him.symm
    have hfin : {i : CDIndex W | ((i.1 : ℝ) : ℂ) = γ}.Finite := by
      rw [hempty]
      exact Set.finite_empty
    rw [cdHamiltonian_ker_finrank_of_finite W γ hfin]
    have hcard : hfin.toFinset = ∅ := by
      ext i
      simp [hempty]
    rw [hcard, Finset.card_empty]

/-- **Exact Point Spectrum of `cdHamiltonian W`**:
Under the discrete spectral-representation hypotheses `(hfin, hsumm, hspec)`, the point eigenvalues
of `cdHamiltonian W` are precisely the signed real frequencies `(r : ℂ)` with `0 < m r`. -/
theorem cdHamiltonian_hasEigenvalue_iff {W : (ℝ → ℂ) → ℂ} {m : ℝ → ℕ}
    (hfin : ∀ B : ℝ, ({r : ℝ | |r| ≤ B ∧ 0 < m r}).Finite)
    (hsumm : Summable (fun r : ℝ => (m r : ℝ) / (1 + r ^ 2)))
    (hspec : ∀ f : ℝ → ℂ, IsCc2Test f → (W f).re = ∑' r : ℝ, (m r : ℝ) * ‖fourierEval f r‖ ^ 2) :
    ∀ γ : ℂ,
      (∃ x : (cdHamiltonian W).domain, x ≠ 0 ∧ cdHamiltonian W x = γ • (x : CDHilbert W)) ↔
        ∃ r : ℝ, γ = (r : ℂ) ∧ 0 < m r := by
  intro γ
  rw [cdHamiltonian_hasEigenvalue_iff_floor W γ]
  constructor
  · rintro ⟨r, hγ, hpos⟩
    rw [cdMass_eq_atom_weight hfin hsumm hspec r, Nat.floor_natCast] at hpos
    exact ⟨r, hγ, hpos⟩
  · rintro ⟨r, hγ, hpos⟩
    refine ⟨r, hγ, ?_⟩
    rw [cdMass_eq_atom_weight hfin hsumm hspec r, Nat.floor_natCast]
    exact hpos

open scoped Classical in
/-- **Exact Integer Eigenspace Multiplicity of `cdHamiltonian W`**:
Under the discrete spectral-representation hypotheses `(hfin, hsumm, hspec)`, for every `γ : ℂ`,
the eigenspace `ker (H_W - γ I)` has complex dimension `m γ.re` when `γ.im = 0` and `0` otherwise
(resolving `+γ` vs. `-γ` with exact sign and exact integer multiplicity). -/
theorem cdHamiltonian_eigenspace_finrank {W : (ℝ → ℂ) → ℂ} {m : ℝ → ℕ}
    (hfin : ∀ B : ℝ, ({r : ℝ | |r| ≤ B ∧ 0 < m r}).Finite)
    (hsumm : Summable (fun r : ℝ => (m r : ℝ) / (1 + r ^ 2)))
    (hspec : ∀ f : ℝ → ℂ, IsCc2Test f → (W f).re = ∑' r : ℝ, (m r : ℝ) * ‖fourierEval f r‖ ^ 2) :
    ∀ γ : ℂ,
      Module.finrank ℂ
        (LinearMap.ker ((cdHamiltonian W).toFun - γ • (cdHamiltonian W).domain.subtype)) =
        if γ.im = 0 then m γ.re else 0 := by
  intro γ
  rw [cdHamiltonian_eigenspace_finrank_eq_floor W γ,
    cdMass_eq_atom_weight hfin hsumm hspec γ.re, Nat.floor_natCast]

/-- **Spectral Completeness (Pure Point Spectrum, No Continuous Spectrum)**:
Unconditionally for every functional `W`, the eigenvectors of `cdHamiltonian W` span a dense
subspace of `CDHilbert W` (every standard basis vector `lp.single 2 i 1` is an eigenvector with
eigenvalue `(i.1 : ℂ)`). -/
theorem cdHamiltonian_dense_eigenvector_span (W : (ℝ → ℂ) → ℂ) :
    Dense ((Submodule.span ℂ
      {v : CDHilbert W |
        ∃ (x : (cdHamiltonian W).domain) (γ : ℂ),
          (x : CDHilbert W) = v ∧ v ≠ 0 ∧ cdHamiltonian W x = γ • v} :
      Submodule ℂ (CDHilbert W)) : Set (CDHilbert W)) := by
  classical
  refine dense_of_single_mem_l2 _ fun i => Submodule.subset_span ?_
  refine ⟨⟨lp.single (E := fun _ : CDIndex W => ℂ) 2 i 1,
    single_mem_cdHamiltonianDomain W i 1⟩, ((i.1 : ℝ) : ℂ), rfl, ?_, ?_⟩
  · intro h0
    have hval := congrArg (fun f : CDHilbert W => f i) h0
    simp at hval
  · exact cdHamiltonian_single W i 1

/-- Concrete specialization of eigenvector-span density to `weilCDHamiltonian`. -/
theorem weilCDHamiltonian_dense_eigenvector_span :
    Dense ((Submodule.span ℂ
      {v : CDHilbert weilFormZetaFull |
        ∃ (x : weilCDHamiltonian.domain) (γ : ℂ),
          (x : CDHilbert weilFormZetaFull) = v ∧ v ≠ 0 ∧ weilCDHamiltonian x = γ • v} :
      Submodule ℂ (CDHilbert weilFormZetaFull)) : Set (CDHilbert weilFormZetaFull)) :=
  cdHamiltonian_dense_eigenvector_span weilFormZetaFull

end CDHamiltonian

end HilbertPolya
