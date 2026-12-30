import ModularEndpoint.ZetaScatteringInner
import ModularEndpoint.HardyModelSpace
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic

/-!
# Actual Unbounded Normal Endpoint Operator `N = H + i C` & True Two-Sided Resolvents (`ModularEndpoint`, Thm. 1.1, Cor. 1.2 & Prop. 6.2)

This module upgrades Construction III (`ModularEndpoint`, Hexagon `2612.07064v2`) from bounded
pseudo-resolvents (`CoupledModularEndpointModel`) to the **actual unbounded normal operator**
`N = H + i C` with exact maximal domain, true two-sided resolvents, strong kernel exclusion,
exact RH self-adjointness criterion, sharpened `e^{-u/2}` wall under `C = 0`, and a non-trivial
concrete Hardy-model witness:

1. **Maximal-Domain Unbounded Diagonal Operators (`unboundedDiagOp`):**
   On `ZeroSpace ι = ℓ²(ι, ℂ)`, for any weight `w : ι → ℂ`, defines `unboundedDiagOp w` on
   `diagDomain w = {x | Memℓp (fun k => w k * x k) 2}`, proving:
   - `Dense (unboundedDiagOp w).domain`;
   - **Exact adjoint:** `(unboundedDiagOp w).adjoint = unboundedDiagOp (fun k => star (w k))`;
   - **Exact self-adjointness criterion:** `IsSelfAdjoint (unboundedDiagOp w) ↔ ∀ k, star (w k) = w k`;
   - **Exact normality:** `(unboundedDiagOp w).adjoint.domain = (unboundedDiagOp w).domain` and
     `‖(unboundedDiagOp w).adjoint x‖ = ‖unboundedDiagOp w x‖` for every `x` in the domain.
2. **Unbounded Normal Endpoint `N = H + i C` (`endpointH`, `endpointN`):**
   For any family of critical-strip zeros `ρ : ι → ℂ` (`0 ≤ (ρ k).re ≤ 1`):
   - `endpointH ρ` (`w k = -(ρ k).im`, matching `Re(scatteringEig (ρ k)) = -(ρ k).im`) is **self-adjoint** (`IsSelfAdjoint`);
   - `endpointN ρ` (`w k = scatteringEig (ρ k)`) has **exact domain equality**
     `endpointN.domain = endpointH.domain`, satisfies `endpointN x = endpointH x + I • defectOp x`,
     is **normal** (`N† = H - i C` on the same domain with `‖N† x‖ = ‖N x‖`), and obeys the
     **exact RH equivalence (`Corollary 1.2`)**:
     `IsSelfAdjoint (endpointN ρ) ↔ defectOp ρ hstrip = 0 ↔ ∀ k, (ρ k).re = 1 / 2`;
   - **Exact Two-Sided True Resolvent on `{z | 1 ≤ |z.im|}`:**
     `endpointResolvent ρ hstrip z` satisfies BOTH `(N - z I) R(z) y = y` for every `y` AND
     `R(z) (N - z I) x = x` for every `x ∈ Dom N` (closing the pseudo-resolvent / empty-`resDomain`
     loophole!);
   - **Exact Strong Kernel Exclusion (`Prop. 6.2 Step 4`):**
     For every `x : ZeroSpace ι`, `(-i t_n) • R(i t_n) x → x` along `t_n = n + 2 → +∞`;
   - **Sharpened `e^{-u/2}` Essential-Norm Wall under RH (`C = 0`):**
     When `defectOp ρ hstrip = 0`, `e^{-u/2} ≤ ‖S - (endpointSemigroup u + F)‖` for every `F` in
     the closure of finite-rank operators.
3. **Pulled-Back Unbounded Normal Endpoint on `K` (`UnboundedModularEndpointModel`) & Concrete Non-Zero Witness:**
   Pulls `H`, `C`, `N = H + i C` back to any Hilbert space `K` via `eigUnitary : K ≃ₗᵢ[ℂ] ZeroSpace ι`
   with mandatory non-empty resolvent region `{z : ℂ | 1 ≤ |z.im|}`, proves the full unified
   unbounded theorem `unbounded_modular_endpoint_theorem`, and constructs a **genuinely non-trivial
   inhabitant with `initialOnK ≠ 0`** on `ModelSpace (rightShift 2 ...)` using the concrete
   compressed Lax–Phillips shift adjoint `compressedShiftAdj` from `HardyModelSpace.lean`!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology
open scoped BigOperators InnerProductSpace ENNReal
open ModularEndpoint.EssentialWall
open ModularEndpoint.SpectralEndpoint
open ModularEndpoint.DyadicPathAssembly
open ModularEndpoint.ModelSpaceBridge
open ModularEndpoint.ZetaScatteringInner
open ModularEndpoint.HardyModelSpace

namespace ModularEndpoint.UnboundedNormalEndpoint

section UnboundedDiagonalOperators

variable {ι : Type*}

/-- Maximal domain `Dom(M_w) = {x ∈ ℓ²(ι, ℂ) | (w k * x k) ∈ ℓ²(ι, ℂ)}`. -/
def diagDomain (w : ι → ℂ) : Submodule ℂ (ZeroSpace ι) where
  carrier := {x : ZeroSpace ι | Memℓp (fun k => w k * x k) 2}
  add_mem' := fun {x y} hx hy => by
    change Memℓp (fun k => w k * (x k + y k)) 2
    have hfun : (fun k => w k * (x k + y k)) = (fun k => w k * x k) + (fun k => w k * y k) :=
      funext fun k => mul_add (w k) (x k) (y k)
    rw [hfun]
    exact hx.add hy
  zero_mem' := by
    change Memℓp (fun k : ι => w k * (0 : ℂ)) 2
    have hfun : (fun k : ι => w k * (0 : ℂ)) = ((0 : ZeroSpace ι) : ι → ℂ) :=
      funext fun _ => mul_zero _
    rw [hfun]
    exact lp.memℓp (0 : ZeroSpace ι)
  smul_mem' := fun c {x} hx => by
    change Memℓp (fun k => w k * (c * x k)) 2
    have hfun : (fun k => w k * (c * x k)) = c • (fun k => w k * x k) :=
      funext fun k => by change w k * (c * x k) = c * (w k * x k); ring
    rw [hfun]
    exact hx.const_smul c

/-- Maximal-domain unbounded diagonal multiplication operator `M_w` on `ZeroSpace ι`. -/
noncomputable def unboundedDiagOp (w : ι → ℂ) : ZeroSpace ι →ₗ.[ℂ] ZeroSpace ι where
  domain := diagDomain w
  toFun :=
    { toFun := fun x => ⟨fun k => w k * x.1 k, x.2⟩
      map_add' := fun x y => by ext k; exact mul_add (w k) (x.1 k) (y.1 k)
      map_smul' := fun c x => by
        ext k
        change w k * (c * x.1 k) = c * (w k * x.1 k)
        ring }

@[simp]
lemma unboundedDiagOp_apply (w : ι → ℂ) (x : (unboundedDiagOp w).domain) (k : ι) :
    unboundedDiagOp w x k = w k * x.1 k := rfl

lemma single_mem_diagDomain [DecidableEq ι] (w : ι → ℂ) (k : ι) (c : ℂ) :
    lp.single (E := fun _ : ι => ℂ) 2 k c ∈ diagDomain w := by
  change Memℓp (fun j => w j * lp.single (E := fun _ : ι => ℂ) 2 k c j) 2
  have h1 : (fun j => w j * lp.single (E := fun _ : ι => ℂ) 2 k c j) =
      (lp.single (E := fun _ : ι => ℂ) 2 k (w k * c) : ι → ℂ) := by
    funext j
    by_cases hjk : j = k
    · subst hjk; simp [lp.single_apply]
    · simp [lp.single_apply, hjk]
  rw [h1]
  exact lp.memℓp _

/-- Every maximal-domain unbounded diagonal operator is densely defined. -/
theorem unboundedDiagOp_dense (w : ι → ℂ) :
    Dense ((unboundedDiagOp w).domain : Set (ZeroSpace ι)) := by
  classical
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro x hx
  ext k
  have hmem : lp.single (E := fun _ : ι => ℂ) 2 k (1 : ℂ) ∈ (unboundedDiagOp w).domain :=
    single_mem_diagDomain w k 1
  have h0 := (Submodule.mem_orthogonal _ x).mp hx _ hmem
  rw [lp.inner_single_left] at h0
  simpa [RCLike.inner_apply] using h0

/-- **Exact Adjoint of Maximal-Domain Diagonal Operator:**
`(unboundedDiagOp w).adjoint = unboundedDiagOp (fun k => starRingEnd ℂ (w k))`. -/
theorem unboundedDiagOp_adjoint (w : ι → ℂ) :
    (unboundedDiagOp w).adjoint = unboundedDiagOp (fun k => (starRingEnd ℂ) (w k)) := by
  classical
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (unboundedDiagOp_dense w)]
  ext ⟨x, y⟩
  rw [Submodule.mem_adjoint_iff, LinearPMap.mem_graph_iff]
  constructor
  · intro hadj
    have hcoord : ∀ k : ι, y k = (starRingEnd ℂ) (w k) * x k := by
      intro k
      let ek : (unboundedDiagOp w).domain :=
        ⟨lp.single (E := fun _ : ι => ℂ) 2 k (1 : ℂ), single_mem_diagDomain w k 1⟩
      have hmem : (ek.1, unboundedDiagOp w ek) ∈ (unboundedDiagOp w).graph := by
        rw [LinearPMap.mem_graph_iff]
        exact ⟨ek, rfl, rfl⟩
      have h1 := sub_eq_zero.mp (hadj ek.1 (unboundedDiagOp w ek) hmem)
      have hwk : unboundedDiagOp w ek = lp.single (E := fun _ : ι => ℂ) 2 k (w k) := by
        ext j
        change w j * lp.single (E := fun _ : ι => ℂ) 2 k (1 : ℂ) j = _
        by_cases hjk : j = k
        · subst hjk; simp [lp.single_apply]
        · simp [lp.single_apply, hjk]
      rw [hwk, lp.inner_single_left, lp.inner_single_left] at h1
      simpa [ek, RCLike.inner_apply, mul_comm] using h1.symm
    have hx_mem : x ∈ (unboundedDiagOp (fun k => (starRingEnd ℂ) (w k))).domain := by
      change Memℓp (fun k => (starRingEnd ℂ) (w k) * x k) 2
      have hfun : (fun k => (starRingEnd ℂ) (w k) * x k) = (y : ι → ℂ) := by
        funext k; exact (hcoord k).symm
      rw [hfun]
      exact lp.memℓp y
    refine ⟨⟨x, hx_mem⟩, rfl, ?_⟩
    ext k
    exact (hcoord k).symm
  · rintro ⟨⟨x', hx'⟩, rfl, rfl⟩ a b hab
    rw [LinearPMap.mem_graph_iff] at hab
    rcases hab with ⟨z, rfl, rfl⟩
    apply sub_eq_zero.mpr
    rw [lp.inner_eq_tsum (𝕜 := ℂ), lp.inner_eq_tsum (𝕜 := ℂ)]
    refine tsum_congr fun k => ?_
    simp only [unboundedDiagOp_apply, RCLike.inner_apply, map_mul]
    ring

/-- **Exact Self-Adjointness Criterion:** `IsSelfAdjoint (unboundedDiagOp w) ↔ ∀ k, star (w k) = w k`. -/
theorem unboundedDiagOp_isSelfAdjoint_iff (w : ι → ℂ) :
    IsSelfAdjoint (unboundedDiagOp w) ↔ ∀ k : ι, (starRingEnd ℂ) (w k) = w k := by
  classical
  rw [LinearPMap.isSelfAdjoint_def, unboundedDiagOp_adjoint]
  constructor
  · intro heq k
    have hmem : lp.single (E := fun _ : ι => ℂ) 2 k (1 : ℂ) ∈ (unboundedDiagOp w).domain :=
      single_mem_diagDomain w k 1
    have hmem' : lp.single (E := fun _ : ι => ℂ) 2 k (1 : ℂ) ∈
        (unboundedDiagOp (fun j => (starRingEnd ℂ) (w j))).domain :=
      single_mem_diagDomain _ k 1
    have hgr := congrArg LinearPMap.graph heq
    have hpair : (lp.single (E := fun _ : ι => ℂ) 2 k (1 : ℂ),
        unboundedDiagOp (fun j => (starRingEnd ℂ) (w j)) ⟨_, hmem'⟩) ∈ (unboundedDiagOp w).graph := by
      rw [← hgr, LinearPMap.mem_graph_iff]
      exact ⟨⟨_, hmem'⟩, rfl, rfl⟩
    rw [LinearPMap.mem_graph_iff] at hpair
    rcases hpair with ⟨z, hz1, hz2⟩
    have hzk : z = ⟨lp.single (E := fun _ : ι => ℂ) 2 k (1 : ℂ), hmem⟩ := Subtype.ext hz1
    subst hzk
    have hk := congrArg (fun v : ZeroSpace ι => v k) hz2
    simpa [unboundedDiagOp_apply, lp.single_apply] using hk.symm
  · intro hreal
    have hfun : (fun k => (starRingEnd ℂ) (w k)) = w := funext hreal
    rw [hfun]

/-- **Exact Unbounded Normality (`Dom M_w† = Dom M_w` and `‖M_w† x‖ = ‖M_w x‖`):** -/
theorem unboundedDiagOp_isNormal (w : ι → ℂ) :
    (unboundedDiagOp w).adjoint.domain = (unboundedDiagOp w).domain ∧
    ∀ x : (unboundedDiagOp w).domain,
      ‖(unboundedDiagOp w).adjoint ⟨x.1, by
        rw [unboundedDiagOp_adjoint]
        change Memℓp (fun k => (starRingEnd ℂ) (w k) * x.1 k) 2
        have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
        rw [memℓp_gen_iff h2]
        have hx := (memℓp_gen_iff h2).mp x.2
        refine hx.congr fun k => ?_
        rw [norm_mul, norm_mul, Complex.norm_conj]⟩‖ =
      ‖unboundedDiagOp w x‖ := by
  have hdom : (unboundedDiagOp w).adjoint.domain = (unboundedDiagOp w).domain := by
    rw [unboundedDiagOp_adjoint]
    ext x
    change Memℓp (fun k => (starRingEnd ℂ) (w k) * x k) 2 ↔ Memℓp (fun k => w k * x k) 2
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [memℓp_gen_iff h2, memℓp_gen_iff h2]
    exact summable_congr fun k => by rw [norm_mul, norm_mul, Complex.norm_conj]
  refine ⟨hdom, fun x => ?_⟩
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hsq : ∀ (v : ZeroSpace ι), ‖v‖ ^ 2 = ∑' k : ι, ‖v k‖ ^ 2 := fun v => by
    have h := lp.norm_rpow_eq_tsum h2 v; simpa using h
  have hx_adj : x.1 ∈ (unboundedDiagOp w).adjoint.domain := hdom.symm ▸ x.2
  have hx_star : x.1 ∈ (unboundedDiagOp (fun k => (starRingEnd ℂ) (w k))).domain := by
    rw [← unboundedDiagOp_adjoint]; exact hx_adj
  have hEq_sq : ‖(unboundedDiagOp w).adjoint ⟨x.1, hx_adj⟩‖ ^ 2 = ‖unboundedDiagOp w x‖ ^ 2 := by
    have h1 : (unboundedDiagOp w).adjoint ⟨x.1, hx_adj⟩ =
        unboundedDiagOp (fun k => (starRingEnd ℂ) (w k)) ⟨x.1, hx_star⟩ := by
      have hgr := congrArg LinearPMap.graph (unboundedDiagOp_adjoint w)
      have hmem : (x.1, (unboundedDiagOp w).adjoint ⟨x.1, hx_adj⟩) ∈
          (unboundedDiagOp (fun k => (starRingEnd ℂ) (w k))).graph := by
        rw [← hgr, LinearPMap.mem_graph_iff]
        exact ⟨⟨x.1, hx_adj⟩, rfl, rfl⟩
      rw [LinearPMap.mem_graph_iff] at hmem
      rcases hmem with ⟨z, hz1, hz2⟩
      have hz2' : unboundedDiagOp (fun k => (starRingEnd ℂ) (w k)) z =
          (unboundedDiagOp w).adjoint ⟨x.1, hx_adj⟩ := hz2
      have hzx : z = ⟨x.1, hx_star⟩ := Subtype.ext hz1
      rw [← hz2', hzx]
    rw [h1, hsq, hsq]
    refine tsum_congr fun k => ?_
    simp only [unboundedDiagOp_apply, norm_mul, Complex.norm_conj]
  nlinarith [norm_nonneg ((unboundedDiagOp w).adjoint ⟨x.1, hx_adj⟩), norm_nonneg (unboundedDiagOp w x)]

end UnboundedDiagonalOperators

section ConcreteUnboundedNormalEndpoint

variable {ι : Type*}

/-- Canonical non-empty resolvent strip exterior `resExterior := {z : ℂ | 1 ≤ |z.im|}`. -/
def resExterior : Set ℂ := {z : ℂ | 1 ≤ |z.im|}

lemma resExterior_nonempty : resExterior.Nonempty :=
  ⟨Complex.I, by simp [resExterior]⟩

lemma im_mul_mem_resExterior {t : ℝ} (ht : 1 ≤ |t|) : (t : ℂ) * Complex.I ∈ resExterior := by
  simpa [resExterior] using ht

private lemma scatteringEig_split (z : ℂ) :
    scatteringEig z = ((-(z.im) : ℝ) : ℂ) + Complex.I * ((z.re - 1 / 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [scatteringEig_re]
  · simp [scatteringEig_im]

/-- Actual unbounded self-adjoint real part `H` (`H e_k = -γ_k e_k = (Re λ(ρ_k)) e_k`) on `ZeroSpace ι`. -/
noncomputable def endpointH (ρ : ι → ℂ) : ZeroSpace ι →ₗ.[ℂ] ZeroSpace ι :=
  unboundedDiagOp (fun k => ((-(ρ k).im : ℝ) : ℂ))

/-- Actual unbounded normal modular endpoint `N = H + i C` (`N e_k = λ(ρ_k) e_k`) on `ZeroSpace ι`. -/
noncomputable def endpointN (ρ : ι → ℂ) : ZeroSpace ι →ₗ.[ℂ] ZeroSpace ι :=
  unboundedDiagOp (fun k => scatteringEig (ρ k))

/-- `endpointH ρ` is unconditionally self-adjoint on `ZeroSpace ι`. -/
theorem endpointH_isSelfAdjoint (ρ : ι → ℂ) : IsSelfAdjoint (endpointH ρ) :=
  (unboundedDiagOp_isSelfAdjoint_iff _).mpr fun _ => Complex.conj_ofReal _

/-- Exact domain equality `Dom(N) = Dom(H)` (since `C` is bounded with `‖C‖ ≤ 1/2`). -/
theorem endpointN_domain_eq_endpointH_domain (ρ : ι → ℂ)
    (hstrip : ∀ k : ι, 0 ≤ (ρ k).re ∧ (ρ k).re ≤ 1) :
    (endpointN ρ).domain = (endpointH ρ).domain := by
  ext x
  change Memℓp (fun k => scatteringEig (ρ k) * x k) 2 ↔
    Memℓp (fun k => ((-(ρ k).im : ℝ) : ℂ) * x k) 2
  have hCx : Memℓp (fun k => (Complex.I * (((ρ k).re - 1 / 2 : ℝ) : ℂ)) * x k) 2 := by
    have hfun : (fun k => (Complex.I * (((ρ k).re - 1 / 2 : ℝ) : ℂ)) * x k) =
        ((Complex.I • defectOp ρ hstrip x : ZeroSpace ι) : ι → ℂ) := by
      funext k
      change (Complex.I * (((ρ k).re - 1 / 2 : ℝ) : ℂ)) * x k =
        Complex.I * ((((ρ k).re - 1 / 2 : ℝ) : ℂ) * x k)
      ring
    rw [hfun]
    exact lp.memℓp _
  constructor
  · intro hN
    have hfun : (fun k => ((-(ρ k).im : ℝ) : ℂ) * x k) =
        (fun k => scatteringEig (ρ k) * x k) -
          (fun k => (Complex.I * (((ρ k).re - 1 / 2 : ℝ) : ℂ)) * x k) := by
      funext k
      have hsplit := scatteringEig_split (ρ k)
      change ((-(ρ k).im : ℝ) : ℂ) * x k =
        scatteringEig (ρ k) * x k - (Complex.I * (((ρ k).re - 1 / 2 : ℝ) : ℂ)) * x k
      linear_combination -hsplit * x k
    rw [hfun]
    exact hN.sub hCx
  · intro hH
    have hfun : (fun k => scatteringEig (ρ k) * x k) =
        (fun k => ((-(ρ k).im : ℝ) : ℂ) * x k) +
          (fun k => (Complex.I * (((ρ k).re - 1 / 2 : ℝ) : ℂ)) * x k) := by
      funext k
      have hsplit := scatteringEig_split (ρ k)
      change scatteringEig (ρ k) * x k =
        ((-(ρ k).im : ℝ) : ℂ) * x k + (Complex.I * (((ρ k).re - 1 / 2 : ℝ) : ℂ)) * x k
      linear_combination hsplit * x k
    rw [hfun]
    exact hH.add hCx

/-- Exact additive decomposition `N x = H x + i • C x` on `Dom(N) = Dom(H)`. -/
theorem endpointN_eq_H_add_I_smul_C (ρ : ι → ℂ)
    (hstrip : ∀ k : ι, 0 ≤ (ρ k).re ∧ (ρ k).re ≤ 1)
    (x : (endpointN ρ).domain) :
    endpointN ρ x =
      endpointH ρ ⟨x.1, (endpointN_domain_eq_endpointH_domain ρ hstrip) ▸ x.2⟩ +
        Complex.I • defectOp ρ hstrip x.1 := by
  ext k
  change scatteringEig (ρ k) * x.1 k =
    ((-(ρ k).im : ℝ) : ℂ) * x.1 k + Complex.I * ((((ρ k).re - 1 / 2 : ℝ) : ℂ) * x.1 k)
  have hsplit := scatteringEig_split (ρ k)
  linear_combination hsplit * x.1 k

/-- **Exact Unbounded Self-Adjointness ↔ RH Criterion (`ModularEndpoint`, Corollary 1.2):**
`IsSelfAdjoint (endpointN ρ) ↔ defectOp ρ hstrip = 0 ↔ ∀ k, (ρ k).re = 1 / 2`. -/
theorem endpointN_isSelfAdjoint_iff (ρ : ι → ℂ)
    (hstrip : ∀ k : ι, 0 ≤ (ρ k).re ∧ (ρ k).re ≤ 1) :
    (IsSelfAdjoint (endpointN ρ) ↔ defectOp ρ hstrip = 0) ∧
    (IsSelfAdjoint (endpointN ρ) ↔ ∀ k : ι, (ρ k).re = 1 / 2) := by
  have h1 : IsSelfAdjoint (endpointN ρ) ↔ ∀ k : ι, (ρ k).re = 1 / 2 := by
    rw [endpointN, unboundedDiagOp_isSelfAdjoint_iff]
    refine forall_congr' fun k => ?_
    rw [Complex.conj_eq_iff_im, scatteringEig_im_eq_zero_iff]
  exact ⟨h1.trans (defectOp_eq_zero_iff_critical_line ρ hstrip).symm, h1⟩

/-- Uniform denominator lower bound `1 / 2 ≤ ‖scatteringEig (ρ k) - z‖` for `z ∈ resExterior`. -/
lemma norm_scatteringEig_sub_ge_half {ρ : ℂ} (hstrip : 0 ≤ ρ.re ∧ ρ.re ≤ 1)
    {z : ℂ} (hz : z ∈ resExterior) :
    (1 / 2 : ℝ) ≤ ‖scatteringEig ρ - z‖ := by
  have him_sc : |(scatteringEig ρ).im| ≤ 1 / 2 := by
    rw [scatteringEig_im, abs_le]
    constructor <;> linarith
  have hz' : 1 ≤ |z.im| := hz
  have him_diff : (1 / 2 : ℝ) ≤ |(scatteringEig ρ - z).im| := by
    rw [Complex.sub_im]
    have htri := abs_sub_abs_le_abs_sub z.im (scatteringEig ρ).im
    rw [abs_sub_comm] at htri
    linarith
  exact le_trans him_diff (Complex.abs_im_le_norm _)

lemma norm_scatteringEig_sub_inv_le_two {ρ : ℂ} (hstrip : 0 ≤ ρ.re ∧ ρ.re ≤ 1)
    {z : ℂ} (hz : z ∈ resExterior) :
    ‖(scatteringEig ρ - z)⁻¹‖ ≤ (2 : ℝ) := by
  rw [norm_inv]
  have hge := norm_scatteringEig_sub_ge_half hstrip hz
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  linarith

/-- Concrete resolvent operator `R_N(z) = (N - z I)⁻¹` on `ZeroSpace ι` for `z ∈ resExterior`. -/
noncomputable def endpointResolvent (ρ : ι → ℂ)
    (hstrip : ∀ k : ι, 0 ≤ (ρ k).re ∧ (ρ k).re ≤ 1)
    (z : ℂ) (hz : z ∈ resExterior) :
    ZeroSpace ι →L[ℂ] ZeroSpace ι :=
  diagOp (fun k => (scatteringEig (ρ k) - z)⁻¹) 2 (by norm_num)
    (fun k => norm_scatteringEig_sub_inv_le_two (hstrip k) hz)

/-- **Exact Two-Sided True Resolvent Laws (`(N - z I) R_N(z) = I` and `R_N(z) (N - z I) = I` on `Dom N`):**
Eliminates any pseudo-resolvent / `0⁻¹ = 0` degeneracy on `resExterior`. -/
theorem endpointResolvent_two_sided (ρ : ι → ℂ)
    (hstrip : ∀ k : ι, 0 ≤ (ρ k).re ∧ (ρ k).re ≤ 1)
    (z : ℂ) (hz : z ∈ resExterior) :
    (∀ y : ZeroSpace ι,
      ∃ hy : endpointResolvent ρ hstrip z hz y ∈ (endpointN ρ).domain,
        endpointN ρ ⟨endpointResolvent ρ hstrip z hz y, hy⟩ - z • endpointResolvent ρ hstrip z hz y = y) ∧
    (∀ x : (endpointN ρ).domain,
      endpointResolvent ρ hstrip z hz (endpointN ρ x - z • x.1) = x.1) := by
  have hne : ∀ k : ι, scatteringEig (ρ k) - z ≠ 0 := fun k h0 => by
    have hge := norm_scatteringEig_sub_ge_half (hstrip k) hz
    rw [h0, norm_zero] at hge
    norm_num at hge
  constructor
  · intro y
    have hy : endpointResolvent ρ hstrip z hz y ∈ (endpointN ρ).domain := by
      change Memℓp (fun k => scatteringEig (ρ k) * ((scatteringEig (ρ k) - z)⁻¹ * y k)) 2
      have h1 : (fun k => scatteringEig (ρ k) * ((scatteringEig (ρ k) - z)⁻¹ * y k)) =
          fun k => y k + z * ((scatteringEig (ρ k) - z)⁻¹ * y k) := by
        funext k
        have hnk := hne k
        field_simp [hnk]
        ring
      rw [h1]
      exact (lp.memℓp y).add ((lp.memℓp (endpointResolvent ρ hstrip z hz y)).const_smul z)
    refine ⟨hy, ?_⟩
    ext k
    change scatteringEig (ρ k) * ((scatteringEig (ρ k) - z)⁻¹ * y k) -
      z * ((scatteringEig (ρ k) - z)⁻¹ * y k) = y k
    have hnk := hne k
    field_simp [hnk]
  · intro x
    ext k
    change (scatteringEig (ρ k) - z)⁻¹ * (scatteringEig (ρ k) * x.1 k - z * x.1 k) = x.1 k
    have hnk := hne k
    field_simp [hnk]

private lemma hasSum_ite_finset {ι : Type*} [DecidableEq ι] (F : Finset ι) (f : ι → ℝ) :
    HasSum (fun k : ι => if k ∈ F then f k else 0) (∑ k ∈ F, f k) := by
  induction F using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have h1 : HasSum (fun k : ι => if k = a then f a else 0) (f a) := hasSum_ite_eq a (f a)
    have hadd := h1.add ih
    rw [Finset.sum_insert ha]
    refine hadd.congr_fun fun k => ?_
    by_cases hka : k = a
    · subst hka; simp [ha]
    · by_cases hks : k ∈ s <;> simp [hka, hks]

/-- **Exact Strong Kernel Exclusion (`ModularEndpoint`, Prop. 6.2 Step 4):**
For EVERY `x : ZeroSpace ι`, `(-i t_n) • R_N(i t_n) x → x` in norm along `t_n = n + 2 → +∞`. -/
theorem endpointResolvent_strong_kernel_exclusion (ρ : ι → ℂ)
    (hstrip : ∀ k : ι, 0 ≤ (ρ k).re ∧ (ρ k).re ≤ 1) (x : ZeroSpace ι) :
    Tendsto (fun n : ℕ =>
      let t : ℝ := (n : ℝ) + 2
      let z : ℂ := (t : ℂ) * Complex.I
      (-Complex.I * (t : ℂ)) • endpointResolvent ρ hstrip z
        (im_mul_mem_resExterior (by
          dsimp only [t]
          rw [abs_of_pos (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) n])) x)
      atTop (nhds x) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hsum : Summable (fun k : ι => ‖x k‖ ^ 2) := by
    have h := (lp.memℓp x).summable h2; simpa using h
  -- Directly extract `F : Finset ι` with `∑'_{k ∉ F} ‖x k‖² < ε² / 16`:
  have htail_exists : ∃ F : Finset ι, (∑' k : ι, if k ∈ F then (0 : ℝ) else ‖x k‖ ^ 2) < ε ^ 2 / 16 := by
    have hmem := (Metric.tendsto_nhds.mp hsum.hasSum) (ε ^ 2 / 16) (by positivity)
    change ∀ᶠ F : Finset ι in Filter.atTop,
      dist (∑ k ∈ F, ‖x k‖ ^ 2) (∑' k : ι, ‖x k‖ ^ 2) < ε ^ 2 / 16 at hmem
    rw [Filter.eventually_atTop] at hmem
    obtain ⟨F, hF'⟩ := hmem
    refine ⟨F, ?_⟩
    have hsub := hF' F le_rfl
    have hsplit : (∑' k : ι, ‖x k‖ ^ 2) =
        (∑ k ∈ F, ‖x k‖ ^ 2) + ∑' k : ι, if k ∈ F then (0 : ℝ) else ‖x k‖ ^ 2 := by
      have h1 : HasSum (fun k : ι => if k ∈ F then ‖x k‖ ^ 2 else 0) (∑ k ∈ F, ‖x k‖ ^ 2) :=
        hasSum_ite_finset F (fun k => ‖x k‖ ^ 2)
      have h2_sum : Summable (fun k : ι => if k ∈ F then (0 : ℝ) else ‖x k‖ ^ 2) :=
        Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
          (fun k => by split_ifs <;> simp) hsum
      have hadd := h1.add h2_sum.hasSum
      have hfun : (fun k : ι => (if k ∈ F then ‖x k‖ ^ 2 else 0) +
          (if k ∈ F then (0 : ℝ) else ‖x k‖ ^ 2)) = fun k => ‖x k‖ ^ 2 := by
        funext k; by_cases hk : k ∈ F <;> simp [hk]
      rw [hfun] at hadd
      exact hadd.tsum_eq
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by
      have : 0 ≤ ∑' k : ι, if k ∈ F then (0 : ℝ) else ‖x k‖ ^ 2 := tsum_nonneg fun k => by split_ifs <;> positivity
      linarith)] at hsub
    linarith
  obtain ⟨F0, hF0⟩ := htail_exists
  -- Bound `max_{k ∈ F0} ‖scatteringEig (ρ k)‖`:
  let M : ℝ := 1 + ∑ k ∈ F0, ‖scatteringEig (ρ k)‖
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ k ∈ F0, ‖scatteringEig (ρ k)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp only [M]; linarith
  -- Choose `N` so that for `t = n + 2`, `2 * M / t * ‖x‖ < ε / 2`:
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * M * (‖x‖ + 1) / ε + 2)
  refine ⟨N, fun n hn => ?_⟩
  set t : ℝ := (n : ℝ) + 2
  set z : ℂ := (t : ℂ) * Complex.I
  have ht2 : 2 ≤ t := by dsimp only [t]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz : z ∈ resExterior := im_mul_mem_resExterior (by rw [abs_of_pos (by linarith)]; linarith)
  rw [dist_eq_norm]
  have hsq : ∀ (v : ZeroSpace ι), ‖v‖ ^ 2 = ∑' k : ι, ‖v k‖ ^ 2 := fun v => by
    have h := lp.norm_rpow_eq_tsum h2 v; simpa using h
  -- For every `k : ι`, the coordinate error factor is `scatteringEig (ρ k) / (scatteringEig (ρ k) - i t)`
  -- and has norm `≤ 2` uniformly, and `≤ 2 * M / t` on `F0`!
  have hcoord_err : ∀ k : ι,
      ((-Complex.I * (t : ℂ)) • endpointResolvent ρ hstrip z hz x - x) k =
        (-(scatteringEig (ρ k) * (scatteringEig (ρ k) - z)⁻¹)) * x k := by
    intro k
    change (-Complex.I * (t : ℂ)) * ((scatteringEig (ρ k) - z)⁻¹ * x k) - x k = _
    have hne : scatteringEig (ρ k) - z ≠ 0 := fun h0 => by
      have hge := norm_scatteringEig_sub_ge_half (hstrip k) hz
      rw [h0, norm_zero] at hge; norm_num at hge
    have hz_eq : -Complex.I * (t : ℂ) = -z := by dsimp only [z]; ring
    rw [hz_eq]
    field_simp [hne]
    ring
  have hden_ge : ∀ k : ι, t / 2 ≤ ‖scatteringEig (ρ k) - z‖ := by
    intro k
    have him_sc : |(scatteringEig (ρ k)).im| ≤ 1 / 2 := by
      rw [scatteringEig_im, abs_le]; constructor <;> linarith [(hstrip k).1, (hstrip k).2]
    have him_z : z.im = t := by simp [z]
    have htri := abs_sub_abs_le_abs_sub z.im (scatteringEig (ρ k)).im
    rw [abs_sub_comm, him_z, abs_of_pos (by linarith)] at htri
    have h1 : t / 2 ≤ |(scatteringEig (ρ k) - z).im| := by
      rw [Complex.sub_im, him_z]; linarith
    exact le_trans h1 (Complex.abs_im_le_norm _)
  have hfac_unif : ∀ k : ι, ‖-(scatteringEig (ρ k) * (scatteringEig (ρ k) - z)⁻¹)‖ ≤ 3 := by
    intro k
    -- `1 - (-z)/(λ - z) = λ/(λ - z)`, and `‖z / (λ - z)‖ ≤ t / (t / 2) = 2`, so `‖λ / (λ - z)‖ ≤ 3`:
    have hne : scatteringEig (ρ k) - z ≠ 0 := fun h0 => by
      have hge := hden_ge k; rw [h0, norm_zero] at hge; linarith
    have hid : scatteringEig (ρ k) * (scatteringEig (ρ k) - z)⁻¹ =
        1 + z * (scatteringEig (ρ k) - z)⁻¹ := by
      field_simp [hne]; ring
    rw [norm_neg, hid]
    have hz_norm : ‖z‖ = t := by
      dsimp only [z]; rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    have hinv_le : ‖(scatteringEig (ρ k) - z)⁻¹‖ ≤ 2 / t := by
      rw [norm_inv, inv_le_iff_one_le_mul₀ (by linarith [hden_ge k])]
      have hden := hden_ge k
      have h1 : t / 2 * (2 / t) = 1 := by field_simp [show t ≠ 0 by linarith]
      calc
        (1 : ℝ) = t / 2 * (2 / t) := h1.symm
        _ ≤ ‖scatteringEig (ρ k) - z‖ * (2 / t) := mul_le_mul_of_nonneg_right hden (by positivity)
        _ = (2 / t) * ‖scatteringEig (ρ k) - z‖ := mul_comm _ _
    calc
      ‖1 + z * (scatteringEig (ρ k) - z)⁻¹‖ ≤ ‖(1 : ℂ)‖ + ‖z * (scatteringEig (ρ k) - z)⁻¹‖ := norm_add_le _ _
      _ = 1 + t * ‖(scatteringEig (ρ k) - z)⁻¹‖ := by rw [norm_one, norm_mul, hz_norm]
      _ ≤ 1 + t * (2 / t) := by gcongr
      _ = 3 := by field_simp [show t ≠ 0 by linarith]; ring
  have hfac_fin : ∀ k ∈ F0, ‖-(scatteringEig (ρ k) * (scatteringEig (ρ k) - z)⁻¹)‖ ≤ 2 * M / t := by
    intro k hk
    rw [norm_neg, norm_mul, norm_inv]
    have hMk : ‖scatteringEig (ρ k)‖ ≤ M := by
      have h1 : ‖scatteringEig (ρ k)‖ ≤ ∑ j ∈ F0, ‖scatteringEig (ρ j)‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg _) hk
      dsimp only [M]; linarith
    have hden := hden_ge k
    have hinv : ‖scatteringEig (ρ k) - z‖⁻¹ ≤ 2 / t := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      have : t / 2 * (2 / t) = 1 := by field_simp [show t ≠ 0 by linarith]
      calc
        (1 : ℝ) = t / 2 * (2 / t) := this.symm
        _ ≤ ‖scatteringEig (ρ k) - z‖ * (2 / t) := mul_le_mul_of_nonneg_right hden (by positivity)
        _ = (2 / t) * ‖scatteringEig (ρ k) - z‖ := mul_comm _ _
    calc
      ‖scatteringEig (ρ k)‖ * ‖scatteringEig (ρ k) - z‖⁻¹
          ≤ M * (2 / t) := mul_le_mul hMk hinv (by positivity) hM_pos.le
      _ = 2 * M / t := by ring
  -- Bound the squared norm by splitting over `F0` and `F0ᶜ`:
  have hsum_err : Summable (fun k : ι => ‖((-Complex.I * (t : ℂ)) • endpointResolvent ρ hstrip z hz x - x) k‖ ^ 2) := by
    have h := (lp.memℓp ((-Complex.I * (t : ℂ)) • endpointResolvent ρ hstrip z hz x - x)).summable h2
    simpa using h
  have hbd_sq : ‖(-Complex.I * (t : ℂ)) • endpointResolvent ρ hstrip z hz x - x‖ ^ 2 < ε ^ 2 := by
    rw [hsq]
    have hpt : ∀ k : ι,
        ‖((-Complex.I * (t : ℂ)) • endpointResolvent ρ hstrip z hz x - x) k‖ ^ 2 ≤
          (if k ∈ F0 then (2 * M / t) ^ 2 * ‖x k‖ ^ 2 else 0) +
          (if k ∈ F0 then 0 else 9 * ‖x k‖ ^ 2) := by
      intro k
      rw [hcoord_err k, norm_mul, mul_pow]
      by_cases hk : k ∈ F0
      · simp only [hk, ↓reduceIte, add_zero]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hfac_fin k hk) 2) (sq_nonneg _)
      · simp only [hk, ↓reduceIte, zero_add]
        have h9 : ‖-(scatteringEig (ρ k) * (scatteringEig (ρ k) - z)⁻¹)‖ ^ 2 ≤ 9 := by
          have := hfac_unif k; nlinarith [norm_nonneg (-(scatteringEig (ρ k) * (scatteringEig (ρ k) - z)⁻¹))]
        exact mul_le_mul_of_nonneg_right h9 (sq_nonneg _)
    have hs1 : Summable (fun k : ι => if k ∈ F0 then (2 * M / t) ^ 2 * ‖x k‖ ^ 2 else 0) :=
      (hasSum_ite_finset F0 (fun k => (2 * M / t) ^ 2 * ‖x k‖ ^ 2)).summable
    have hs2 : Summable (fun k : ι => if k ∈ F0 then (0 : ℝ) else 9 * ‖x k‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
        (fun k => by split_ifs <;> simp) (hsum.mul_left 9)
    have hle_sum := hsum_err.tsum_le_tsum hpt (hs1.add hs2)
    rw [hs1.tsum_add hs2] at hle_sum
    have hpart1 : (∑' k : ι, if k ∈ F0 then (2 * M / t) ^ 2 * ‖x k‖ ^ 2 else 0) ≤
        (2 * M / t) ^ 2 * ‖x‖ ^ 2 := by
      rw [(hasSum_ite_finset F0 (fun k => (2 * M / t) ^ 2 * ‖x k‖ ^ 2)).tsum_eq,
        ← Finset.mul_sum, hsq x]
      exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum F0 (fun _ _ => sq_nonneg _)) (sq_nonneg _)
    have hpart2 : (∑' k : ι, if k ∈ F0 then (0 : ℝ) else 9 * ‖x k‖ ^ 2) =
        9 * (∑' k : ι, if k ∈ F0 then (0 : ℝ) else ‖x k‖ ^ 2) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_; split_ifs <;> ring
    have hpart1_lt : (2 * M / t) ^ 2 * ‖x‖ ^ 2 < ε ^ 2 / 4 := by
      have hN' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have ht_gt : 4 * M * (‖x‖ + 1) / ε < t := by dsimp only [t]; linarith
      have hmul_lt : 2 * M * ‖x‖ < (ε / 2) * t := by
        have h1 := (div_lt_iff₀ hε).mp ht_gt
        nlinarith [norm_nonneg x, hM_pos]
      have hdiv_lt : 2 * M / t * ‖x‖ < ε / 2 := by
        have h2 : 2 * M / t * ‖x‖ = (2 * M * ‖x‖) / t := by ring
        rw [h2, div_lt_iff₀ (by linarith)]
        linarith
      have hsq_lt : (2 * M / t * ‖x‖) ^ 2 < (ε / 2) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ 2 * M / t * ‖x‖ by positivity, hdiv_lt]
      nlinarith [mul_pow (2 * M / t) ‖x‖ 2]
    have hε2_pos : 0 < ε ^ 2 := by positivity
    linarith
  nlinarith [norm_nonneg ((-Complex.I * (t : ℂ)) • endpointResolvent ρ hstrip z hz x - x)]

/-- **Sharpened `e^{-u/2}` Essential-Norm Wall under RH (`C = 0`, `ModularEndpoint`, Cor. 1.2 & Prop. 1.3):**
When `defectOp ρ hstrip = 0`, `endpointSemigroup` is bounded below by `e^{-u/2}` (exact isometry
after multiplying by `e^{u/2}`), sharpening the essential-norm wall from `e^{-u}` to `e^{-u/2}`! -/
theorem endpointSemigroup_sharpened_wall_of_defect_zero (ρ : ι → ℂ)
    (hstrip : ∀ k : ι, 0 ≤ (ρ k).re ∧ (ρ k).re ≤ 1)
    (hC0 : defectOp ρ hstrip = 0) (u : ℝ) (hu : 0 ≤ u)
    {S : ZeroSpace ι →L[ℂ] ZeroSpace ι}
    (hS : HasNullVectorsOnFiniteCodim S) :
    ∀ F ∈ closure {F : ZeroSpace ι →L[ℂ] ZeroSpace ι | IsFiniteRankCLM F},
      Real.exp (-u / 2) ≤ ‖S - (endpointSemigroup ρ hstrip u hu + F)‖ := by
  have hcrit : ∀ k : ι, (ρ k).re = 1 / 2 :=
    (defectOp_eq_zero_iff_critical_line ρ hstrip).mp hC0
  have hlow : IsBoundedBelow (endpointSemigroup ρ hstrip u hu) (Real.exp (-u / 2)) := by
    intro x
    have hiso := rescaled_endpointSemigroup_isometry_of_critical_line ρ hstrip hcrit u hu x
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hiso
    have hmul : Real.exp (-u / 2) * ‖x‖ = ‖endpointSemigroup ρ hstrip u hu x‖ := by
      rw [← hiso, ← mul_assoc, ← Real.exp_add]
      have h0 : -u / 2 + u / 2 = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
    exact le_of_eq hmul
  exact fun _ hF => essential_wall_compact_closure hlow hS hF

end ConcreteUnboundedNormalEndpoint

section PulledBackUnboundedModel

/-- Pull back a densely defined unbounded operator `T : ZeroSpace ι →ₗ.[ℂ] ZeroSpace ι`
along a unitary equivalence `U : K ≃ₗᵢ[ℂ] ZeroSpace ι`. -/
noncomputable def pullBackPMap
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (U : K ≃ₗᵢ[ℂ] ZeroSpace ι)
    (T : ZeroSpace ι →ₗ.[ℂ] ZeroSpace ι) : K →ₗ.[ℂ] K where
  domain := T.domain.comap U.toLinearMap
  toFun :=
    { toFun := fun x => U.symm (T ⟨U x.1, x.2⟩)
      map_add' := fun x y => by
        have h : (⟨U (x + y).1, (x + y).2⟩ : T.domain) = ⟨U x.1, x.2⟩ + ⟨U y.1, y.2⟩ := by
          apply Subtype.ext; exact map_add U x.1 y.1
        change U.symm (T.toFun ⟨U (x + y).1, (x + y).2⟩) =
          U.symm (T.toFun ⟨U x.1, x.2⟩) + U.symm (T.toFun ⟨U y.1, y.2⟩)
        rw [h, map_add, map_add]
      map_smul' := fun c x => by
        have h : (⟨U (c • x).1, (c • x).2⟩ : T.domain) = c • ⟨U x.1, x.2⟩ := by
          apply Subtype.ext; exact map_smul U c x.1
        change U.symm (T.toFun ⟨U (c • x).1, (c • x).2⟩) =
          c • U.symm (T.toFun ⟨U x.1, x.2⟩)
        rw [h, map_smul, map_smul] }

lemma pullBackPMap_dense
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (U : K ≃ₗᵢ[ℂ] ZeroSpace ι)
    {T : ZeroSpace ι →ₗ.[ℂ] ZeroSpace ι} (hd : Dense (T.domain : Set (ZeroSpace ι))) :
    Dense ((pullBackPMap U T).domain : Set K) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro x hx
  have hTbot : (T.domain)ᗮ = ⊥ :=
    Submodule.topologicalClosure_eq_top_iff.mp (Submodule.dense_iff_topologicalClosure_eq_top.mp hd)
  have hUx : U x ∈ (T.domain)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    have hy' : U.symm y ∈ (pullBackPMap U T).domain := by
      change U (U.symm y) ∈ T.domain
      rwa [U.apply_symm_apply]
    have h0 := (Submodule.mem_orthogonal _ x).mp hx _ hy'
    rwa [← U.inner_map_map, U.apply_symm_apply] at h0
  rw [hTbot, Submodule.mem_bot] at hUx
  exact U.injective (by simpa using hUx)

lemma pullBackPMap_adjoint
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (U : K ≃ₗᵢ[ℂ] ZeroSpace ι)
    {T : ZeroSpace ι →ₗ.[ℂ] ZeroSpace ι} (hd : Dense (T.domain : Set (ZeroSpace ι))) :
    (pullBackPMap U T).adjoint = pullBackPMap U T.adjoint := by
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (pullBackPMap_dense U hd)]
  ext ⟨x, y⟩
  rw [Submodule.mem_adjoint_iff, LinearPMap.mem_graph_iff]
  have hTadj : (U x, U y) ∈ T.adjoint.graph ↔
      ∀ a b : ZeroSpace ι, (a, b) ∈ T.graph → ⟪b, U x⟫_ℂ - ⟪a, U y⟫_ℂ = 0 := by
    rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd, Submodule.mem_adjoint_iff]
  constructor
  · intro hadj
    have hU : (U x, U y) ∈ T.adjoint.graph := by
      rw [hTadj]
      intro a b hab
      rw [LinearPMap.mem_graph_iff] at hab
      rcases hab with ⟨z, rfl, rfl⟩
      have hmem : (U.symm z.1, U.symm (T z)) ∈ (pullBackPMap U T).graph := by
        rw [LinearPMap.mem_graph_iff]
        refine ⟨⟨U.symm z.1, by change U (U.symm z.1) ∈ T.domain; rw [U.apply_symm_apply]; exact z.2⟩, rfl, ?_⟩
        change U.symm (T ⟨U (U.symm z.1), _⟩) = U.symm (T z)
        congr 2; apply Subtype.ext; exact U.apply_symm_apply z.1
      have h0 := hadj (U.symm z.1) (U.symm (T z)) hmem
      have hi1 : ⟪U.symm (T z), x⟫_ℂ = ⟪T z, U x⟫_ℂ := by
        rw [← U.inner_map_map, U.apply_symm_apply]
      have hi2 : ⟪U.symm z.1, y⟫_ℂ = ⟪z.1, U y⟫_ℂ := by
        rw [← U.inner_map_map, U.apply_symm_apply]
      rwa [hi1, hi2] at h0
    rw [LinearPMap.mem_graph_iff] at hU
    rcases hU with ⟨w, hw1, hw2⟩
    have hw1' : (w : ZeroSpace ι) = U x := hw1
    have hw2' : T.adjoint w = U y := hw2
    have hx_mem : x ∈ (pullBackPMap U T.adjoint).domain := by
      change U x ∈ T.adjoint.domain
      rw [← hw1']; exact w.2
    refine ⟨⟨x, hx_mem⟩, rfl, ?_⟩
    change U.symm (T.adjoint ⟨U x, hx_mem⟩) = y
    have hsub : (⟨U x, hx_mem⟩ : T.adjoint.domain) = w := Subtype.ext hw1'.symm
    rw [hsub, hw2', U.symm_apply_apply]
  · rintro ⟨⟨x', hx'⟩, rfl, rfl⟩ a b hab
    rw [LinearPMap.mem_graph_iff] at hab
    rcases hab with ⟨z, rfl, rfl⟩
    have hmem : (U x', U (pullBackPMap U T.adjoint ⟨x', hx'⟩)) ∈ T.adjoint.graph := by
      rw [LinearPMap.mem_graph_iff]
      refine ⟨⟨U x', hx'⟩, rfl, ?_⟩
      change T.adjoint ⟨U x', hx'⟩ = U (U.symm (T.adjoint ⟨U x', hx'⟩))
      exact (U.apply_symm_apply _).symm
    have h0 := (hTadj.mp hmem) (U z.1) (T ⟨U z.1, z.2⟩)
      (by rw [LinearPMap.mem_graph_iff]; exact ⟨⟨U z.1, z.2⟩, rfl, rfl⟩)
    change ⟪U.symm (T ⟨U z.1, z.2⟩), x'⟫_ℂ - ⟪z.1, pullBackPMap U T.adjoint ⟨x', hx'⟩⟫_ℂ = 0
    rw [← U.inner_map_map (U.symm (T ⟨U z.1, z.2⟩)) x', U.apply_symm_apply,
      ← U.inner_map_map z.1 (pullBackPMap U T.adjoint ⟨x', hx'⟩)]
    exact h0

private lemma pullBackPMap_eq_iff
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (U : K ≃ₗᵢ[ℂ] ZeroSpace ι)
    (T₁ T₂ : ZeroSpace ι →ₗ.[ℂ] ZeroSpace ι) :
    pullBackPMap U T₁ = pullBackPMap U T₂ ↔ T₁ = T₂ := by
  constructor
  · intro h
    apply LinearPMap.eq_of_eq_graph
    ext ⟨a, b⟩
    have hgr := congrArg LinearPMap.graph h
    have hmem : (U.symm a, U.symm b) ∈ (pullBackPMap U T₁).graph ↔
        (U.symm a, U.symm b) ∈ (pullBackPMap U T₂).graph := by rw [hgr]
    have hiff : ∀ T : ZeroSpace ι →ₗ.[ℂ] ZeroSpace ι,
        (a, b) ∈ T.graph ↔ (U.symm a, U.symm b) ∈ (pullBackPMap U T).graph := by
      intro T
      rw [LinearPMap.mem_graph_iff, LinearPMap.mem_graph_iff]
      constructor
      · rintro ⟨z, hz1, hz2⟩
        have hz1' : (z : ZeroSpace ι) = a := hz1
        have hz2' : T z = b := hz2
        have hdom : U.symm a ∈ (pullBackPMap U T).domain := by
          change U (U.symm a) ∈ T.domain; rw [U.apply_symm_apply, ← hz1']; exact z.2
        have hdomT : U (U.symm a) ∈ T.domain := hdom
        refine ⟨⟨U.symm a, hdom⟩, rfl, ?_⟩
        change U.symm (T ⟨U (U.symm a), hdomT⟩) = U.symm b
        congr 1
        have hsub : (⟨U (U.symm a), hdomT⟩ : T.domain) = z :=
          Subtype.ext (by change U (U.symm a) = z.1; rw [U.apply_symm_apply, hz1'])
        rw [hsub, hz2']
      · rintro ⟨w, hw1, hw2⟩
        have hw1' : (w : K) = U.symm a := hw1
        have hw2' : pullBackPMap U T w = U.symm b := hw2
        have hwT : U w.1 ∈ T.domain := w.2
        refine ⟨⟨U w.1, hwT⟩, ?_, U.symm.injective hw2'⟩
        change U w.1 = a
        rw [hw1', U.apply_symm_apply]
    rw [hiff T₁, hiff T₂]
    exact hmem
  · intro h; rw [h]

/--
An **unbounded normal modular endpoint model** (`ModularEndpoint`, Thm. 1.1, Cor. 1.2 & Prop. 1.3):
Strengthens `CoupledModularEndpointModel` by fixing the non-empty resolvent exterior
`resExterior = {z : ℂ | 1 ≤ |z.im|}` and equipping `K` with the actual unbounded self-adjoint
real part `H_K`, bounded defect `C_K`, and unbounded normal endpoint `N_K = H_K + i C_K`.

Scope note (matching `ZetaScatteringInner.CoupledModularEndpointModel`): `initialOnK` is supplied
abstractly (not constructed from `dyadicRes 0`), `zeros` are arbitrary complex labels in the strip
`0 ≤ Re ≤ 1` (not constrained to `riemannZeta`), and `res_limit_diag` supplies the diagonalization
limit directly (`res_ident` and `res_comm` record the finite-stage resolvent/commutator hypotheses
of the dyadic construction, while `res_step` yields the geometric convergence rate).
-/
structure UnboundedModularEndpointModel
    (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ι : Type*) where
  dyadicRes : ℕ → ℂ → (K →L[ℂ] K)
  stepConst : ℂ → ℝ
  commConst : ℂ → ℝ
  res_step : ∀ z ∈ resExterior, ∀ n : ℕ,
    ‖dyadicRes (n + 1) z - dyadicRes n z‖ ≤ stepConst z * (1 / 2 : ℝ) ^ (n + 1)
  res_ident : ∀ n : ℕ, ∀ z ∈ resExterior, ∀ w ∈ resExterior,
    dyadicRes n z - dyadicRes n w = (z - w) • (dyadicRes n z * dyadicRes n w)
  res_comm : ∀ z ∈ resExterior, ∀ n : ℕ,
    ‖star (dyadicRes n z) * dyadicRes n z - dyadicRes n z * star (dyadicRes n z)‖ ≤
      commConst z * (1 / 2 : ℝ) ^ n
  zeros : ι → ℂ
  zeros_strip : ∀ k : ι, 0 ≤ (zeros k).re ∧ (zeros k).re ≤ 1
  eigUnitary : K ≃ₗᵢ[ℂ] ZeroSpace ι
  res_limit_diag : ∀ (z : ℂ) (hz : z ∈ resExterior),
    Tendsto (fun n => dyadicRes n z) atTop
      (nhds (pullBackOp eigUnitary (endpointResolvent zeros zeros_strip z hz)))
  initialOnK : (u : ℝ) → 0 < u → (K →L[ℂ] K)
  initial_null_on_K : ∀ (u : ℝ) (hu : 0 < u), HasNullVectorsOnFiniteCodim (initialOnK u hu)

/-- Unbounded self-adjoint real part `H_K` directly on `K`. -/
noncomputable def UnboundedModularEndpointModel.realPartH
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (M : UnboundedModularEndpointModel K ι) : K →ₗ.[ℂ] K :=
  pullBackPMap M.eigUnitary (endpointH M.zeros)

/-- Unbounded normal endpoint `N_K = H_K + i C_K` directly on `K`. -/
noncomputable def UnboundedModularEndpointModel.normalEndpointN
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (M : UnboundedModularEndpointModel K ι) : K →ₗ.[ℂ] K :=
  pullBackPMap M.eigUnitary (endpointN M.zeros)

/-- Bounded self-adjoint defect operator `C_K` directly on `K`. -/
noncomputable def UnboundedModularEndpointModel.defectOpOnK
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (M : UnboundedModularEndpointModel K ι) : K →L[ℂ] K :=
  pullBackOp M.eigUnitary (defectOp M.zeros M.zeros_strip)

/-- Damped endpoint semigroup `T_K(u) = e^{-u/2} e^{i u N_K}` directly on `K`. -/
noncomputable def UnboundedModularEndpointModel.endpointOnK
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (M : UnboundedModularEndpointModel K ι) (u : ℝ) (hu : 0 ≤ u) : K →L[ℂ] K :=
  pullBackOp M.eigUnitary (endpointSemigroup M.zeros M.zeros_strip u hu)

private lemma unbounded_model_resolvent_part
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (M : UnboundedModularEndpointModel K ι) :
    ∃ R_inf : ℂ → (K →L[ℂ] K),
      (∀ z ∈ resExterior, Tendsto (fun n => M.dyadicRes n z) atTop (nhds (R_inf z))) ∧
      (∀ z ∈ resExterior, ∀ n : ℕ, ‖M.dyadicRes n z - R_inf z‖ ≤ M.stepConst z * (1 / 2 : ℝ) ^ n) ∧
      (∀ z ∈ resExterior, ∀ w ∈ resExterior,
        R_inf z - R_inf w = (z - w) • (R_inf z * R_inf w)) ∧
      (∀ z ∈ resExterior, star (R_inf z) * R_inf z = R_inf z * star (R_inf z)) ∧
      (∀ z ∈ resExterior, ∀ y : K,
        ∃ hy : R_inf z y ∈ M.normalEndpointN.domain,
          M.normalEndpointN ⟨R_inf z y, hy⟩ - z • R_inf z y = y) ∧
      (∀ z ∈ resExterior, ∀ x : M.normalEndpointN.domain,
        R_inf z (M.normalEndpointN x - z • x.1) = x.1) ∧
      (∀ x : K, Tendsto (fun n : ℕ =>
        let t : ℝ := (n : ℝ) + 2
        (-Complex.I * (t : ℂ)) • R_inf ((t : ℂ) * Complex.I) x) atTop (nhds x)) := by
  obtain ⟨R_inf, hlim, herr, hres⟩ :=
    dyadic_resolvent_limit_and_identity resExterior M.dyadicRes M.stepConst M.res_step M.res_ident
  have hR_eq : ∀ z (hz : z ∈ resExterior),
      R_inf z = pullBackOp M.eigUnitary (endpointResolvent M.zeros M.zeros_strip z hz) := fun z hz =>
    tendsto_nhds_unique (hlim z hz) (M.res_limit_diag z hz)
  refine ⟨R_inf, hlim, herr, hres, fun z hz =>
      norm_limit_isNormal_of_dyadic_commutator (fun n => M.dyadicRes n z) (R_inf z)
        (M.commConst z) (hlim z hz) (M.res_comm z hz), ?_, ?_, ?_⟩
  · intro z hz y
    rw [hR_eq z hz]
    obtain ⟨hy, hact⟩ := (endpointResolvent_two_sided M.zeros M.zeros_strip z hz).1 (M.eigUnitary y)
    have hyK : pullBackOp M.eigUnitary (endpointResolvent M.zeros M.zeros_strip z hz) y ∈ M.normalEndpointN.domain := by
      change M.eigUnitary (pullBackOp M.eigUnitary (endpointResolvent M.zeros M.zeros_strip z hz) y) ∈
        (endpointN M.zeros).domain
      rw [pullBackOp_apply, M.eigUnitary.apply_symm_apply]
      exact hy
    refine ⟨hyK, ?_⟩
    apply M.eigUnitary.injective
    rw [map_sub, map_smul]
    change M.eigUnitary (M.eigUnitary.symm (endpointN M.zeros ⟨M.eigUnitary (pullBackOp M.eigUnitary _ y), hyK⟩)) -
      z • M.eigUnitary (M.eigUnitary.symm (endpointResolvent M.zeros M.zeros_strip z hz (M.eigUnitary y))) =
      M.eigUnitary y
    rw [M.eigUnitary.apply_symm_apply, M.eigUnitary.apply_symm_apply]
    have hsub : (⟨M.eigUnitary (pullBackOp M.eigUnitary (endpointResolvent M.zeros M.zeros_strip z hz) y), hyK⟩ :
        (endpointN M.zeros).domain) = ⟨endpointResolvent M.zeros M.zeros_strip z hz (M.eigUnitary y), hy⟩ :=
      Subtype.ext (M.eigUnitary.apply_symm_apply _)
    rw [hsub, hact]
  · intro z hz x
    rw [hR_eq z hz]
    apply M.eigUnitary.injective
    change M.eigUnitary (M.eigUnitary.symm (endpointResolvent M.zeros M.zeros_strip z hz
      (M.eigUnitary (M.eigUnitary.symm (endpointN M.zeros ⟨M.eigUnitary x.1, x.2⟩) - z • x.1)))) =
      M.eigUnitary x.1
    rw [M.eigUnitary.apply_symm_apply, map_sub, map_smul, M.eigUnitary.apply_symm_apply]
    exact (endpointResolvent_two_sided M.zeros M.zeros_strip z hz).2 ⟨M.eigUnitary x.1, x.2⟩
  · intro x
    have hlim_z := endpointResolvent_strong_kernel_exclusion M.zeros M.zeros_strip (M.eigUnitary x)
    have hlim_K := (M.eigUnitary.symm.continuous.tendsto (M.eigUnitary x)).comp hlim_z
    rw [M.eigUnitary.symm_apply_apply] at hlim_K
    refine hlim_K.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [map_smul, hR_eq _ (im_mul_mem_resExterior (by rw [abs_of_pos (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]))]
    rfl

private lemma pullBackPMap_isSelfAdjoint_iff
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (U : K ≃ₗᵢ[ℂ] ZeroSpace ι)
    {T : ZeroSpace ι →ₗ.[ℂ] ZeroSpace ι} (hd : Dense (T.domain : Set (ZeroSpace ι))) :
    IsSelfAdjoint (pullBackPMap U T) ↔ IsSelfAdjoint T := by
  rw [LinearPMap.isSelfAdjoint_def, LinearPMap.isSelfAdjoint_def,
    pullBackPMap_adjoint U hd, pullBackPMap_eq_iff]

private lemma pullBackPMap_apply
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (U : K ≃ₗᵢ[ℂ] ZeroSpace ι)
    (T : ZeroSpace ι →ₗ.[ℂ] ZeroSpace ι) (x : (pullBackPMap U T).domain) :
    pullBackPMap U T x = U.symm (T ⟨U x.1, x.2⟩) := rfl

private lemma pullBackPMap_add_decomp_of_decomp
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (U : K ≃ₗᵢ[ℂ] ZeroSpace ι)
    (T₁ T₂ : ZeroSpace ι →ₗ.[ℂ] ZeroSpace ι) (B : ZeroSpace ι →L[ℂ] ZeroSpace ι)
    (hdom : T₁.domain = T₂.domain)
    (hdecomp : ∀ y : T₁.domain, T₁ y = T₂ ⟨y.1, hdom ▸ y.2⟩ + Complex.I • B y.1)
    (x : (pullBackPMap U T₁).domain) :
    ∃ hx : x.1 ∈ (pullBackPMap U T₂).domain,
      pullBackPMap U T₁ x = pullBackPMap U T₂ ⟨x.1, hx⟩ + Complex.I • pullBackOp U B x.1 := by
  have hx1 : U x.1 ∈ T₁.domain := x.2
  have hx2 : U x.1 ∈ T₂.domain := hdom ▸ hx1
  refine ⟨hx2, ?_⟩
  rw [pullBackPMap_apply, pullBackPMap_apply, pullBackOp_apply,
    ← map_smul U.symm, ← map_add U.symm]
  congr 1
  exact hdecomp ⟨U x.1, hx1⟩

private lemma pullBackPMap_isNormal
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (U : K ≃ₗᵢ[ℂ] ZeroSpace ι)
    {T : ZeroSpace ι →ₗ.[ℂ] ZeroSpace ι} (hd : Dense (T.domain : Set (ZeroSpace ι)))
    (hdom : T.adjoint.domain = T.domain)
    (hnorm : ∀ y : T.domain, ∃ hy : y.1 ∈ T.adjoint.domain, ‖T.adjoint ⟨y.1, hy⟩‖ = ‖T y‖) :
    (pullBackPMap U T).adjoint.domain = (pullBackPMap U T).domain ∧
      ∀ x : (pullBackPMap U T).domain,
        ∃ hx : x.1 ∈ (pullBackPMap U T).adjoint.domain,
          ‖(pullBackPMap U T).adjoint ⟨x.1, hx⟩‖ = ‖pullBackPMap U T x‖ := by
  have hadj : (pullBackPMap U T).adjoint = pullBackPMap U T.adjoint := pullBackPMap_adjoint U hd
  have hdomK : (pullBackPMap U T).adjoint.domain = (pullBackPMap U T).domain := by
    rw [hadj]
    change T.adjoint.domain.comap U.toLinearMap = T.domain.comap U.toLinearMap
    rw [hdom]
  refine ⟨hdomK, fun x => ?_⟩
  have hx1 : U x.1 ∈ T.domain := x.2
  obtain ⟨hy_adj, hny⟩ := hnorm ⟨U x.1, hx1⟩
  have hx_adj : x.1 ∈ (pullBackPMap U T).adjoint.domain := hdomK.symm ▸ x.2
  refine ⟨hx_adj, ?_⟩
  have hval : (pullBackPMap U T).adjoint ⟨x.1, hx_adj⟩ = U.symm (T.adjoint ⟨U x.1, hy_adj⟩) := by
    have hgr := congrArg LinearPMap.graph hadj
    have hmem : (x.1, (pullBackPMap U T).adjoint ⟨x.1, hx_adj⟩) ∈ (pullBackPMap U T.adjoint).graph := by
      rw [← hgr, LinearPMap.mem_graph_iff]
      exact ⟨⟨x.1, hx_adj⟩, rfl, rfl⟩
    rw [LinearPMap.mem_graph_iff] at hmem
    rcases hmem with ⟨z, hz1, hz2⟩
    have hz1' : (z : K) = x.1 := hz1
    have hz2' : pullBackPMap U T.adjoint z = (pullBackPMap U T).adjoint ⟨x.1, hx_adj⟩ := hz2
    rw [← hz2', pullBackPMap_apply]
    congr 1
    apply congrArg T.adjoint
    apply Subtype.ext
    change U z.1 = U x.1
    rw [hz1']
  rw [hval, pullBackPMap_apply, U.symm.norm_map, U.symm.norm_map]
  exact hny

private lemma unbounded_model_operator_part
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (M : UnboundedModularEndpointModel K ι) :
    IsSelfAdjoint M.realPartH ∧
      Dense (M.normalEndpointN.domain : Set K) ∧
      M.normalEndpointN.domain = M.realPartH.domain ∧
      (∀ x : M.normalEndpointN.domain,
        ∃ hx : x.1 ∈ M.realPartH.domain,
          M.normalEndpointN x = M.realPartH ⟨x.1, hx⟩ + Complex.I • M.defectOpOnK x.1) ∧
      M.normalEndpointN.adjoint.domain = M.normalEndpointN.domain ∧
      (∀ x : M.normalEndpointN.domain,
        ∃ hx : x.1 ∈ M.normalEndpointN.adjoint.domain,
          ‖M.normalEndpointN.adjoint ⟨x.1, hx⟩‖ = ‖M.normalEndpointN x‖) ∧
      (IsSelfAdjoint M.normalEndpointN ↔ M.defectOpOnK = 0) ∧
      (M.defectOpOnK = 0 ↔ ∀ k : ι, (M.zeros k).re = 1 / 2) := by
  have hdom_eq : M.normalEndpointN.domain = M.realPartH.domain := by
    change (endpointN M.zeros).domain.comap M.eigUnitary.toLinearMap =
      (endpointH M.zeros).domain.comap M.eigUnitary.toLinearMap
    rw [endpointN_domain_eq_endpointH_domain M.zeros M.zeros_strip]
  have hdH : Dense ((endpointH M.zeros).domain : Set (ZeroSpace ι)) := unboundedDiagOp_dense _
  have hdN : Dense ((endpointN M.zeros).domain : Set (ZeroSpace ι)) := unboundedDiagOp_dense _
  have hH_sa : IsSelfAdjoint M.realPartH :=
    (pullBackPMap_isSelfAdjoint_iff M.eigUnitary hdH).mpr (endpointH_isSelfAdjoint M.zeros)
  have hN_sa_iff : IsSelfAdjoint M.normalEndpointN ↔ M.defectOpOnK = 0 :=
    (pullBackPMap_isSelfAdjoint_iff M.eigUnitary hdN).trans
      ((endpointN_isSelfAdjoint_iff M.zeros M.zeros_strip).1.trans
        (pullBackOp_eq_zero_iff M.eigUnitary _).symm)
  have hN_norm := unboundedDiagOp_isNormal (fun k => scatteringEig (M.zeros k))
  have hN_normK := pullBackPMap_isNormal M.eigUnitary hdN hN_norm.1
    (fun y => ⟨hN_norm.1.symm ▸ y.2, hN_norm.2 y⟩)
  exact ⟨hH_sa, pullBackPMap_dense M.eigUnitary hdN, hdom_eq,
    pullBackPMap_add_decomp_of_decomp M.eigUnitary (endpointN M.zeros) (endpointH M.zeros)
      (defectOp M.zeros M.zeros_strip) (endpointN_domain_eq_endpointH_domain M.zeros M.zeros_strip)
      (endpointN_eq_H_add_I_smul_C M.zeros M.zeros_strip),
    hN_normK.1, hN_normK.2, hN_sa_iff,
    (pullBackOp_eq_zero_iff M.eigUnitary _).trans
      (defectOp_eq_zero_iff_critical_line M.zeros M.zeros_strip)⟩

private lemma unbounded_model_sharpened_wall_part
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (M : UnboundedModularEndpointModel K ι)
    (hC0 : M.defectOpOnK = 0) (u : ℝ) (hu : 0 < u) :
    (∀ F ∈ closure {F : K →L[ℂ] K | IsFiniteRankCLM F},
      Real.exp (-u / 2) ≤ ‖M.initialOnK u hu - (M.endpointOnK u hu.le + F)‖) ∧
    (∀ x : K, ‖(Real.exp (u / 2) : ℂ) • M.endpointOnK u hu.le x‖ = ‖x‖) := by
  have hcrit : ∀ k : ι, (M.zeros k).re = 1 / 2 :=
    ((pullBackOp_eq_zero_iff M.eigUnitary _).trans
      (defectOp_eq_zero_iff_critical_line M.zeros M.zeros_strip)).mp hC0
  have hiso : ∀ x : K, ‖(Real.exp (u / 2) : ℂ) • M.endpointOnK u hu.le x‖ = ‖x‖ := by
    intro x
    change ‖(Real.exp (u / 2) : ℂ) • M.eigUnitary.symm
      (endpointSemigroup M.zeros M.zeros_strip u hu.le (M.eigUnitary x))‖ = ‖x‖
    rw [← map_smul, M.eigUnitary.symm.norm_map]
    simpa [M.eigUnitary.norm_map] using
      rescaled_endpointSemigroup_isometry_of_critical_line M.zeros M.zeros_strip hcrit u hu.le
        (M.eigUnitary x)
  have hlow : IsBoundedBelow (M.endpointOnK u hu.le) (Real.exp (-u / 2)) := by
    intro x
    have hx := hiso x
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hx
    have hmul : Real.exp (-u / 2) * ‖x‖ = ‖M.endpointOnK u hu.le x‖ := by
      rw [← hx, ← mul_assoc, ← Real.exp_add]
      have h0 : -u / 2 + u / 2 = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
    exact le_of_eq hmul
  exact ⟨fun _ hF => essential_wall_compact_closure hlow (M.initial_null_on_K u hu) hF, hiso⟩

/--
**Unified Unbounded Normal Modular Endpoint Theorem directly on `K` (`ModularEndpoint`, Thm. 1.1, Cor. 1.2 & Prop. 1.3):**
Proves simultaneously on `K`:
1. Dyadic resolvent convergence on the non-empty exterior `resExterior = {z | 1 ≤ |z.im|}` to a
   normal limiting resolvent `R_inf z` obeying the first resolvent identity and exact two-sided
   true resolvent laws `(N_K - z I) R_inf z = I` and `R_inf z (N_K - z I) = I` on `Dom N_K`;
2. Strong kernel exclusion `(-i t_n) R_inf(i t_n) x → x` along `t_n = n + 2 → +∞` for every `x : K`;
3. `H_K` is densely defined and self-adjoint; `N_K` has `Dom N_K = Dom H_K`, `N_K x = H_K x + i C_K x`,
   full unbounded normality `N_K†.domain = N_K.domain` with `‖N_K† x‖ = ‖N_K x‖`, and
   **`IsSelfAdjoint N_K ↔ C_K = 0 ↔ ∀ k, (M.zeros k).re = 1 / 2`**;
4. Essential-norm wall `e^{-u} ≤ ‖initialOnK u - (endpointOnK u + F)‖` and non-similarity on `K`;
5. Whenever `C_K = 0` (equivalently `IsSelfAdjoint N_K`), the essential-norm wall sharpens to
   **`e^{-u/2} ≤ ‖initialOnK u - (endpointOnK u + F)‖`** and `e^{u/2} • endpointOnK u` is an isometry!
-/
theorem unbounded_modular_endpoint_theorem
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (M : UnboundedModularEndpointModel K ι) :
    (∃ R_inf : ℂ → (K →L[ℂ] K),
      (∀ z ∈ resExterior, Tendsto (fun n => M.dyadicRes n z) atTop (nhds (R_inf z))) ∧
      (∀ z ∈ resExterior, ∀ n : ℕ, ‖M.dyadicRes n z - R_inf z‖ ≤ M.stepConst z * (1 / 2 : ℝ) ^ n) ∧
      (∀ z ∈ resExterior, ∀ w ∈ resExterior,
        R_inf z - R_inf w = (z - w) • (R_inf z * R_inf w)) ∧
      (∀ z ∈ resExterior, star (R_inf z) * R_inf z = R_inf z * star (R_inf z)) ∧
      (∀ z ∈ resExterior, ∀ y : K,
        ∃ hy : R_inf z y ∈ M.normalEndpointN.domain,
          M.normalEndpointN ⟨R_inf z y, hy⟩ - z • R_inf z y = y) ∧
      (∀ z ∈ resExterior, ∀ x : M.normalEndpointN.domain,
        R_inf z (M.normalEndpointN x - z • x.1) = x.1) ∧
      (∀ x : K, Tendsto (fun n : ℕ =>
        let t : ℝ := (n : ℝ) + 2
        (-Complex.I * (t : ℂ)) • R_inf ((t : ℂ) * Complex.I) x) atTop (nhds x))) ∧
    (IsSelfAdjoint M.realPartH ∧
      Dense (M.normalEndpointN.domain : Set K) ∧
      M.normalEndpointN.domain = M.realPartH.domain ∧
      (∀ x : M.normalEndpointN.domain,
        ∃ hx : x.1 ∈ M.realPartH.domain,
          M.normalEndpointN x = M.realPartH ⟨x.1, hx⟩ + Complex.I • M.defectOpOnK x.1) ∧
      M.normalEndpointN.adjoint.domain = M.normalEndpointN.domain ∧
      (∀ x : M.normalEndpointN.domain,
        ∃ hx : x.1 ∈ M.normalEndpointN.adjoint.domain,
          ‖M.normalEndpointN.adjoint ⟨x.1, hx⟩‖ = ‖M.normalEndpointN x‖) ∧
      (IsSelfAdjoint M.normalEndpointN ↔ M.defectOpOnK = 0) ∧
      (M.defectOpOnK = 0 ↔ ∀ k : ι, (M.zeros k).re = 1 / 2)) ∧
    (∀ (u : ℝ) (hu : 0 < u),
      (∀ F ∈ closure {F : K →L[ℂ] K | IsFiniteRankCLM F},
        Real.exp (-u) ≤ ‖M.initialOnK u hu - (M.endpointOnK u hu.le + F)‖) ∧
      ¬ ∃ B : K ≃L[ℂ] K,
        M.initialOnK u hu =
          (B : K →L[ℂ] K) * M.endpointOnK u hu.le * (B.symm : K →L[ℂ] K)) ∧
    (M.defectOpOnK = 0 →
      ∀ (u : ℝ) (hu : 0 < u),
        (∀ F ∈ closure {F : K →L[ℂ] K | IsFiniteRankCLM F},
          Real.exp (-u / 2) ≤ ‖M.initialOnK u hu - (M.endpointOnK u hu.le + F)‖) ∧
        (∀ x : K, ‖(Real.exp (u / 2) : ℂ) • M.endpointOnK u hu.le x‖ = ‖x‖)) :=
  ⟨unbounded_model_resolvent_part M,
   unbounded_model_operator_part M,
   fun u hu => modular_endpoint_wall_at_u u
     (pullBackOp_isBoundedBelow M.eigUnitary
       (endpointSemigroup_isBoundedBelow M.zeros M.zeros_strip u hu.le))
     (M.initial_null_on_K u hu),
   fun hC0 u hu => unbounded_model_sharpened_wall_part M hC0 u hu⟩

/-- **Non-Trivial Concrete Unbounded Witness with `initialOnK ≠ 0` on `ModelSpace (rightShift 2)`:**
Demonstrates non-vacuity of `UnboundedModularEndpointModel` on the infinite-dimensional Lax–Phillips
Hardy model space `ModelSpace (rightShift 2)` using:
- the concrete nonzero compressed shift adjoint `compressedShiftAdj` (for `u = 1 < 2`) and its
  reproducing-kernel null sequence (`pureShift_compressedShiftAdj_hasNullVectors`), AND
- an unbounded critical-line zero sequence (`Im(zeros (emb n)) = n + 1 → +∞`), proving `M.normalEndpointN`
  is genuinely **unbounded** (`∀ C : ℝ, ∃ x ∈ Dom N_K, ‖x‖ = 1 ∧ C ≤ ‖N_K x‖`). -/
theorem nonempty_nontrivial_unboundedModularEndpointModel :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (ι : Type) (M : UnboundedModularEndpointModel K ι),
      M.initialOnK 1 zero_lt_one ≠ 0 ∧
      (∀ C : ℝ, ∃ x : M.normalEndpointN.domain, ‖x.1‖ = 1 ∧ C ≤ ‖M.normalEndpointN x‖) := by
  classical
  let J := rightShift 2 (by norm_num)
  let K := ModelSpace J
  -- Obtain a Hilbert basis `b` of `K` (exists on any Hilbert space via Zorn's lemma in Mathlib):
  obtain ⟨w, ⟨b⟩⟩ := exists_hilbertBasis ℂ K
  let ι : Type := w
  let U : K ≃ₗᵢ[ℂ] ZeroSpace ι := b.repr
  have hcomm_J : ∀ (u : ℝ) (hu : 0 ≤ u), J * rightShift u hu = rightShift u hu * J :=
    fun u hu => rightShift_comm 2 u (by norm_num) hu
  -- Prove `Infinite ι` directly from `pureShift_compressedShiftAdj_hasNullVectors`:
  have hι_inf : Infinite ι := by
    by_contra hnot
    let : Finite ι := not_infinite_iff_finite.mp hnot
    let : Fintype ι := Fintype.ofFinite ι
    let L : K →ₗ[ℂ] (ι → ℂ) :=
      { toFun := fun x i => U x i
        map_add' := fun x y => by funext i; change U (x + y) i = U x i + U y i; rw [map_add]; rfl
        map_smul' := fun c x => by funext i; change U (c • x) i = c * U x i; rw [map_smul]; rfl }
    have hL_inj : Function.Injective L := fun x y hxy =>
      U.injective (by ext i; exact congrFun hxy i)
    let : FiniteDimensional ℂ K := FiniteDimensional.of_injective L hL_inj
    have hfin_id : IsFiniteRankCLM (ContinuousLinearMap.id ℂ K) := by
      unfold IsFiniteRankCLM
      infer_instance
    obtain ⟨x, hx0, hx1, _⟩ :=
      pureShift_compressedShiftAdj_hasNullVectors 2 (by norm_num) 1 zero_lt_one
        (ContinuousLinearMap.id ℂ K) hfin_id 1 zero_lt_one
    have hx_zero : x = 0 := hx0
    rw [hx_zero, norm_zero] at hx1
    norm_num at hx1
  let emb : ℕ ↪ ι := @Infinite.natEmbedding ι hι_inf
  let zeros : ι → ℂ := fun k =>
    if hk : ∃ n : ℕ, emb n = k then
      (1 / 2 : ℂ) + ((((Nat.find hk : ℕ) + 1 : ℕ) : ℝ) : ℂ) * Complex.I
    else (1 / 2 : ℂ) + Complex.I
  have hstrip : ∀ k : ι, 0 ≤ (zeros k).re ∧ (zeros k).re ≤ 1 := by
    intro k
    dsimp only [zeros]
    split_ifs <;> simp <;> norm_num
  let resOp : ℂ → (K →L[ℂ] K) := fun z =>
    if hz : z ∈ resExterior then pullBackOp U (endpointResolvent zeros hstrip z hz) else 0
  have hstar_diag : ∀ (d : ι → ℂ) (M : ℝ) (hM : 0 ≤ M) (hd : ∀ k, ‖d k‖ ≤ M),
      star (diagOp d M hM hd) =
        diagOp (fun k => (starRingEnd ℂ) (d k)) M hM (fun k => by
          simpa [Complex.norm_conj] using hd k) := by
    intro d M hM hd
    apply ContinuousLinearMap.ext; intro x; apply ext_inner_left ℂ; intro y
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      lp.inner_eq_tsum (𝕜 := ℂ), lp.inner_eq_tsum (𝕜 := ℂ)]
    refine tsum_congr fun k => ?_
    simp only [diagOp_apply, RCLike.inner_apply, map_mul]; ring
  let M : UnboundedModularEndpointModel K ι :=
    { dyadicRes := fun _ z => resOp z
      stepConst := fun _ => 0
      commConst := fun _ => 0
      res_step := fun _ _ _ => by simp
      res_ident := fun _ z hz w hw => by
        simp only [resOp, hz, hw, ↓reduceDIte]
        rw [pullBackOp_mul]
        apply ContinuousLinearMap.ext; intro x
        apply U.injective
        simp only [sub_apply, smul_apply,
          pullBackOp_apply, map_sub, map_smul, U.apply_symm_apply]
        ext k
        change (scatteringEig (zeros k) - z)⁻¹ * U x k - (scatteringEig (zeros k) - w)⁻¹ * U x k =
          (z - w) * ((scatteringEig (zeros k) - z)⁻¹ * ((scatteringEig (zeros k) - w)⁻¹ * U x k))
        have h1 : scatteringEig (zeros k) - z ≠ 0 := fun h0 => by
          have hge := norm_scatteringEig_sub_ge_half (hstrip k) hz
          rw [h0, norm_zero] at hge; norm_num at hge
        have h2 : scatteringEig (zeros k) - w ≠ 0 := fun h0 => by
          have hge := norm_scatteringEig_sub_ge_half (hstrip k) hw
          rw [h0, norm_zero] at hge; norm_num at hge
        field_simp [h1, h2]; ring
      res_comm := fun z hz _ => by
        simp only [resOp, hz, ↓reduceDIte]
        have hstar_pb : ∀ A : ZeroSpace ι →L[ℂ] ZeroSpace ι,
            star (pullBackOp U A) = pullBackOp U (star A) := by
          intro A
          apply ContinuousLinearMap.ext; intro x; apply ext_inner_left ℂ; intro y
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
            pullBackOp_apply, pullBackOp_apply, ← U.inner_map_map, U.apply_symm_apply,
            ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            ← U.inner_map_map, U.apply_symm_apply]
        rw [hstar_pb, pullBackOp_mul, pullBackOp_mul]
        have hcomm0 : star (endpointResolvent zeros hstrip z hz) * endpointResolvent zeros hstrip z hz =
            endpointResolvent zeros hstrip z hz * star (endpointResolvent zeros hstrip z hz) := by
          unfold endpointResolvent
          rw [hstar_diag]
          ext x k
          change (starRingEnd ℂ) (scatteringEig (zeros k) - z)⁻¹ * ((scatteringEig (zeros k) - z)⁻¹ * x k) =
            (scatteringEig (zeros k) - z)⁻¹ * ((starRingEnd ℂ) (scatteringEig (zeros k) - z)⁻¹ * x k)
          ring
        rw [hcomm0, sub_self, norm_zero]
        simp
      zeros := zeros
      zeros_strip := hstrip
      eigUnitary := U
      res_limit_diag := fun z hz => by
        simp only [resOp, hz, ↓reduceDIte]
        exact tendsto_const_nhds
      initialOnK := fun u hu => compressedShiftAdj J hcomm_J u hu.le
      initial_null_on_K := fun u hu => pureShift_compressedShiftAdj_hasNullVectors 2 (by norm_num) u hu }
  refine ⟨K, inferInstance, inferInstance, inferInstance, ι, M,
    pureShift_compressedShiftAdj_ne_zero (c := 2) (u := 1) zero_lt_one (by norm_num), ?_⟩
  intro C
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 0)
  let k : ι := emb n
  have hk_ex : ∃ m : ℕ, emb m = k := ⟨n, rfl⟩
  have hfind : Nat.find hk_ex = n := emb.injective (Nat.find_spec hk_ex)
  have hzeros_k : zeros k = (1 / 2 : ℂ) + (((n + 1 : ℕ) : ℝ) : ℂ) * Complex.I := by
    dsimp only [zeros]
    simp only [hk_ex, ↓reduceDIte, hfind]
  let ek : ZeroSpace ι := lp.single 2 k (1 : ℂ)
  let x0 : K := U.symm ek
  have hx0_dom : x0 ∈ M.normalEndpointN.domain := by
    change U x0 ∈ (endpointN zeros).domain
    rw [show U x0 = ek from U.apply_symm_apply ek]
    change Memℓp (fun j => scatteringEig (zeros j) * ek j) 2
    have hfun : (fun j => scatteringEig (zeros j) * ek j) =
        ((lp.single 2 k (scatteringEig (zeros k)) : ZeroSpace ι) : ι → ℂ) := by
      funext j
      by_cases hj : j = k
      · subst hj; simp [ek, lp.single_apply]
      · simp [ek, lp.single_apply, hj]
    rw [hfun]
    exact lp.memℓp _
  refine ⟨⟨x0, hx0_dom⟩, ?_, ?_⟩
  · change ‖U.symm ek‖ = 1
    rw [U.symm.norm_map]
    simp [ek, lp.norm_single]
  · have hnorm_eq : ‖M.normalEndpointN ⟨x0, hx0_dom⟩‖ = ‖scatteringEig (zeros k)‖ := by
      change ‖U.symm (endpointN zeros ⟨U x0, hx0_dom⟩)‖ = ‖scatteringEig (zeros k)‖
      rw [U.symm.norm_map]
      have hvec : endpointN zeros ⟨U x0, hx0_dom⟩ =
          lp.single (E := fun _ : ι => ℂ) 2 k (scatteringEig (zeros k)) := by
        ext j
        change scatteringEig (zeros j) * (U x0) j =
          (lp.single (E := fun _ : ι => ℂ) 2 k (scatteringEig (zeros k))) j
        rw [show U x0 = ek from U.apply_symm_apply ek]
        by_cases hj : j = k
        · subst hj; simp [ek, lp.single_apply]
        · simp [ek, lp.single_apply, hj]
      rw [hvec]
      simp [lp.norm_single]
    rw [hnorm_eq, hzeros_k]
    have hsc : scatteringEig ((1 / 2 : ℂ) + (((n + 1 : ℕ) : ℝ) : ℂ) * Complex.I) =
        ((-((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [scatteringEig_re, scatteringEig_im]
    rw [hsc, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    have hC_le : C ≤ (n : ℝ) := le_trans (le_max_left C 0) hn.le
    push_cast
    linarith

end PulledBackUnboundedModel

#print axioms unboundedDiagOp_dense
#print axioms unboundedDiagOp_adjoint
#print axioms unboundedDiagOp_isSelfAdjoint_iff
#print axioms unboundedDiagOp_isNormal
#print axioms endpointH_isSelfAdjoint
#print axioms endpointN_domain_eq_endpointH_domain
#print axioms endpointN_eq_H_add_I_smul_C
#print axioms endpointN_isSelfAdjoint_iff
#print axioms endpointResolvent_two_sided
#print axioms endpointResolvent_strong_kernel_exclusion
#print axioms endpointSemigroup_sharpened_wall_of_defect_zero
#print axioms unbounded_modular_endpoint_theorem
#print axioms nonempty_nontrivial_unboundedModularEndpointModel

end ModularEndpoint.UnboundedNormalEndpoint
