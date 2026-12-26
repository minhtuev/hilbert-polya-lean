import ModularEndpoint.EssentialWall
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Normal Endpoint Decomposition & Semigroup Wall (`ModularEndpoint`, Theorem 1.1(3) & Corollary 1.2)

This module formalizes the spectral normal-endpoint layer from
*An Intrinsic Modular Hilbert–Pólya Operator as a Spectral Corollary of the Riemann Hypothesis*
(Hexagon `2612.07064v1`, Theorem 1.1(3), Corollary 1.2, and Proposition 1.3).

On the Hilbert space `ℓ²(ι, ℂ)` indexed by a family of critical-strip zeros `ρ : ι → ℂ`
(`0 ≤ (ρ k).re ≤ 1`), we construct:
1. The bounded self-adjoint off-critical defect operator `C` with eigenvalues `β_k - 1/2`,
   proving `‖C‖ ≤ 1/2`, `IsSelfAdjoint C`, and the exact RH equivalence
   `C = 0 ↔ ∀ k, (ρ k).re = 1/2`.
2. The damped endpoint semigroup `T_u = e^{-u/2} e^{i u N}` with eigenvalues `e^{-u ρ_k}`,
   proving `‖T_u‖ ≤ 1`, the uniform lower bound `e^{-u} ‖x‖ ≤ ‖T_u x‖` for all `u ≥ 0`,
   exact isometry of `e^{u/2} T_u` on the critical line (`C = 0`), and the full essential-norm
   and non-similarity wall via `ModularEndpoint.EssentialWall`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped InnerProductSpace ENNReal

namespace ModularEndpoint.SpectralEndpoint

/-- The `ℓ²(ι, ℂ)` Hilbert space of joint eigenspace coordinates. -/
noncomputable abbrev ZeroSpace (ι : Type*) := lp (fun _ : ι => ℂ) 2

/-- Construct a bounded diagonal multiplier operator on `ZeroSpace ι` from a uniformly bounded
complex multiplier `m : ι → ℂ` with `∀ k, ‖m k‖ ≤ M`. -/
noncomputable def diagOp {ι : Type*} (m : ι → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hm : ∀ k : ι, ‖m k‖ ≤ M) : ZeroSpace ι →L[ℂ] ZeroSpace ι :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨fun k => m k * x k, by
          have hx : Memℓp x 2 := lp.memℓp x
          change Memℓp (fun k => m k * x k) 2
          rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hx ⊢
          refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (hx.mul_left (M ^ 2))
          have hnorm : ‖m k * x k‖ ≤ M * ‖x k‖ := by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hm k) (norm_nonneg _)
          have hsq : ‖m k * x k‖ ^ (2 : ℝ) ≤ (M * ‖x k‖) ^ (2 : ℝ) :=
            Real.rpow_le_rpow (norm_nonneg _) hnorm (by norm_num)
          have h2 : ((2 : ENNReal).toReal) = (2 : ℝ) := by norm_num
          rw [h2]
          calc
            ‖m k * x k‖ ^ (2 : ℝ) ≤ (M * ‖x k‖) ^ (2 : ℝ) := hsq
            _ = M ^ (2 : ℝ) * ‖x k‖ ^ (2 : ℝ) := Real.mul_rpow hM (norm_nonneg _)
            _ = M ^ 2 * ‖x k‖ ^ (2 : ℝ) := by rw [Real.rpow_two]⟩
      map_add' := fun x y => by ext k; exact mul_add (m k) (x k) (y k)
      map_smul' := fun c x => by
        ext k
        change m k * (c * x k) = c * (m k * x k)
        ring }
    M
    (fun x => by
      have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have h2eq : (2 : ENNReal).toReal = 2 := by norm_num
      rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
      change (∑' k, ‖m k * x k‖ ^ (2 : ENNReal).toReal) ^ (1 / (2 : ENNReal).toReal) ≤
        M * (∑' k, ‖x k‖ ^ (2 : ENNReal).toReal) ^ (1 / (2 : ENNReal).toReal)
      rw [h2eq]
      have hx : Summable (fun k => ‖x k‖ ^ (2 : ℝ)) := by
        have := (memℓp_gen_iff h2).mp (lp.memℓp x)
        rwa [h2eq] at this
      have hmx : Summable (fun k => ‖m k * x k‖ ^ (2 : ℝ)) := by
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (hx.mul_left (M ^ 2))
        have hnorm : ‖m k * x k‖ ≤ M * ‖x k‖ := by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hm k) (norm_nonneg _)
        calc
          ‖m k * x k‖ ^ (2 : ℝ) ≤ (M * ‖x k‖) ^ (2 : ℝ) :=
            Real.rpow_le_rpow (norm_nonneg _) hnorm (by norm_num)
          _ = M ^ (2 : ℝ) * ‖x k‖ ^ (2 : ℝ) := Real.mul_rpow hM (norm_nonneg _)
          _ = M ^ 2 * ‖x k‖ ^ (2 : ℝ) := by rw [Real.rpow_two]
      have htsum : (∑' k, ‖m k * x k‖ ^ (2 : ℝ)) ≤ M ^ 2 * (∑' k, ‖x k‖ ^ (2 : ℝ)) := by
        rw [← tsum_mul_left]
        exact hmx.tsum_le_tsum (fun k => by
          have hnorm : ‖m k * x k‖ ≤ M * ‖x k‖ := by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hm k) (norm_nonneg _)
          calc
            ‖m k * x k‖ ^ (2 : ℝ) ≤ (M * ‖x k‖) ^ (2 : ℝ) :=
              Real.rpow_le_rpow (norm_nonneg _) hnorm (by norm_num)
            _ = M ^ (2 : ℝ) * ‖x k‖ ^ (2 : ℝ) := Real.mul_rpow hM (norm_nonneg _)
            _ = M ^ 2 * ‖x k‖ ^ (2 : ℝ) := by rw [Real.rpow_two]) (hx.mul_left (M ^ 2))
      have hsum_nonneg : 0 ≤ ∑' k, ‖x k‖ ^ (2 : ℝ) :=
        tsum_nonneg fun k => Real.rpow_nonneg (norm_nonneg _) _
      calc
        (∑' k, ‖m k * x k‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
            ≤ (M ^ 2 * ∑' k, ‖x k‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
              Real.rpow_le_rpow (tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
                htsum (by norm_num)
        _ = (M ^ 2) ^ (1 / (2 : ℝ)) * (∑' k, ‖x k‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
              Real.mul_rpow (sq_nonneg M) hsum_nonneg
        _ = M * (∑' k, ‖x k‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
              rw [← Real.rpow_two, ← Real.rpow_mul hM]
              norm_num)

@[simp]
lemma diagOp_apply {ι : Type*} (m : ι → ℂ) (M : ℝ) (hM : 0 ≤ M) (hm : ∀ k, ‖m k‖ ≤ M)
    (x : ZeroSpace ι) (k : ι) :
    diagOp m M hM hm x k = m k * x k :=
  rfl

lemma diagOp_norm_le {ι : Type*} (m : ι → ℂ) (M : ℝ) (hM : 0 ≤ M) (hm : ∀ k, ‖m k‖ ≤ M) :
    ‖diagOp m M hM hm‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ hM _

/-- A real-valued bounded diagonal multiplier on `ℓ²(ι, ℂ)` is self-adjoint. -/
theorem diagOp_isSelfAdjoint_of_real {ι : Type*} (r : ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hr : ∀ k, ‖(r k : ℂ)‖ ≤ M) :
    IsSelfAdjoint (diagOp (fun k => (r k : ℂ)) M hM hr) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪diagOp (fun k => (r k : ℂ)) M hM hr x, y⟫_ℂ =
    ⟪x, diagOp (fun k => (r k : ℂ)) M hM hr y⟫_ℂ
  rw [lp.inner_eq_tsum (𝕜 := ℂ), lp.inner_eq_tsum (𝕜 := ℂ)]
  congr 1
  funext k
  simp only [diagOp_apply, RCLike.inner_apply, Complex.conj_ofReal, map_mul]
  ring

/-- Uniform lower bound for a diagonal multiplier with `∀ k, c ≤ ‖m k‖` (`0 ≤ c`). -/
theorem diagOp_isBoundedBelow {ι : Type*} (m : ι → ℂ) (M c : ℝ) (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hm : ∀ k, ‖m k‖ ≤ M) (hlow : ∀ k, c ≤ ‖m k‖) :
    ModularEndpoint.EssentialWall.IsBoundedBelow (diagOp m M hM hm) c := by
  intro x
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2eq : (2 : ENNReal).toReal = 2 := by norm_num
  rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2, h2eq]
  have hx : Summable (fun k => ‖x k‖ ^ (2 : ℝ)) := by
    have := (memℓp_gen_iff h2).mp (lp.memℓp x)
    rwa [h2eq] at this
  have hmx : Summable (fun k => ‖diagOp m M hM hm x k‖ ^ (2 : ℝ)) := by
    have := (memℓp_gen_iff h2).mp (lp.memℓp (diagOp m M hM hm x))
    rwa [h2eq] at this
  have htsum : c ^ 2 * (∑' k, ‖x k‖ ^ (2 : ℝ)) ≤ ∑' k, ‖diagOp m M hM hm x k‖ ^ (2 : ℝ) := by
    rw [← tsum_mul_left]
    exact (hx.mul_left (c ^ 2)).tsum_le_tsum (fun k => by
      simp only [diagOp_apply, norm_mul]
      have hle : c * ‖x k‖ ≤ ‖m k‖ * ‖x k‖ :=
        mul_le_mul_of_nonneg_right (hlow k) (norm_nonneg _)
      calc
        c ^ 2 * ‖x k‖ ^ (2 : ℝ)
            = c ^ (2 : ℝ) * ‖x k‖ ^ (2 : ℝ) := by rw [Real.rpow_two c]
        _ = (c * ‖x k‖) ^ (2 : ℝ) := (Real.mul_rpow hc (norm_nonneg _)).symm
        _ ≤ (‖m k‖ * ‖x k‖) ^ (2 : ℝ) :=
            Real.rpow_le_rpow (mul_nonneg hc (norm_nonneg _)) hle (by norm_num)) hmx
  have hsum_nonneg : 0 ≤ ∑' k, ‖x k‖ ^ (2 : ℝ) :=
    tsum_nonneg fun k => Real.rpow_nonneg (norm_nonneg _) _
  calc
    c * (∑' k, ‖x k‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        = (c ^ 2) ^ (1 / (2 : ℝ)) * (∑' k, ‖x k‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hc]; norm_num
    _ = (c ^ 2 * ∑' k, ‖x k‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          (Real.mul_rpow (sq_nonneg c) hsum_nonneg).symm
    _ ≤ (∑' k, ‖diagOp m M hM hm x k‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow (mul_nonneg (sq_nonneg c) hsum_nonneg) htsum (by norm_num)

/-- Off-critical defect eigenvalue bound `‖((ρ k).re - 1/2 : ℂ)‖ ≤ 1/2` in the critical strip. -/
lemma defect_bound_of_strip {ι : Type*} (ρ : ι → ℂ)
    (hstrip : ∀ k, 0 ≤ (ρ k).re ∧ (ρ k).re ≤ 1) (k : ι) :
    ‖(((ρ k).re - 1 / 2 : ℝ) : ℂ)‖ ≤ (1 / 2 : ℝ) := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  have hk := hstrip k
  constructor <;> linarith

/-- The bounded self-adjoint off-critical defect operator `C` (`ModularEndpoint`, Theorem 1.1(3)). -/
noncomputable def defectOp {ι : Type*} (ρ : ι → ℂ)
    (hstrip : ∀ k, 0 ≤ (ρ k).re ∧ (ρ k).re ≤ 1) : ZeroSpace ι →L[ℂ] ZeroSpace ι :=
  diagOp (fun k => (((ρ k).re - 1 / 2 : ℝ) : ℂ)) (1 / 2) (by norm_num) (defect_bound_of_strip ρ hstrip)

/-- `‖C‖ ≤ 1/2`. -/
theorem defectOp_norm_le_half {ι : Type*} (ρ : ι → ℂ)
    (hstrip : ∀ k, 0 ≤ (ρ k).re ∧ (ρ k).re ≤ 1) :
    ‖defectOp ρ hstrip‖ ≤ (1 / 2 : ℝ) :=
  diagOp_norm_le _ _ _ _

/-- `C` is self-adjoint. -/
theorem defectOp_isSelfAdjoint {ι : Type*} (ρ : ι → ℂ)
    (hstrip : ∀ k, 0 ≤ (ρ k).re ∧ (ρ k).re ≤ 1) :
    IsSelfAdjoint (defectOp ρ hstrip) :=
  diagOp_isSelfAdjoint_of_real _ _ _ _

/--
**Exact RH Equivalence for the Defect Operator (`ModularEndpoint`, Theorem 1.1(3) & Corollary 1.2):**
`C = 0` if and only if every zero `ρ k` lies on the critical line `Re(ρ k) = 1/2`.
-/
theorem defectOp_eq_zero_iff_critical_line {ι : Type*} (ρ : ι → ℂ)
    (hstrip : ∀ k, 0 ≤ (ρ k).re ∧ (ρ k).re ≤ 1) :
    defectOp ρ hstrip = 0 ↔ ∀ k : ι, (ρ k).re = 1 / 2 := by
  constructor
  · intro hzero k
    classical
    have h1 : defectOp ρ hstrip (lp.single (E := fun _ : ι => ℂ) 2 k (1 : ℂ)) k = 0 := by
      rw [hzero]; rfl
    simp only [defectOp, diagOp_apply, lp.single_apply_self, mul_one] at h1
    have hreal : (ρ k).re - 1 / 2 = 0 := by exact_mod_cast h1
    linarith
  · intro hcrit
    ext x k
    simp only [defectOp, diagOp_apply, hcrit k, sub_self, Complex.ofReal_zero, zero_mul]
    rfl

/-- Contraction bound `‖e^{-u ρ_k}‖ ≤ 1` for `u ≥ 0` and `0 ≤ Re(ρ_k)`. -/
lemma endpoint_semigroup_eig_norm_le_one {ι : Type*} (ρ : ι → ℂ)
    (hstrip : ∀ k, 0 ≤ (ρ k).re ∧ (ρ k).re ≤ 1) {u : ℝ} (hu : 0 ≤ u) (k : ι) :
    ‖Complex.exp (-(u : ℂ) * ρ k)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have hre : (-(u : ℂ) * ρ k).re = -(u * (ρ k).re) := by
    simp [Complex.mul_re]
  rw [hre]
  exact Real.exp_le_one_iff.mpr (by nlinarith [(hstrip k).1])

/-- Lower bound `e^{-u} ≤ ‖e^{-u ρ_k}‖` for `u ≥ 0` and `Re(ρ_k) ≤ 1`. -/
lemma endpoint_semigroup_eig_norm_ge_exp_neg {ι : Type*} (ρ : ι → ℂ)
    (hstrip : ∀ k, 0 ≤ (ρ k).re ∧ (ρ k).re ≤ 1) {u : ℝ} (hu : 0 ≤ u) (k : ι) :
    Real.exp (-u) ≤ ‖Complex.exp (-(u : ℂ) * ρ k)‖ := by
  rw [Complex.norm_exp]
  have hre : (-(u : ℂ) * ρ k).re = -(u * (ρ k).re) := by
    simp [Complex.mul_re]
  rw [hre]
  exact Real.exp_le_exp.mpr (by nlinarith [(hstrip k).2])

/-- The damped endpoint semigroup `T_u = e^{-u/2} e^{i u N}` (`ModularEndpoint`, Theorem 1.1(3)). -/
noncomputable def endpointSemigroup {ι : Type*} (ρ : ι → ℂ)
    (hstrip : ∀ k, 0 ≤ (ρ k).re ∧ (ρ k).re ≤ 1) (u : ℝ) (hu : 0 ≤ u) :
    ZeroSpace ι →L[ℂ] ZeroSpace ι :=
  diagOp (fun k => Complex.exp (-(u : ℂ) * ρ k)) 1 zero_le_one
    (endpoint_semigroup_eig_norm_le_one ρ hstrip hu)

/-- `T_u` is a contraction: `‖T_u‖ ≤ 1`. -/
theorem endpointSemigroup_norm_le_one {ι : Type*} (ρ : ι → ℂ)
    (hstrip : ∀ k, 0 ≤ (ρ k).re ∧ (ρ k).re ≤ 1) (u : ℝ) (hu : 0 ≤ u) :
    ‖endpointSemigroup ρ hstrip u hu‖ ≤ 1 :=
  diagOp_norm_le _ _ _ _

/-- `T_u` is uniformly bounded below by `e^{-u}` for every `u ≥ 0`. -/
theorem endpointSemigroup_isBoundedBelow {ι : Type*} (ρ : ι → ℂ)
    (hstrip : ∀ k, 0 ≤ (ρ k).re ∧ (ρ k).re ≤ 1) (u : ℝ) (hu : 0 ≤ u) :
    ModularEndpoint.EssentialWall.IsBoundedBelow (endpointSemigroup ρ hstrip u hu) (Real.exp (-u)) :=
  diagOp_isBoundedBelow _ 1 (Real.exp (-u)) zero_le_one (Real.exp_pos (-u)).le
    (endpoint_semigroup_eig_norm_le_one ρ hstrip hu)
    (endpoint_semigroup_eig_norm_ge_exp_neg ρ hstrip hu)

/--
**Endpoint Essential-Norm & Non-Similarity Wall (`ModularEndpoint`, Proposition 1.3):**
Combining `endpointSemigroup_isBoundedBelow` with `EssentialWall.modular_endpoint_wall_at_u`,
any operator `S` with null vectors on finite-codimensional kernels lies at essential distance
at least `e^{-u}` from `endpointSemigroup ρ hstrip u hu` and is not boundedly similar to it.
-/
theorem endpointSemigroup_essential_wall {ι : Type*} (ρ : ι → ℂ)
    (hstrip : ∀ k, 0 ≤ (ρ k).re ∧ (ρ k).re ≤ 1) (u : ℝ) (hu : 0 ≤ u)
    {S : ZeroSpace ι →L[ℂ] ZeroSpace ι}
    (hS : ModularEndpoint.EssentialWall.HasNullVectorsOnFiniteCodim S) :
    (∀ K ∈ closure {F : ZeroSpace ι →L[ℂ] ZeroSpace ι |
        ModularEndpoint.EssentialWall.IsFiniteRankCLM F},
      Real.exp (-u) ≤ ‖S - (endpointSemigroup ρ hstrip u hu + K)‖) ∧
    ¬ ∃ B : ZeroSpace ι ≃L[ℂ] ZeroSpace ι,
      S = (B : ZeroSpace ι →L[ℂ] ZeroSpace ι) * endpointSemigroup ρ hstrip u hu *
          (B.symm : ZeroSpace ι →L[ℂ] ZeroSpace ι) :=
  ModularEndpoint.EssentialWall.modular_endpoint_wall_at_u u
    (endpointSemigroup_isBoundedBelow ρ hstrip u hu) hS

/--
Under the Riemann Hypothesis (`∀ k, (ρ k).re = 1/2`), the rescaled endpoint group
`e^{u/2} • T_u` is an exact isometry (`‖e^{u/2} • T_u x‖ = ‖x‖`).
-/
theorem rescaled_endpointSemigroup_isometry_of_critical_line {ι : Type*} (ρ : ι → ℂ)
    (hstrip : ∀ k, 0 ≤ (ρ k).re ∧ (ρ k).re ≤ 1)
    (hcrit : ∀ k : ι, (ρ k).re = 1 / 2) (u : ℝ) (hu : 0 ≤ u) (x : ZeroSpace ι) :
    ‖(Real.exp (u / 2) : ℂ) • endpointSemigroup ρ hstrip u hu x‖ = ‖x‖ := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2eq : (2 : ENNReal).toReal = 2 := by norm_num
  rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2, h2eq]
  congr 1
  congr 1
  funext k
  change ‖(Real.exp (u / 2) : ℂ) * (Complex.exp (-(u : ℂ) * ρ k) * x k)‖ ^ (2 : ℝ) =
    ‖x k‖ ^ (2 : ℝ)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_exp]
  have hre : (-(u : ℂ) * ρ k).re = -(u / 2) := by
    simp [Complex.mul_re, hcrit k]
    ring
  rw [hre, ← mul_assoc, ← Real.exp_add]
  simp

#print axioms defectOp_isSelfAdjoint
#print axioms defectOp_eq_zero_iff_critical_line
#print axioms endpointSemigroup_essential_wall
#print axioms rescaled_endpointSemigroup_isometry_of_critical_line

end ModularEndpoint.SpectralEndpoint
