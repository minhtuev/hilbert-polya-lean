import ModularEndpoint.ScatteringInnerProperties
import ModularEndpoint.EssentialWall
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic

/-!
# Concrete Hardy / Lax–Phillips Model Space & Reproducing-Kernel Null Sequence (`ModularEndpoint`, §§3, 8 & Prop. 1.3)

This module constructs the concrete Lax–Phillips / Paley–Wiener Hardy model space and proves
`HasNullVectorsOnFiniteCodim` for the concrete compressed shift adjoint `Z(u)*` from projected
reproducing kernels (`ModularEndpoint`, §3, §8, and Proposition 1.3):

1. **General Weak-Null-Sequence Criterion (`hasNullVectorsOnFiniteCodim_of_weaklyNull_unit_seq`):**
   On ANY complex Hilbert space `E`, a sequence of unit vectors `v n → 0` weakly with `‖S (v n)‖ → 0`
   automatically implies `HasNullVectorsOnFiniteCodim S`.
2. **Concrete Hardy / Lax–Phillips Translation Space `HardySpace := Lp ℂ 2 (volume.restrict (Ioi 0))`:**
   - Concrete right-shift isometry semigroup `rightShift (u : ℝ) (hu : 0 ≤ u) : HardySpace →L[ℂ] HardySpace`
     (`(S(u) f)(t) = if u < t then f(t - u) else 0`, proved `‖S(u) f‖ = ‖f‖`);
   - Concrete left-shift adjoint semigroup `leftShift (u : ℝ) (hu : 0 ≤ u) : HardySpace →L[ℂ] HardySpace`
     (`(S*(u) f)(t) = f(t + u)`, proved `⟪S(u) f, g⟫ = ⟪f, S*(u) g⟫`, `‖S*(u)‖ ≤ 1`).
3. **Concrete Reproducing Kernels `expKernel a ha` (`t ↦ e^{-a t}`, `a > 0`):**
   - Exact norm `‖expKernel a ha‖² = 1 / (2 a)` and inner product `⟪k_a, k_b⟫ = 1 / (a + b)`;
   - Exact left-shift eigenfunction law: `leftShift u hu (expKernel a ha) = e^{-u a} • expKernel a ha`;
   - Exact **weak nullity** of the normalized kernels `normalizedKernel a := √(2 a) • expKernel a`
     as `a → +∞`: `∀ f : HardySpace, Tendsto (fun n => ⟪f, normalizedKernel (n + 1)⟫) atTop (nhds 0)`.
4. **Concrete Model Space `ModelSpace J := (LinearMap.range J.toLinearMap)ᗮ` & Compressed Shift `Z_J(u)`:**
   - For ANY shift-commuting isometry `J : HardySpace →L[ℂ] HardySpace` whose reproducing-kernel
     evaluation has symbol `θ : ℝ → ℂ` (`∀ a > 0, ∀ f, ⟪k_a, J f⟫ = θ a * ⟪k_a, f⟫`) obeying
     `Tendsto θ atTop (nhds 0)`, the concrete projected reproducing kernels `P_M k_a / ‖P_M k_a‖`
     satisfy `‖Z_J(u)* v_a‖ → 0` and `v_a → 0` weakly, proving
     **`HasNullVectorsOnFiniteCodim (compressedShiftAdj J u hu)`** for every `u > 0`!
   - Specialized directly to:
     * any inner isometry with the concrete zeta scattering symbol `modularTheta` (using
       `modularTheta_tendsto_zero_real_ray` proved in `ScatteringInnerProperties.lean`);
     * the 100% concrete pure-shift inner isometry `J = rightShift c hc` (`c > 0`), whose model
       space `ModelSpace (rightShift c hc)` (`≅ L²(0, c)`) carries a genuinely **NONZERO** compressed
       shift adjoint `compressedShiftAdj (rightShift c hc) u hu` (for `0 < u < c`) proved to obey
       `HasNullVectorsOnFiniteCodim`!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal
open ModularEndpoint.EssentialWall
open ModularEndpoint.ScatteringInnerProperties

namespace ModularEndpoint.HardyModelSpace

section GeneralWeakNullCriterion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma orth_proj_decomp (K : Submodule ℂ E) [K.HasOrthogonalProjection] (x : E) :
    (K.orthogonalProjectionOnto x : E) + ((Kᗮ).orthogonalProjectionOnto x : E) = x := by
  have hmem : x - (K.orthogonalProjectionOnto x : E) ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hu_eq : K.starProjection u = u :=
      congrArg Subtype.val (K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨u, hu⟩)
    have hsym : ⟪u, K.starProjection x⟫_ℂ = ⟪K.starProjection u, x⟫_ℂ :=
      (K.starProjection_isSymmetric u x).symm
    rw [inner_sub_right]
    change ⟪u, x⟫_ℂ - ⟪u, K.starProjection x⟫_ℂ = 0
    rw [hsym, hu_eq, sub_self]
  have hP2_sub : ((Kᗮ).orthogonalProjectionOnto (x - (K.orthogonalProjectionOnto x : E)) : E) =
      x - (K.orthogonalProjectionOnto x : E) :=
    congrArg Subtype.val ((Kᗮ).orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hmem⟩)
  have hP2_K : ((Kᗮ).orthogonalProjectionOnto (K.orthogonalProjectionOnto x : E) : E) = 0 := by
    have hmem_orth : (K.orthogonalProjectionOnto x : E) ∈ (Kᗮ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have h0 := (Submodule.mem_orthogonal K w).mp hw _ (K.orthogonalProjectionOnto x).2
      have := congrArg star h0
      simpa [inner_conj_symm] using this
    exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hmem_orth)
  have hP2_eq : ((Kᗮ).orthogonalProjectionOnto x : E) = x - (K.orthogonalProjectionOnto x : E) := by
    have hsplit : x = (x - (K.orthogonalProjectionOnto x : E)) + (K.orthogonalProjectionOnto x : E) := by abel
    conv_lhs => rw [hsplit]
    rw [map_add, Submodule.coe_add, hP2_sub, hP2_K, add_zero]
  rw [hP2_eq]
  abel

private lemma tendsto_sum_zero {ι : Type*} {F : Type*} [NormedAddCommGroup F]
    (s : Finset ι) (f : ι → ℕ → F) (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun n : ℕ => ∑ i ∈ s, f i n) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd := h1.add h2
    rw [add_zero] at hadd
    exact hadd.congr fun n => (Finset.sum_insert ha).symm

/-- **General Weakly-Null Unit Sequence Criterion (`ModularEndpoint`, §8):**
If `v : ℕ → E` is a sequence of unit vectors converging weakly to `0` (`∀ w, ⟪w, v n⟫ → 0`) such
that `‖S (v n)‖ → 0`, then `HasNullVectorsOnFiniteCodim S`. -/
theorem hasNullVectorsOnFiniteCodim_of_weaklyNull_unit_seq
    {S : E →L[ℂ] E} (v : ℕ → E)
    (hv_norm : ∀ n : ℕ, ‖v n‖ = 1)
    (hv_weak : ∀ w : E, Tendsto (fun n : ℕ => ⟪w, v n⟫_ℂ) atTop (nhds 0))
    (hv_S : Tendsto (fun n : ℕ => ‖S (v n)‖) atTop (nhds 0)) :
    HasNullVectorsOnFiniteCodim S := by
  intro F hF ε hε
  let K : Submodule ℂ E := LinearMap.ker F.toLinearMap
  have hK_closed : IsClosed (K : Set E) := isClosed_eq F.continuous continuous_const
  let : CompleteSpace K := hK_closed.completeSpace_coe
  let : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  let : CompleteSpace (Kᗮ) := (Submodule.isClosed_orthogonal K).completeSpace_coe
  let : (Kᗮ).HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace (Kᗮ)
  let : FiniteDimensional ℂ (LinearMap.range F.toLinearMap) := hF
  let : FiniteDimensional ℂ (Kᗮ) := by
    let φ : Kᗮ →ₗ[ℂ] LinearMap.range F.toLinearMap :=
      { toFun := fun x => ⟨F x.1, ⟨x.1, rfl⟩⟩
        map_add' := fun x y => Subtype.ext (map_add F x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul F c x.1) }
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      have hF0 : F (x.1 - y.1) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val hxy)
      have hmemK : x.1 - y.1 ∈ K := hF0
      have hmemKorth : x.1 - y.1 ∈ Kᗮ := Submodule.sub_mem _ x.2 y.2
      have hinner0 : ⟪x.1 - y.1, x.1 - y.1⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal K _).mp hmemKorth _ hmemK
      exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hinner0))
    exact Module.Finite.of_injective φ hφ_inj
  let b := stdOrthonormalBasis ℂ (Kᗮ)
  let PK : E →L[ℂ] K := K.orthogonalProjectionOnto
  let PKorth : E →L[ℂ] Kᗮ := (Kᗮ).orthogonalProjectionOnto
  have hPKorth_zero : Tendsto (fun n : ℕ => ‖(PKorth (v n) : E)‖) atTop (nhds 0) := by
    have hlim_vec : Tendsto (fun n : ℕ => PKorth (v n)) atTop (nhds 0) := by
      have hexp : ∀ n : ℕ, PKorth (v n) = ∑ i, ⟪b i, PKorth (v n)⟫_ℂ • b i := fun n =>
        (b.sum_repr' (PKorth (v n))).symm
      have hterm : ∀ i, Tendsto (fun n : ℕ => ⟪b i, PKorth (v n)⟫_ℂ • b i) atTop (nhds 0) := by
        intro i
        have hinner_eq : ∀ n : ℕ, ⟪b i, PKorth (v n)⟫_ℂ = ⟪((b i : Kᗮ) : E), v n⟫_ℂ := by
          intro n
          have hsplit := orth_proj_decomp K (v n)
          have horth : ⟪((b i : Kᗮ) : E), (PK (v n) : E)⟫_ℂ = 0 := by
            have h0 := (Submodule.mem_orthogonal K _).mp (b i).2 (PK (v n) : E) (PK (v n)).2
            have := congrArg star h0
            simpa [inner_conj_symm] using this
          change ⟪((b i : Kᗮ) : E), (PKorth (v n) : E)⟫_ℂ = _
          conv_rhs => rw [← hsplit]
          rw [inner_add_right, horth, zero_add]
        have h1 : Tendsto (fun n : ℕ => ⟪b i, PKorth (v n)⟫_ℂ) atTop (nhds 0) :=
          (hv_weak ((b i : Kᗮ) : E)).congr fun n => (hinner_eq n).symm
        simpa using h1.smul_const (b i)
      have hsum := tendsto_sum_zero Finset.univ (fun i n => ⟪b i, PKorth (v n)⟫_ℂ • b i)
        (fun i _ => hterm i)
      exact hsum.congr fun n => (hexp n).symm
    have hnorm : Tendsto (fun n : ℕ => ‖PKorth (v n)‖) atTop (nhds ‖(0 : Kᗮ)‖) :=
      (continuous_norm.tendsto (0 : Kᗮ)).comp hlim_vec
    rw [norm_zero] at hnorm
    exact hnorm
  have hPK_norm : Tendsto (fun n : ℕ => ‖(PK (v n) : E)‖) atTop (nhds 1) := by
    have hsq : ∀ n : ℕ, ‖(PK (v n) : E)‖ ^ 2 + ‖(PKorth (v n) : E)‖ ^ 2 = 1 := by
      intro n
      have hsplit := orth_proj_decomp K (v n)
      have horth : ⟪(PK (v n) : E), (PKorth (v n) : E)⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal K _).mp (PKorth (v n)).2 _ (PK (v n)).2
      have hpyth : ‖(PK (v n) : E) + (PKorth (v n) : E)‖ ^ 2 =
          ‖(PK (v n) : E)‖ ^ 2 + ‖(PKorth (v n) : E)‖ ^ 2 := by
        rw [norm_add_sq (𝕜 := ℂ), horth, RCLike.zero_re]
        ring
      rw [hsplit, hv_norm n, one_pow] at hpyth
      exact hpyth.symm
    have hsq_lim : Tendsto (fun n : ℕ => ‖(PK (v n) : E)‖ ^ 2) atTop (nhds 1) := by
      have h1 : Tendsto (fun n : ℕ => 1 - ‖(PKorth (v n) : E)‖ ^ 2) atTop (nhds (1 - 0 ^ 2)) :=
        tendsto_const_nhds.sub (hPKorth_zero.pow 2)
      simp only [zero_pow two_ne_zero, sub_zero] at h1
      exact h1.congr fun n => by linarith [hsq n]
    have hrt := (Real.continuous_sqrt.tendsto 1).comp hsq_lim
    simp only [Real.sqrt_one] at hrt
    exact hrt.congr fun n => Real.sqrt_sq (norm_nonneg _)
  have hSPK_zero : Tendsto (fun n : ℕ => ‖S (PK (v n) : E)‖) atTop (nhds 0) := by
    have hle : ∀ n : ℕ, ‖S (PK (v n) : E)‖ ≤ ‖S (v n)‖ + ‖S‖ * ‖(PKorth (v n) : E)‖ := by
      intro n
      have hsplit : (PK (v n) : E) = v n - (PKorth (v n) : E) :=
        eq_sub_of_add_eq (orth_proj_decomp K (v n))
      rw [hsplit, map_sub]
      have h1 := norm_sub_le (S (v n)) (S (PKorth (v n) : E))
      have h2 := S.le_opNorm (PKorth (v n) : E)
      linarith
    have hrhs : Tendsto (fun n : ℕ => ‖S (v n)‖ + ‖S‖ * ‖(PKorth (v n) : E)‖) atTop (nhds 0) := by
      simpa using hv_S.add (hPKorth_zero.const_mul ‖S‖)
    exact squeeze_zero (fun _ => norm_nonneg _) hle hrhs
  have hev1 : ∀ᶠ n in atTop, (1 / 2 : ℝ) < ‖(PK (v n) : E)‖ :=
    hPK_norm.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hev2 : ∀ᶠ n in atTop, ‖S (PK (v n) : E)‖ < ε / 2 :=
    hSPK_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))
  obtain ⟨N, hN1, hN2⟩ := (hev1.and hev2).exists
  have hnorm_pos : 0 < ‖(PK (v N) : E)‖ := by linarith
  let x : E := ((‖(PK (v N) : E)‖ : ℂ)⁻¹) • (PK (v N) : E)
  refine ⟨x, ?_, ?_, ?_⟩
  · dsimp only [x]
    rw [map_smul]
    have hFK : F (PK (v N) : E) = 0 := (PK (v N)).2
    rw [hFK, smul_zero]
  · dsimp only [x]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnorm_pos,
      inv_mul_cancel₀ hnorm_pos.ne']
  · dsimp only [x]
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnorm_pos,
      inv_mul_eq_div, div_lt_iff₀ hnorm_pos]
    nlinarith

end GeneralWeakNullCriterion

section ConcreteHardySpace

/-- Concrete measure on `(0, ∞)` for the Lax–Phillips / Paley–Wiener Hardy space. -/
noncomputable abbrev halfLineMeasure : Measure ℝ :=
  volume.restrict (Set.Ioi (0 : ℝ))

/-- Concrete Lax–Phillips / Paley–Wiener Hardy space `H²(Re q > 0) ≅ L²((0, ∞), dt)`. -/
noncomputable abbrev HardySpace := Lp ℂ 2 halfLineMeasure

private lemma hardy_norm_sq (f : HardySpace) :
    ‖f‖ ^ 2 = ∫ t : ℝ, ‖(f : ℝ → ℂ) t‖ ^ 2 ∂halfLineMeasure := by
  have hre : ‖f‖ ^ 2 = (inner ℂ f f).re := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  rw [hre, L2.inner_def, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner f f)]
  congr 1 with t
  change (inner ℂ ((f : ℝ → ℂ) t) ((f : ℝ → ℂ) t)).re = ‖(f : ℝ → ℂ) t‖ ^ 2
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast

/-- Tail integral identity `∫_{t > δ} e^{-c t} dt = e^{-c δ} / c` for `c > 0`, proved via FTC on `(δ, ∞)`. -/
lemma integral_exp_neg_mul_Ioi_shift {c δ : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi δ, Real.exp (-(c * t)) = Real.exp (-(c * δ)) / c := by
  let F : ℝ → ℝ := fun t => -(Real.exp (-(c * t)) / c)
  have hderiv : ∀ t ∈ Set.Ici δ, HasDerivAt F (Real.exp (-(c * t))) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => -(c * s)) (-c) t := by
      have h1 : HasDerivAt (fun s : ℝ => c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
      exact h1.neg
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(c * s))) (Real.exp (-(c * t)) * (-c)) t :=
      hlin.exp
    have hdiv := (hexp.div_const c).neg
    refine hdiv.congr_deriv ?_
    field_simp [hc.ne']
  have htend : Tendsto F atTop (nhds 0) := by
    have hneg : Tendsto (fun t : ℝ => -(c * t)) atTop atBot := by
      rw [tendsto_neg_atBot_iff]
      exact tendsto_id.const_mul_atTop hc
    have h0 : Tendsto (fun t : ℝ => Real.exp (-(c * t))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa [F] using (h0.div_const c).neg
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-(c * t))) (Set.Ioi δ) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -c < 0) δ).congr_fun (fun t _ => by ring_nf) measurableSet_Ioi
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [hftc]
  simp [F]

/-- Integral identity `∫_{t > 0} e^{-c t} dt = 1 / c` for `c > 0`. -/
lemma integral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c * t)) = 1 / c := by
  simpa using integral_exp_neg_mul_Ioi_shift (c := c) (δ := 0) hc

private lemma measurePreserving_sub_Ioi (u : ℝ) :
    MeasurePreserving (fun t : ℝ => t - u) (volume.restrict (Set.Ioi u)) halfLineMeasure := by
  have hpre : (fun t : ℝ => t - u) ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi u := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro h <;> linarith
  have hmp := (measurePreserving_sub_right volume u).restrict_preimage (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
  simpa [halfLineMeasure, hpre] using hmp

private lemma measurePreserving_add_Ioi (u : ℝ) :
    MeasurePreserving (fun t : ℝ => t + u) halfLineMeasure (volume.restrict (Set.Ioi u)) := by
  have hpre : (fun t : ℝ => t + u) ⁻¹' Set.Ioi u = Set.Ioi (0 : ℝ) := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro h <;> linarith
  have hmp := (measurePreserving_add_right volume u).restrict_preimage (s := Set.Ioi u) measurableSet_Ioi
  simpa [halfLineMeasure, hpre] using hmp

private lemma expKernel_memLp (a : ℝ) (ha : 0 < a) :
    MemLp (fun t : ℝ => Complex.exp (-(a : ℂ) * (t : ℂ))) 2 halfLineMeasure := by
  rw [memLp_two_iff_integrable_sq_norm]
  · have hnorm_eq : ∀ t : ℝ, ‖Complex.exp (-(a : ℂ) * (t : ℂ))‖ ^ 2 = Real.exp (-((2 * a) * t)) := by
      intro t
      rw [Complex.norm_exp]
      have hre : (-(a : ℂ) * (t : ℂ)).re = -(a * t) := by simp
      rw [hre, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    simp_rw [hnorm_eq]
    exact (integrableOn_exp_mul_Ioi (by linarith : -(2 * a) < 0) 0).congr_fun
      (fun t _ => by ring_nf) measurableSet_Ioi
  · exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable

/-- Concrete reproducing kernel `k_a(t) = e^{-a t}` (`a > 0`) in `HardySpace = L²((0, ∞), dt)`. -/
noncomputable def expKernel (a : ℝ) (ha : 0 < a) : HardySpace :=
  (expKernel_memLp a ha).toLp _

private lemma expKernel_ae (a : ℝ) (ha : 0 < a) :
    ((expKernel a ha : HardySpace) : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun t : ℝ => Complex.exp (-(a : ℂ) * (t : ℂ)) :=
  (expKernel_memLp a ha).coeFn_toLp

/-- Exact squared norm `‖expKernel a ha‖² = 1 / (2 a)`. -/
theorem expKernel_norm_sq (a : ℝ) (ha : 0 < a) :
    ‖expKernel a ha‖ ^ 2 = 1 / (2 * a) := by
  rw [hardy_norm_sq]
  have h1 : ∫ t : ℝ, ‖((expKernel a ha : HardySpace) : ℝ → ℂ) t‖ ^ 2 ∂halfLineMeasure =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-((2 * a) * t)) := by
    refine integral_congr_ae ?_
    filter_upwards [expKernel_ae a ha] with t ht
    rw [ht, Complex.norm_exp]
    have hre : (-(a : ℂ) * (t : ℂ)).re = -(a * t) := by simp
    rw [hre, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  rw [h1]
  exact integral_exp_neg_mul_Ioi (by linarith)

theorem expKernel_norm (a : ℝ) (ha : 0 < a) :
    ‖expKernel a ha‖ = 1 / Real.sqrt (2 * a) := by
  have hsq := expKernel_norm_sq a ha
  have h2 : (1 / Real.sqrt (2 * a)) ^ 2 = 1 / (2 * a) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
  nlinarith [norm_nonneg (expKernel a ha), show (0 : ℝ) ≤ 1 / Real.sqrt (2 * a) by positivity]

/-- Exact reproducing kernel inner product `⟪expKernel a ha, expKernel b hb⟫_ℂ = 1 / (a + b)`. -/
theorem expKernel_inner (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ⟪expKernel a ha, expKernel b hb⟫_ℂ = ((1 / (a + b) : ℝ) : ℂ) := by
  rw [L2.inner_def]
  have h1 : ∫ t : ℝ, inner ℂ ((expKernel a ha : ℝ → ℂ) t) ((expKernel b hb : ℝ → ℂ) t) ∂halfLineMeasure =
      ∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-((a + b) * t)) : ℝ) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [expKernel_ae a ha, expKernel_ae b hb] with t hta htb
    rw [hta, htb, RCLike.inner_apply]
    have hconj : (starRingEnd ℂ) (Complex.exp (-(a : ℂ) * (t : ℂ))) =
        Complex.exp (-(a : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_conj]; simp
    rw [hconj, ← Complex.exp_add]
    have hcast : -(b : ℂ) * (t : ℂ) + -(a : ℂ) * (t : ℂ) = (((-((a + b) * t) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_exp]
  rw [h1]
  have hint_r : IntegrableOn (fun t : ℝ => Real.exp (-((a + b) * t))) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -(a + b) < 0) 0).congr_fun
      (fun t _ => by ring_nf) measurableSet_Ioi
  have hcomm := Complex.ofRealCLM.integral_comp_comm hint_r
  change ∫ t in Set.Ioi (0 : ℝ), Complex.ofRealCLM (Real.exp (-((a + b) * t))) = _
  rw [hcomm, Complex.ofRealCLM_apply, integral_exp_neg_mul_Ioi (by linarith)]

/-- Normalized reproducing kernel `e_a := √(2 a) • expKernel a ha` (`‖e_a‖ = 1`). -/
noncomputable def normalizedKernel (a : ℝ) (ha : 0 < a) : HardySpace :=
  ((Real.sqrt (2 * a) : ℝ) : ℂ) • expKernel a ha

theorem normalizedKernel_norm (a : ℝ) (ha : 0 < a) :
    ‖normalizedKernel a ha‖ = 1 := by
  unfold normalizedKernel
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    expKernel_norm a ha]
  have hpos : Real.sqrt (2 * a) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  field_simp [hpos]

private lemma normalizedKernel_ae (a : ℝ) (ha : 0 < a) :
    ((normalizedKernel a ha : HardySpace) : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun t : ℝ => ((Real.sqrt (2 * a) : ℝ) : ℂ) * Complex.exp (-(a : ℂ) * (t : ℂ)) := by
  filter_upwards [Lp.coeFn_smul ((Real.sqrt (2 * a) : ℝ) : ℂ) (expKernel a ha),
    expKernel_ae a ha] with t h1 h2
  change (((((Real.sqrt (2 * a) : ℝ) : ℂ) • expKernel a ha : HardySpace) : ℝ → ℂ) t) = _
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]

/-- **Weak Nullity of Normalized Reproducing Kernels (`ModularEndpoint`, §8):**
For EVERY `f : HardySpace`, `⟪f, normalizedKernel (n + 1)⟫_ℂ → 0` as `n → ∞`. -/
theorem normalizedKernel_tendsto_weak_zero (f : HardySpace) :
    Tendsto (fun n : ℕ => ⟪f, normalizedKernel ((n : ℝ) + 1) (by positivity)⟫_ℂ) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  have hf_sq : Integrable (fun t : ℝ => ‖(f : ℝ → ℂ) t‖ ^ 2) halfLineMeasure :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hsmall_lim : Tendsto (fun m : ℕ => ∫ t : ℝ,
      Set.indicator (Set.Ioc (0 : ℝ) (1 / ((m : ℝ) + 1))) (fun t => ‖(f : ℝ → ℂ) t‖ ^ 2) t
        ∂halfLineMeasure) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ t : ℝ, (0 : ℝ) ∂halfLineMeasure := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun t => ‖(f : ℝ → ℂ) t‖ ^ 2)
      (fun m => hf_sq.aestronglyMeasurable.indicator measurableSet_Ioc) hf_sq
      (fun m => Eventually.of_forall fun t => ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => sq_nonneg _) t)]
      exact Set.indicator_le_self' (fun _ _ => sq_nonneg _) t
    · change ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), _
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with t ht
      simp only [Set.mem_Ioi] at ht
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / t)
      refine tendsto_atTop_of_eventually_const (i₀ := M) fun m hm => ?_
      have hlt : 1 / ((m : ℝ) + 1) < t := by
        rw [div_lt_iff₀ (by positivity)]
        have hm' : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        have h1 : 1 / t < (m : ℝ) + 1 := by linarith
        have h2 := (div_lt_iff₀ ht).mp h1
        linarith
      have hnot : t ∉ Set.Ioc (0 : ℝ) (1 / ((m : ℝ) + 1)) := fun h => by linarith [h.2]
      rw [← h0, Set.indicator_of_notMem hnot]
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hsmall_lim) ((ε / 2) ^ 2) (by positivity)
  set δ : ℝ := 1 / ((M : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  have hsmall : ∫ t : ℝ, Set.indicator (Set.Ioc 0 δ) (fun t => ‖(f : ℝ → ℂ) t‖ ^ 2) t
      ∂halfLineMeasure < (ε / 2) ^ 2 := by
    have h := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun t =>
      Set.indicator_nonneg (fun _ _ => sq_nonneg _) t)] at h
    exact h
  have htail_lim : Tendsto (fun n : ℕ => ‖f‖ * Real.exp (-(((n : ℝ) + 1) * δ))) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => -(((n : ℝ) + 1) * δ)) atTop atBot := by
      rw [tendsto_neg_atBot_iff]
      exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hδ_pos
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul ‖f‖
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  set a : ℝ := (n : ℝ) + 1
  have ha : 0 < a := by positivity
  let kfn : ℝ → ℝ := fun t => Real.sqrt (2 * a) * Real.exp (-(a * t))
  have hinner_eq : ⟪f, normalizedKernel a ha⟫_ℂ =
      ∫ t : ℝ, inner ℂ ((f : ℝ → ℂ) t) (((Real.sqrt (2 * a) : ℝ) : ℂ) * Complex.exp (-(a : ℂ) * (t : ℂ)))
        ∂halfLineMeasure := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [normalizedKernel_ae a ha] with t ht
    rw [ht]
  have hnorm_le : ‖⟪f, normalizedKernel a ha⟫_ℂ‖ ≤
      ∫ t : ℝ, ‖(f : ℝ → ℂ) t‖ * kfn t ∂halfLineMeasure := by
    rw [hinner_eq]
    refine le_trans (norm_integral_le_integral_norm _) ?_
    refine le_of_eq (integral_congr_ae (Eventually.of_forall fun t => ?_))
    dsimp only [kfn]
    rw [RCLike.inner_apply, norm_mul, Complex.norm_conj, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
    have hre : (-(a : ℂ) * (t : ℂ)).re = -(a * t) := by simp
    rw [hre, mul_comm]
  have hcs : ∀ (g h : ℝ → ℝ), Integrable (fun t => g t ^ 2) halfLineMeasure →
      Integrable (fun t => h t ^ 2) halfLineMeasure →
      Integrable (fun t => g t * h t) halfLineMeasure →
      (∀ t, 0 ≤ g t) → (∀ t, 0 ≤ h t) →
      ∫ t, g t * h t ∂halfLineMeasure ≤
        Real.sqrt (∫ t, g t ^ 2 ∂halfLineMeasure) * Real.sqrt (∫ t, h t ^ 2 ∂halfLineMeasure) := by
    intro g h hg2 hh2 hgh hg_nn hh_nn
    set A := ∫ t, g t ^ 2 ∂halfLineMeasure
    set B := ∫ t, h t ^ 2 ∂halfLineMeasure
    have hA_nn : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
    have hB_nn : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
    by_cases hA0 : A = 0
    · have hzero : ∫ t, g t * h t ∂halfLineMeasure = 0 := by
        have hga : (fun t => g t ^ 2) =ᵐ[halfLineMeasure] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hg2).mp hA0
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hga] with t ht
        have hgt : g t = 0 := sq_eq_zero_iff.mp ht
        simp [hgt]
      rw [hzero, hA0, Real.sqrt_zero, zero_mul]
    · by_cases hB0 : B = 0
      · have hzero : ∫ t, g t * h t ∂halfLineMeasure = 0 := by
          have hhb : (fun t => h t ^ 2) =ᵐ[halfLineMeasure] 0 :=
            (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hh2).mp hB0
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hhb] with t ht
          have hht : h t = 0 := sq_eq_zero_iff.mp ht
          simp [hht]
        rw [hzero, hB0, Real.sqrt_zero, mul_zero]
      · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
        set c := Real.sqrt (B / A)
        have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hB_pos hA_pos)
        have hpt : ∀ t, g t * h t ≤ (c / 2) * g t ^ 2 + (1 / (2 * c)) * h t ^ 2 := by
          intro t
          have hsq : 0 ≤ (Real.sqrt c * g t - (Real.sqrt c)⁻¹ * h t) ^ 2 := sq_nonneg _
          rw [sub_sq, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hc_pos.le] at hsq
          have hmid : 2 * (Real.sqrt c * g t) * ((Real.sqrt c)⁻¹ * h t) = 2 * (g t * h t) := by
            have hsr : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
            field_simp [hsr]
          rw [hmid] at hsq
          have hdiv : (c / 2) * g t ^ 2 + (1 / (2 * c)) * h t ^ 2 =
              (c * g t ^ 2 + c⁻¹ * h t ^ 2) / 2 := by field_simp [hc_pos.ne']
          linarith
        have hrhs_int : Integrable (fun t => (c / 2) * g t ^ 2 + (1 / (2 * c)) * h t ^ 2) halfLineMeasure :=
          (hg2.const_mul (c / 2)).add (hh2.const_mul (1 / (2 * c)))
        have hint_le := integral_mono hgh hrhs_int hpt
        rw [integral_add (hg2.const_mul (c / 2)) (hh2.const_mul (1 / (2 * c))),
          integral_const_mul, integral_const_mul] at hint_le
        have hval : (c / 2) * A + (1 / (2 * c)) * B = Real.sqrt A * Real.sqrt B := by
          have hc_eq : c = Real.sqrt B / Real.sqrt A := Real.sqrt_div hB_nn A
          have hsrA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
          have hsrB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
          rw [hc_eq]
          field_simp [hsrA, hsrB]
          rw [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
          ring
        linarith
  have hk2_int : Integrable (fun t => kfn t ^ 2) halfLineMeasure := by
    have heq : (fun t => kfn t ^ 2) = fun t => (2 * a) * Real.exp (-((2 * a) * t)) := by
      funext t; dsimp only [kfn]; rw [mul_pow, Real.sq_sqrt (by linarith), ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    rw [heq]
    exact ((integrableOn_exp_mul_Ioi (by linarith : -(2 * a) < 0) 0).congr_fun
      (fun t _ => by ring_nf) measurableSet_Ioi).const_mul (2 * a)
  have hprod_int : Integrable (fun t => ‖(f : ℝ → ℂ) t‖ * kfn t) halfLineMeasure := by
    have h1 := L2.integrable_inner (𝕜 := ℂ) f (normalizedKernel a ha)
    refine h1.norm.congr ?_
    filter_upwards [normalizedKernel_ae a ha] with t ht
    rw [ht, RCLike.inner_apply, norm_mul, Complex.norm_conj,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_exp]
    have hre : (-(a : ℂ) * (t : ℂ)).re = -(a * t) := by simp
    rw [hre, mul_comm]
  have hsplit_int : ∫ t, ‖(f : ℝ → ℂ) t‖ * kfn t ∂halfLineMeasure =
      (∫ t, Set.indicator (Set.Ioc 0 δ) (fun t => ‖(f : ℝ → ℂ) t‖) t * kfn t ∂halfLineMeasure) +
      (∫ t, ‖(f : ℝ → ℂ) t‖ * Set.indicator (Set.Ioi δ) kfn t ∂halfLineMeasure) := by
    have hi1 : Integrable (fun t => Set.indicator (Set.Ioc 0 δ) (fun t => ‖(f : ℝ → ℂ) t‖) t * kfn t)
        halfLineMeasure := by
      refine (hprod_int.indicator (s := Set.Ioc 0 δ) measurableSet_Ioc).congr ?_
      filter_upwards with t; by_cases ht : t ∈ Set.Ioc 0 δ <;> simp [ht]
    have hi2 : Integrable (fun t => ‖(f : ℝ → ℂ) t‖ * Set.indicator (Set.Ioi δ) kfn t)
        halfLineMeasure := by
      refine (hprod_int.indicator (s := Set.Ioi δ) measurableSet_Ioi).congr ?_
      filter_upwards with t; by_cases ht : t ∈ Set.Ioi δ <;> simp [ht]
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae ?_
    change ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖(f : ℝ → ℂ) t‖ * kfn t =
        Set.indicator (Set.Ioc 0 δ) (fun t => ‖(f : ℝ → ℂ) t‖) t * kfn t +
        ‖(f : ℝ → ℂ) t‖ * Set.indicator (Set.Ioi δ) kfn t
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    simp only [Set.mem_Ioi] at ht
    by_cases htd : t ≤ δ
    · have h1 : t ∈ Set.Ioc 0 δ := ⟨ht, htd⟩
      have h2 : t ∉ Set.Ioi δ := not_lt.mpr htd
      simp [h1, h2]
    · have h1 : t ∉ Set.Ioc 0 δ := fun h => htd h.2
      have h2 : t ∈ Set.Ioi δ := lt_of_not_ge htd
      simp [h1, h2]
  have hpart1 : ∫ t, Set.indicator (Set.Ioc 0 δ) (fun t => ‖(f : ℝ → ℂ) t‖) t * kfn t ∂halfLineMeasure < ε / 2 := by
    have hg2 : Integrable (fun t => Set.indicator (Set.Ioc 0 δ) (fun t => ‖(f : ℝ → ℂ) t‖) t ^ 2) halfLineMeasure := by
      refine (hf_sq.indicator (s := Set.Ioc 0 δ) measurableSet_Ioc).congr ?_
      filter_upwards with t; by_cases ht : t ∈ Set.Ioc 0 δ <;> simp [ht]
    have hgh : Integrable (fun t => Set.indicator (Set.Ioc 0 δ) (fun t => ‖(f : ℝ → ℂ) t‖) t * kfn t) halfLineMeasure := by
      refine (hprod_int.indicator (s := Set.Ioc 0 δ) measurableSet_Ioc).congr ?_
      filter_upwards with t; by_cases ht : t ∈ Set.Ioc 0 δ <;> simp [ht]
    have hcs1 := hcs _ _ hg2 hk2_int hgh
      (fun t => Set.indicator_nonneg (fun _ _ => norm_nonneg _) t) (fun t => by dsimp only [kfn]; positivity)
    have hk2_val : ∫ t, kfn t ^ 2 ∂halfLineMeasure = 1 := by
      have heq : (fun t => kfn t ^ 2) = fun t => (2 * a) * Real.exp (-((2 * a) * t)) := by
        funext t; dsimp only [kfn]; rw [mul_pow, Real.sq_sqrt (by linarith), ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      rw [heq, integral_const_mul, integral_exp_neg_mul_Ioi (by linarith)]
      field_simp [ha.ne']
    have hsq_eq : (fun t => Set.indicator (Set.Ioc 0 δ) (fun t => ‖(f : ℝ → ℂ) t‖) t ^ 2) =
        Set.indicator (Set.Ioc 0 δ) (fun t => ‖(f : ℝ → ℂ) t‖ ^ 2) := by
      funext t; by_cases ht : t ∈ Set.Ioc 0 δ <;> simp [ht]
    rw [hk2_val, Real.sqrt_one, mul_one, hsq_eq] at hcs1
    have hrt_lt : Real.sqrt (∫ t, Set.indicator (Set.Ioc 0 δ) (fun t => ‖(f : ℝ → ℂ) t‖ ^ 2) t ∂halfLineMeasure) < ε / 2 := by
      rw [Real.sqrt_lt' (by positivity)]; exact hsmall
    linarith
  have hpart2 : ∫ t, ‖(f : ℝ → ℂ) t‖ * Set.indicator (Set.Ioi δ) kfn t ∂halfLineMeasure < ε / 2 := by
    have hh2 : Integrable (fun t => Set.indicator (Set.Ioi δ) kfn t ^ 2) halfLineMeasure := by
      refine (hk2_int.indicator (s := Set.Ioi δ) measurableSet_Ioi).congr ?_
      filter_upwards with t; by_cases ht : t ∈ Set.Ioi δ <;> simp [ht]
    have hgh : Integrable (fun t => ‖(f : ℝ → ℂ) t‖ * Set.indicator (Set.Ioi δ) kfn t) halfLineMeasure := by
      refine (hprod_int.indicator (s := Set.Ioi δ) measurableSet_Ioi).congr ?_
      filter_upwards with t; by_cases ht : t ∈ Set.Ioi δ <;> simp [ht]
    have hcs2 := hcs _ _ hf_sq hh2 hgh (fun _ => norm_nonneg _)
      (fun t => Set.indicator_nonneg (fun _ _ => by dsimp only [kfn]; positivity) t)
    have hf_val : Real.sqrt (∫ t, ‖(f : ℝ → ℂ) t‖ ^ 2 ∂halfLineMeasure) = ‖f‖ := by
      rw [← hardy_norm_sq f, Real.sqrt_sq (norm_nonneg f)]
    have hk_tail : ∫ t, Set.indicator (Set.Ioi δ) kfn t ^ 2 ∂halfLineMeasure =
        Real.exp (-((2 * a) * δ)) := by
      have heq : (fun t => Set.indicator (Set.Ioi δ) kfn t ^ 2) =
          Set.indicator (Set.Ioi δ) (fun t => (2 * a) * Real.exp (-((2 * a) * t))) := by
        funext t
        by_cases ht : t ∈ Set.Ioi δ
        · simp only [ht, Set.indicator_of_mem]; dsimp only [kfn]
          rw [mul_pow, Real.sq_sqrt (by linarith), ← Real.exp_nat_mul]
          congr 2; push_cast; ring
        · simp [ht]
      have hres : halfLineMeasure.restrict (Set.Ioi δ) = volume.restrict (Set.Ioi δ) :=
        Measure.restrict_restrict_of_subset (Set.Ioi_subset_Ioi hδ_pos.le)
      rw [heq, integral_indicator measurableSet_Ioi, hres,
        integral_const_mul, integral_exp_neg_mul_Ioi_shift (by linarith)]
      field_simp [ha.ne']
    have hsqrt_tail : Real.sqrt (Real.exp (-((2 * a) * δ))) = Real.exp (-(a * δ)) := by
      rw [← Real.exp_half]; congr 1; ring
    rw [hf_val, hk_tail, hsqrt_tail] at hcs2
    have hNn := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNn
    linarith
  linarith

private lemma rightShift_memLp (u : ℝ) (hu : 0 ≤ u) (f : HardySpace) :
    MemLp (Set.indicator (Set.Ioi u) (fun t : ℝ => (f : ℝ → ℂ) (t - u))) 2 halfLineMeasure := by
  have hmp := measurePreserving_sub_Ioi u
  have hsub : Set.Ioi u ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hu
  have hres : halfLineMeasure.restrict (Set.Ioi u) = volume.restrict (Set.Ioi u) :=
    Measure.restrict_restrict_of_subset hsub
  have hf_comp : MemLp (fun t : ℝ => (f : ℝ → ℂ) (t - u)) 2 (volume.restrict (Set.Ioi u)) :=
    (Lp.memLp f).comp_measurePreserving hmp
  rw [memLp_two_iff_integrable_sq_norm]
  · have hsq : Integrable (fun t : ℝ => ‖(f : ℝ → ℂ) (t - u)‖ ^ 2) (volume.restrict (Set.Ioi u)) :=
      (memLp_two_iff_integrable_sq_norm hf_comp.aestronglyMeasurable).mp hf_comp
    rw [← hres] at hsq
    have hind := (integrable_indicator_iff measurableSet_Ioi).mpr hsq
    refine hind.congr (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Set.Ioi u <;> simp [ht]
  · rw [aestronglyMeasurable_indicator_iff measurableSet_Ioi, hres]
    exact hf_comp.aestronglyMeasurable

/-- Concrete right-shift isometry `(S(u) f)(t) = indicator (Ioi u) (fun t => f (t - u))` on `HardySpace`. -/
noncomputable def rightShift (u : ℝ) (hu : 0 ≤ u) : HardySpace →L[ℂ] HardySpace :=
  LinearMap.mkContinuous
    { toFun := fun f => (rightShift_memLp u hu f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        have hmp := measurePreserving_sub_Ioi u
        have hsub : Set.Ioi u ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hu
        have hres : halfLineMeasure.restrict (Set.Ioi u) = volume.restrict (Set.Ioi u) :=
          Measure.restrict_restrict_of_subset hsub
        have hae_add : ∀ᵐ t ∂halfLineMeasure,
            Set.indicator (Set.Ioi u) (fun s => ((f + g : HardySpace) : ℝ → ℂ) (s - u)) t =
            Set.indicator (Set.Ioi u) (fun s => (f : ℝ → ℂ) (s - u)) t +
            Set.indicator (Set.Ioi u) (fun s => (g : ℝ → ℂ) (s - u)) t := by
          have h1 : ∀ᵐ t ∂(volume.restrict (Set.Ioi u)),
              ((f + g : HardySpace) : ℝ → ℂ) (t - u) = (f : ℝ → ℂ) (t - u) + (g : ℝ → ℂ) (t - u) :=
            hmp.quasiMeasurePreserving.ae (Lp.coeFn_add f g)
          rw [← hres, ae_restrict_iff' measurableSet_Ioi] at h1
          filter_upwards [h1] with t ht
          by_cases htu : t ∈ Set.Ioi u
          · rw [Set.indicator_of_mem htu, Set.indicator_of_mem htu, Set.indicator_of_mem htu]
            exact ht htu
          · simp [htu]
        filter_upwards [(rightShift_memLp u hu (f + g)).coeFn_toLp,
          (rightShift_memLp u hu f).coeFn_toLp, (rightShift_memLp u hu g).coeFn_toLp,
          Lp.coeFn_add ((rightShift_memLp u hu f).toLp _) ((rightShift_memLp u hu g).toLp _),
          hae_add] with t h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5]
      map_smul' := fun c f => by
        apply Lp.ext
        have hmp := measurePreserving_sub_Ioi u
        have hsub : Set.Ioi u ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hu
        have hres : halfLineMeasure.restrict (Set.Ioi u) = volume.restrict (Set.Ioi u) :=
          Measure.restrict_restrict_of_subset hsub
        have hae_smul : ∀ᵐ t ∂halfLineMeasure,
            Set.indicator (Set.Ioi u) (fun s => ((c • f : HardySpace) : ℝ → ℂ) (s - u)) t =
            c * Set.indicator (Set.Ioi u) (fun s => (f : ℝ → ℂ) (s - u)) t := by
          have h1 : ∀ᵐ t ∂(volume.restrict (Set.Ioi u)),
              ((c • f : HardySpace) : ℝ → ℂ) (t - u) = c * (f : ℝ → ℂ) (t - u) :=
            hmp.quasiMeasurePreserving.ae (Lp.coeFn_smul c f)
          rw [← hres, ae_restrict_iff' measurableSet_Ioi] at h1
          filter_upwards [h1] with t ht
          by_cases htu : t ∈ Set.Ioi u
          · rw [Set.indicator_of_mem htu, Set.indicator_of_mem htu]
            exact ht htu
          · simp [htu]
        filter_upwards [(rightShift_memLp u hu (c • f)).coeFn_toLp,
          (rightShift_memLp u hu f).coeFn_toLp,
          Lp.coeFn_smul c ((rightShift_memLp u hu f).toLp _),
          hae_smul] with t h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h3, Pi.smul_apply, h2, smul_eq_mul, h4] }
    1
    (fun f => by
      rw [one_mul]
      let g : HardySpace := (rightShift_memLp u hu f).toLp _
      have hsq_eq : ‖g‖ ^ 2 = ‖f‖ ^ 2 := by
        rw [hardy_norm_sq, hardy_norm_sq]
        have h1 : ∫ t, ‖(g : ℝ → ℂ) t‖ ^ 2 ∂halfLineMeasure =
            ∫ t, Set.indicator (Set.Ioi u) (fun s => ‖(f : ℝ → ℂ) (s - u)‖ ^ 2) t ∂halfLineMeasure := by
          refine integral_congr_ae ?_
          filter_upwards [(rightShift_memLp u hu f).coeFn_toLp] with t ht
          change ‖((rightShift_memLp u hu f).toLp _ : ℝ → ℂ) t‖ ^ 2 = _
          rw [ht]
          by_cases htu : t ∈ Set.Ioi u <;> simp [htu]
        rw [h1, integral_indicator measurableSet_Ioi,
          Measure.restrict_restrict_of_subset (Set.Ioi_subset_Ioi hu)]
        exact (measurePreserving_sub_Ioi u).integral_comp (measurableEmbedding_subRight u)
          (fun s : ℝ => ‖(f : ℝ → ℂ) s‖ ^ 2)
      change ‖g‖ ≤ ‖f‖
      nlinarith [norm_nonneg g, norm_nonneg f])

private lemma rightShift_ae (u : ℝ) (hu : 0 ≤ u) (f : HardySpace) :
    ((rightShift u hu f : HardySpace) : ℝ → ℂ) =ᵐ[halfLineMeasure]
      Set.indicator (Set.Ioi u) (fun t : ℝ => (f : ℝ → ℂ) (t - u)) :=
  (rightShift_memLp u hu f).coeFn_toLp

/-- `rightShift u hu` is an exact isometry (`‖rightShift u hu f‖ = ‖f‖`). -/
theorem rightShift_isometry (u : ℝ) (hu : 0 ≤ u) (f : HardySpace) :
    ‖rightShift u hu f‖ = ‖f‖ := by
  have hsq_eq : ‖rightShift u hu f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [hardy_norm_sq, hardy_norm_sq]
    have h1 : ∫ t, ‖((rightShift u hu f : HardySpace) : ℝ → ℂ) t‖ ^ 2 ∂halfLineMeasure =
        ∫ t, Set.indicator (Set.Ioi u) (fun s => ‖(f : ℝ → ℂ) (s - u)‖ ^ 2) t ∂halfLineMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [rightShift_ae u hu f] with t ht
      rw [ht]
      by_cases htu : t ∈ Set.Ioi u <;> simp [htu]
    rw [h1, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict_of_subset (Set.Ioi_subset_Ioi hu)]
    exact (measurePreserving_sub_Ioi u).integral_comp (measurableEmbedding_subRight u)
      (fun s : ℝ => ‖(f : ℝ → ℂ) s‖ ^ 2)
  nlinarith [norm_nonneg (rightShift u hu f), norm_nonneg f]

private lemma leftShift_memLp (u : ℝ) (hu : 0 ≤ u) (f : HardySpace) :
    MemLp (fun t : ℝ => (f : ℝ → ℂ) (t + u)) 2 halfLineMeasure := by
  have hmp := measurePreserving_add_Ioi u
  have hres : MemLp (f : ℝ → ℂ) 2 (volume.restrict (Set.Ioi u)) :=
    (Lp.memLp f).mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi hu) le_rfl)
  exact hres.comp_measurePreserving hmp

/-- Concrete left-shift contraction `(S*(u) f)(t) = f(t + u)` on `HardySpace`. -/
noncomputable def leftShift (u : ℝ) (hu : 0 ≤ u) : HardySpace →L[ℂ] HardySpace :=
  LinearMap.mkContinuous
    { toFun := fun f => (leftShift_memLp u hu f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        have hmp := measurePreserving_add_Ioi u
        have hae : ∀ᵐ t ∂halfLineMeasure,
            ((f + g : HardySpace) : ℝ → ℂ) (t + u) = (f : ℝ → ℂ) (t + u) + (g : ℝ → ℂ) (t + u) :=
          hmp.quasiMeasurePreserving.ae
            (ae_mono (Measure.restrict_mono (Set.Ioi_subset_Ioi hu) le_rfl) (Lp.coeFn_add f g))
        filter_upwards [(leftShift_memLp u hu (f + g)).coeFn_toLp,
          (leftShift_memLp u hu f).coeFn_toLp, (leftShift_memLp u hu g).coeFn_toLp,
          Lp.coeFn_add ((leftShift_memLp u hu f).toLp _) ((leftShift_memLp u hu g).toLp _),
          hae] with t h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5]
      map_smul' := fun c f => by
        apply Lp.ext
        have hmp := measurePreserving_add_Ioi u
        have hae : ∀ᵐ t ∂halfLineMeasure,
            ((c • f : HardySpace) : ℝ → ℂ) (t + u) = c * (f : ℝ → ℂ) (t + u) :=
          hmp.quasiMeasurePreserving.ae
            (ae_mono (Measure.restrict_mono (Set.Ioi_subset_Ioi hu) le_rfl) (Lp.coeFn_smul c f))
        filter_upwards [(leftShift_memLp u hu (c • f)).coeFn_toLp,
          (leftShift_memLp u hu f).coeFn_toLp,
          Lp.coeFn_smul c ((leftShift_memLp u hu f).toLp _),
          hae] with t h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h3, Pi.smul_apply, h2, smul_eq_mul, h4] }
    1
    (fun f => by
      rw [one_mul]
      let g : HardySpace := (leftShift_memLp u hu f).toLp _
      have hsq_le : ‖g‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [hardy_norm_sq, hardy_norm_sq]
        have h1 : ∫ t, ‖(g : ℝ → ℂ) t‖ ^ 2 ∂halfLineMeasure =
            ∫ t in Set.Ioi u, ‖(f : ℝ → ℂ) t‖ ^ 2 := by
          have h2 : ∫ t, ‖(g : ℝ → ℂ) t‖ ^ 2 ∂halfLineMeasure =
              ∫ t, ‖(f : ℝ → ℂ) (t + u)‖ ^ 2 ∂halfLineMeasure := by
            refine integral_congr_ae ?_
            filter_upwards [(leftShift_memLp u hu f).coeFn_toLp] with t ht
            change ‖((leftShift_memLp u hu f).toLp _ : ℝ → ℂ) t‖ ^ 2 = _
            rw [ht]
          rw [h2]
          exact (measurePreserving_add_Ioi u).integral_comp (measurableEmbedding_addRight u)
            (fun s : ℝ => ‖(f : ℝ → ℂ) s‖ ^ 2)
        rw [h1]
        have hf_sq : Integrable (fun t : ℝ => ‖(f : ℝ → ℂ) t‖ ^ 2) halfLineMeasure :=
          (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
        exact setIntegral_mono_set hf_sq (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall fun _ ht => Set.Ioi_subset_Ioi hu ht)
      change ‖g‖ ≤ ‖f‖
      nlinarith [norm_nonneg g, norm_nonneg f])

private lemma leftShift_ae (u : ℝ) (hu : 0 ≤ u) (f : HardySpace) :
    ((leftShift u hu f : HardySpace) : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun t : ℝ => (f : ℝ → ℂ) (t + u) :=
  (leftShift_memLp u hu f).coeFn_toLp

/-- Exact adjoint identity `⟪rightShift u hu f, g⟫_ℂ = ⟪f, leftShift u hu g⟫_ℂ`. -/
theorem rightShift_inner_leftShift (u : ℝ) (hu : 0 ≤ u) (f g : HardySpace) :
    ⟪rightShift u hu f, g⟫_ℂ = ⟪f, leftShift u hu g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have h1 : ∫ t, inner ℂ ((rightShift u hu f : ℝ → ℂ) t) ((g : ℝ → ℂ) t) ∂halfLineMeasure =
      ∫ t in Set.Ioi u, inner ℂ ((f : ℝ → ℂ) (t - u)) ((g : ℝ → ℂ) t) := by
    have hae : ∫ t, inner ℂ ((rightShift u hu f : ℝ → ℂ) t) ((g : ℝ → ℂ) t) ∂halfLineMeasure =
        ∫ t, Set.indicator (Set.Ioi u) (fun s => inner ℂ ((f : ℝ → ℂ) (s - u)) ((g : ℝ → ℂ) s)) t
          ∂halfLineMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [rightShift_ae u hu f] with t ht
      rw [ht]
      by_cases htu : t ∈ Set.Ioi u <;> simp [htu]
    rw [hae, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict_of_subset (Set.Ioi_subset_Ioi hu)]
  have h2 : ∫ t, inner ℂ ((f : ℝ → ℂ) t) ((leftShift u hu g : ℝ → ℂ) t) ∂halfLineMeasure =
      ∫ t, inner ℂ ((f : ℝ → ℂ) t) ((g : ℝ → ℂ) (t + u)) ∂halfLineMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [leftShift_ae u hu g] with t ht; rw [ht]
  rw [h1, h2]
  have hcomp := (measurePreserving_add_Ioi u).integral_comp (measurableEmbedding_addRight u)
    (fun s : ℝ => inner ℂ ((f : ℝ → ℂ) (s - u)) ((g : ℝ → ℂ) s))
  symm
  convert hcomp using 2
  ext t
  simp

/-- Exact left-shift eigenfunction law: `leftShift u hu (expKernel a ha) = e^{-u a} • expKernel a ha`. -/
theorem leftShift_expKernel (u : ℝ) (hu : 0 ≤ u) (a : ℝ) (ha : 0 < a) :
    leftShift u hu (expKernel a ha) = ((Real.exp (-(u * a)) : ℝ) : ℂ) • expKernel a ha := by
  apply Lp.ext
  have hmp := measurePreserving_add_Ioi u
  have hae : ∀ᵐ t ∂halfLineMeasure,
      ((expKernel a ha : HardySpace) : ℝ → ℂ) (t + u) =
        Complex.exp (-(a : ℂ) * ((t + u : ℝ) : ℂ)) :=
    hmp.quasiMeasurePreserving.ae
      (ae_mono (Measure.restrict_mono (Set.Ioi_subset_Ioi hu) le_rfl) (expKernel_ae a ha))
  filter_upwards [leftShift_ae u hu (expKernel a ha),
    Lp.coeFn_smul ((Real.exp (-(u * a)) : ℝ) : ℂ) (expKernel a ha),
    expKernel_ae a ha, hae] with t h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, h4, smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `rightShift` commutes with itself: `rightShift c hc * rightShift u hu = rightShift u hu * rightShift c hc`. -/
theorem rightShift_comm (c u : ℝ) (hc : 0 ≤ c) (hu : 0 ≤ u) :
    rightShift c hc * rightShift u hu = rightShift u hu * rightShift c hc := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have haux : ∀ (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y),
      ∀ᵐ t ∂halfLineMeasure,
        ((rightShift x hx (rightShift y hy f) : HardySpace) : ℝ → ℂ) t =
          Set.indicator (Set.Ioi (x + y)) (fun s => (f : ℝ → ℂ) (s - (x + y))) t := by
    intro x y hx hy
    have hmpx := measurePreserving_sub_Ioi x
    have hres : halfLineMeasure.restrict (Set.Ioi x) = volume.restrict (Set.Ioi x) :=
      Measure.restrict_restrict_of_subset (Set.Ioi_subset_Ioi hx)
    have h1 : ∀ᵐ t ∂(volume.restrict (Set.Ioi x)),
        ((rightShift y hy f : HardySpace) : ℝ → ℂ) (t - x) =
          Set.indicator (Set.Ioi y) (fun s => (f : ℝ → ℂ) (s - y)) (t - x) :=
      hmpx.quasiMeasurePreserving.ae (rightShift_ae y hy f)
    rw [← hres, ae_restrict_iff' measurableSet_Ioi] at h1
    filter_upwards [rightShift_ae x hx (rightShift y hy f), h1] with t ht1 ht2
    rw [ht1]
    by_cases htx : t ∈ Set.Ioi x
    · rw [Set.indicator_of_mem htx, ht2 htx]
      by_cases htxy : t ∈ Set.Ioi (x + y)
      · have hty : t - x ∈ Set.Ioi y := by simp only [Set.mem_Ioi] at htxy ⊢; linarith
        rw [Set.indicator_of_mem hty, Set.indicator_of_mem htxy]
        congr 1; ring
      · have hty : t - x ∉ Set.Ioi y := by simp only [Set.mem_Ioi] at htxy ⊢; linarith
        rw [Set.indicator_of_notMem hty, Set.indicator_of_notMem htxy]
    · have htxy : t ∉ Set.Ioi (x + y) := by simp only [Set.mem_Ioi] at htx ⊢; linarith
      rw [Set.indicator_of_notMem htx, Set.indicator_of_notMem htxy]
  filter_upwards [haux c u hc hu, haux u c hu hc] with t h1 h2
  change ((rightShift c hc (rightShift u hu f) : HardySpace) : ℝ → ℂ) t =
    ((rightShift u hu (rightShift c hc f) : HardySpace) : ℝ → ℂ) t
  rw [h1, h2, add_comm c u]

/-- Concrete inner-symbol identity for `rightShift c hc`:
`⟪expKernel a ha, rightShift c hc f⟫_ℂ = e^{-c a} * ⟪expKernel a ha, f⟫_ℂ`. -/
theorem expKernel_inner_rightShift (c : ℝ) (hc : 0 ≤ c) (a : ℝ) (ha : 0 < a) (f : HardySpace) :
    ⟪expKernel a ha, rightShift c hc f⟫_ℂ =
      ((Real.exp (-(c * a)) : ℝ) : ℂ) * ⟪expKernel a ha, f⟫_ℂ := by
  have h1 := rightShift_inner_leftShift c hc f (expKernel a ha)
  have hconj := congrArg (starRingEnd ℂ) h1
  simp only [inner_conj_symm] at hconj
  rw [hconj, leftShift_expKernel c hc a ha, inner_smul_left, Complex.conj_ofReal]

end ConcreteHardySpace

section ModelSpaceAndCompressedShift

/-- Concrete model space `M_J := (range J)ᗮ` inside `HardySpace = L²((0, ∞), dt)` for any bounded
isometry `J : HardySpace →L[ℂ] HardySpace`. -/
noncomputable abbrev ModelSpace (J : HardySpace →L[ℂ] HardySpace) : Submodule ℂ HardySpace :=
  (LinearMap.range J.toLinearMap)ᗮ

/-- `ModelSpace J` is closed and hence a complete Hilbert space. -/
instance modelSpace_complete (J : HardySpace →L[ℂ] HardySpace) : CompleteSpace (ModelSpace J) :=
  (Submodule.isClosed_orthogonal _).completeSpace_coe

/-- If `J` commutes with `rightShift u hu`, then `leftShift u hu` leaves `ModelSpace J` invariant. -/
theorem leftShift_mapsTo_modelSpace {J : HardySpace →L[ℂ] HardySpace}
    (u : ℝ) (hu : 0 ≤ u)
    (hcomm : J * rightShift u hu = rightShift u hu * J) :
    ∀ x ∈ ModelSpace J, leftShift u hu x ∈ ModelSpace J := by
  intro x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  rintro _ ⟨f, rfl⟩
  change ⟪J f, leftShift u hu x⟫_ℂ = 0
  rw [← rightShift_inner_leftShift u hu (J f) x]
  have hJf : rightShift u hu (J f) = J (rightShift u hu f) := by
    have h := congrArg (fun L : HardySpace →L[ℂ] HardySpace => L f) hcomm
    exact h.symm
  rw [hJf]
  exact hx (J (rightShift u hu f)) ⟨rightShift u hu f, rfl⟩

/-- Concrete compressed Lax–Phillips shift adjoint `Z_J(u)* = leftShift u hu |_{ModelSpace J}`. -/
noncomputable def compressedShiftAdj (J : HardySpace →L[ℂ] HardySpace)
    (hcomm : ∀ (u : ℝ) (hu : 0 ≤ u), J * rightShift u hu = rightShift u hu * J)
    (u : ℝ) (hu : 0 ≤ u) :
    ModelSpace J →L[ℂ] ModelSpace J :=
  (leftShift u hu).restrict (leftShift_mapsTo_modelSpace u hu (hcomm u hu))

/-- Concrete compressed Lax–Phillips shift `Z_J(u) = P_{ModelSpace J} ∘ rightShift u hu |_{ModelSpace J}`. -/
noncomputable def compressedShift (J : HardySpace →L[ℂ] HardySpace)
    (u : ℝ) (hu : 0 ≤ u) :
    ModelSpace J →L[ℂ] ModelSpace J :=
  ((ModelSpace J).orthogonalProjectionOnto).comp ((rightShift u hu).comp (ModelSpace J).subtypeL)

/-- Exact adjoint relation `⟪compressedShift J u hu x, y⟫ = ⟪x, compressedShiftAdj J hcomm u hu y⟫`. -/
theorem compressedShift_adjoint_eq (J : HardySpace →L[ℂ] HardySpace)
    (hcomm : ∀ (u : ℝ) (hu : 0 ≤ u), J * rightShift u hu = rightShift u hu * J)
    (u : ℝ) (hu : 0 ≤ u) (x y : ModelSpace J) :
    ⟪compressedShift J u hu x, y⟫_ℂ = ⟪x, compressedShiftAdj J hcomm u hu y⟫_ℂ := by
  have hsplit := orth_proj_decomp (ModelSpace J) (rightShift u hu x.1)
  have horth : ⟪(((ModelSpace J)ᗮ).orthogonalProjectionOnto (rightShift u hu x.1) : HardySpace), y.1⟫_ℂ = 0 := by
    have h0 := (Submodule.mem_orthogonal (ModelSpace J) _).mp
      (((ModelSpace J)ᗮ).orthogonalProjectionOnto (rightShift u hu x.1)).2 y.1 y.2
    have := congrArg star h0
    simp [inner_conj_symm] at this ⊢
  change ⟪((ModelSpace J).orthogonalProjectionOnto (rightShift u hu x.1) : HardySpace), y.1⟫_ℂ =
    ⟪x.1, leftShift u hu y.1⟫_ℂ
  rw [← rightShift_inner_leftShift u hu x.1 y.1]
  conv_rhs => rw [← hsplit]
  rw [inner_add_left, horth, add_zero]

/--
**Concrete Reproducing-Kernel Null-Vector Theorem (`ModularEndpoint`, §8 & Proposition 1.3):**
Let `J : HardySpace →L[ℂ] HardySpace` be ANY shift-commuting isometry (`‖J f‖ = ‖f‖`,
`J * S(u) = S(u) * J`) whose reproducing-kernel evaluation obeys
`⟪expKernel a ha, J f⟫_ℂ = θ a * ⟪expKernel a ha, f⟫_ℂ` for a symbol `θ : ℝ → ℂ` decaying on the
real ray (`Tendsto θ atTop (nhds 0)`). Then for EVERY `u > 0`, the projected normalized reproducing
kernels in `ModelSpace J` witness **`HasNullVectorsOnFiniteCodim (compressedShiftAdj J hcomm u hu.le)`**!
-/
theorem compressedShiftAdj_hasNullVectorsOnFiniteCodim
    (J : HardySpace →L[ℂ] HardySpace)
    (hJ_iso : ∀ f : HardySpace, ‖J f‖ = ‖f‖)
    (hcomm : ∀ (u : ℝ) (hu : 0 ≤ u), J * rightShift u hu = rightShift u hu * J)
    (θ : ℝ → ℂ)
    (hsymbol : ∀ (a : ℝ) (ha : 0 < a) (f : HardySpace),
      ⟪expKernel a ha, J f⟫_ℂ = θ a * ⟪expKernel a ha, f⟫_ℂ)
    (hθ_zero : Tendsto θ atTop (nhds 0))
    (u : ℝ) (hu : 0 < u) :
    HasNullVectorsOnFiniteCodim (compressedShiftAdj J hcomm u hu.le) := by
  have hproj_eq : ∀ (a : ℝ) (ha : 0 < a),
      expKernel a ha - (starRingEnd ℂ (θ a)) • J (expKernel a ha) ∈ ModelSpace J := by
    intro a ha
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨f, rfl⟩
    change ⟪J f, expKernel a ha - (starRingEnd ℂ (θ a)) • J (expKernel a ha)⟫_ℂ = 0
    rw [inner_sub_right, inner_smul_right]
    have h1 : ⟪J f, expKernel a ha⟫_ℂ = (starRingEnd ℂ (θ a)) * ⟪f, expKernel a ha⟫_ℂ := by
      have h0 := congrArg (starRingEnd ℂ) (hsymbol a ha f)
      simpa [inner_conj_symm, map_mul] using h0
    have h2 : ⟪J f, J (expKernel a ha)⟫_ℂ = ⟪f, expKernel a ha⟫_ℂ := by
      let L : HardySpace →ₗᵢ[ℂ] HardySpace :=
        { toLinearMap := J.toLinearMap, norm_map' := hJ_iso }
      exact L.inner_map_map f (expKernel a ha)
    rw [h1, h2, sub_self]
  let p_vec : ∀ (a : ℝ) (ha : 0 < a), ModelSpace J := fun a ha =>
    ⟨normalizedKernel a ha - (starRingEnd ℂ (θ a)) • J (normalizedKernel a ha), by
      have hmem := hproj_eq a ha
      have hsmul := Submodule.smul_mem (ModelSpace J) ((Real.sqrt (2 * a) : ℝ) : ℂ) hmem
      have heq : ((Real.sqrt (2 * a) : ℝ) : ℂ) •
          (expKernel a ha - (starRingEnd ℂ (θ a)) • J (expKernel a ha)) =
          normalizedKernel a ha - (starRingEnd ℂ (θ a)) • J (normalizedKernel a ha) := by
        unfold normalizedKernel
        rw [smul_sub, map_smul, smul_comm]
      rwa [heq] at hsmul⟩
  have hp_norm_sq : ∀ (a : ℝ) (ha : 0 < a), ‖p_vec a ha‖ ^ 2 = 1 - ‖θ a‖ ^ 2 := by
    intro a ha
    have horth : ⟪(p_vec a ha : HardySpace), (starRingEnd ℂ (θ a)) • J (normalizedKernel a ha)⟫_ℂ = 0 := by
      have h0 := (Submodule.mem_orthogonal _ _).mp (p_vec a ha).2
        (J ((starRingEnd ℂ (θ a)) • normalizedKernel a ha)) ⟨_, rfl⟩
      rw [map_smul] at h0
      have := congrArg star h0
      simpa [inner_conj_symm] using this
    have hsplit : normalizedKernel a ha = (p_vec a ha : HardySpace) +
        (starRingEnd ℂ (θ a)) • J (normalizedKernel a ha) := by
      dsimp only [p_vec]; abel
    have hpyth : ‖normalizedKernel a ha‖ ^ 2 =
        ‖(p_vec a ha : HardySpace)‖ ^ 2 + ‖(starRingEnd ℂ (θ a)) • J (normalizedKernel a ha)‖ ^ 2 := by
      conv_lhs => rw [hsplit]
      rw [norm_add_sq (𝕜 := ℂ), horth, RCLike.zero_re]
      ring
    rw [normalizedKernel_norm a ha, one_pow, norm_smul, Complex.norm_conj, hJ_iso,
      normalizedKernel_norm a ha, mul_one] at hpyth
    change ‖(p_vec a ha : HardySpace)‖ ^ 2 = 1 - ‖θ a‖ ^ 2
    linarith
  have hθ_norm : Tendsto (fun n : ℕ => ‖θ ((n : ℝ) + 1)‖) atTop (nhds 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hθ_zero).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hθ_norm) (1 / 2) (by norm_num)
  have hθ_half : ∀ n : ℕ, ‖θ (((n + N₀ : ℕ) : ℝ) + 1)‖ ≤ 1 / 2 := by
    intro n
    have h := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
    exact h.le
  let aSeq : ℕ → ℝ := fun n => ((n + N₀ : ℕ) : ℝ) + 1
  have haSeq_pos : ∀ n : ℕ, 0 < aSeq n := fun n => by dsimp only [aSeq]; positivity
  have hp_norm_ge : ∀ n : ℕ, (1 / 2 : ℝ) ≤ ‖p_vec (aSeq n) (haSeq_pos n)‖ := by
    intro n
    have hsq := hp_norm_sq (aSeq n) (haSeq_pos n)
    have hle := hθ_half n
    have h1 : (1 / 2 : ℝ) ^ 2 ≤ 1 - ‖θ (aSeq n)‖ ^ 2 := by
      nlinarith [norm_nonneg (θ (aSeq n))]
    nlinarith [norm_nonneg (p_vec (aSeq n) (haSeq_pos n))]
  let v : ℕ → ModelSpace J := fun n =>
    ((‖p_vec (aSeq n) (haSeq_pos n)‖ : ℂ)⁻¹) • p_vec (aSeq n) (haSeq_pos n)
  have hv_norm : ∀ n : ℕ, ‖v n‖ = 1 := by
    intro n
    have hpos : 0 < ‖p_vec (aSeq n) (haSeq_pos n)‖ := lt_of_lt_of_le (by norm_num) (hp_norm_ge n)
    dsimp only [v]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
      inv_mul_cancel₀ hpos.ne']
  have hv_weak : ∀ w : ModelSpace J, Tendsto (fun n : ℕ => ⟪w, v n⟫_ℂ) atTop (nhds 0) := by
    intro w
    have hinner_eq : ∀ n : ℕ, ⟪w, p_vec (aSeq n) (haSeq_pos n)⟫_ℂ =
        ⟪w.1, normalizedKernel (aSeq n) (haSeq_pos n)⟫_ℂ := by
      intro n
      change ⟪w.1, normalizedKernel (aSeq n) (haSeq_pos n) -
        (starRingEnd ℂ (θ (aSeq n))) • J (normalizedKernel (aSeq n) (haSeq_pos n))⟫_ℂ = _
      rw [inner_sub_right, inner_smul_right]
      have horth : ⟪w.1, J (normalizedKernel (aSeq n) (haSeq_pos n))⟫_ℂ = 0 := by
        have h0 := (Submodule.mem_orthogonal _ _).mp w.2 (J (normalizedKernel (aSeq n) (haSeq_pos n))) ⟨_, rfl⟩
        have := congrArg star h0
        simpa [inner_conj_symm] using this
      rw [horth, mul_zero, sub_zero]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle : ∀ n : ℕ, ‖⟪w, v n⟫_ℂ‖ ≤ 2 * ‖⟪w.1, normalizedKernel (aSeq n) (haSeq_pos n)⟫_ℂ‖ := by
      intro n
      dsimp only [v]
      rw [inner_smul_right, hinner_eq n, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      have hge := hp_norm_ge n
      have hpos : 0 < ‖p_vec (aSeq n) (haSeq_pos n)‖ := lt_of_lt_of_le (by norm_num) hge
      rw [abs_of_pos hpos]
      have hinv : ‖p_vec (aSeq n) (haSeq_pos n)‖⁻¹ ≤ 2 := by
        rw [inv_le_iff_one_le_mul₀ hpos]; linarith
      exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    have hlim_k : Tendsto (fun n : ℕ => ‖⟪w.1, normalizedKernel (aSeq n) (haSeq_pos n)⟫_ℂ‖) atTop (nhds 0) :=
      (tendsto_zero_iff_norm_tendsto_zero.mp (normalizedKernel_tendsto_weak_zero w.1)).comp
        (tendsto_add_atTop_nat N₀)
    exact squeeze_zero (fun _ => norm_nonneg _) hle (by simpa using hlim_k.const_mul 2)
  have hv_S : Tendsto (fun n : ℕ => ‖compressedShiftAdj J hcomm u hu.le (v n)‖) atTop (nhds 0) := by
    have hle : ∀ n : ℕ, ‖compressedShiftAdj J hcomm u hu.le (v n)‖ ≤
        2 * (Real.exp (-(u * aSeq n)) + ‖θ (aSeq n)‖) := by
      intro n
      have hge := hp_norm_ge n
      have hpos : 0 < ‖p_vec (aSeq n) (haSeq_pos n)‖ := lt_of_lt_of_le (by norm_num) hge
      have hinv : ‖p_vec (aSeq n) (haSeq_pos n)‖⁻¹ ≤ 2 := by
        rw [inv_le_iff_one_le_mul₀ hpos]; linarith
      dsimp only [v]
      rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      have hstep : ‖compressedShiftAdj J hcomm u hu.le (p_vec (aSeq n) (haSeq_pos n))‖ ≤
          Real.exp (-(u * aSeq n)) + ‖θ (aSeq n)‖ := by
        change ‖leftShift u hu.le (normalizedKernel (aSeq n) (haSeq_pos n) -
          (starRingEnd ℂ (θ (aSeq n))) • J (normalizedKernel (aSeq n) (haSeq_pos n)))‖ ≤ _
        rw [map_sub, map_smul]
        have h1 : ‖leftShift u hu.le (normalizedKernel (aSeq n) (haSeq_pos n))‖ =
            Real.exp (-(u * aSeq n)) := by
          have hl : leftShift u hu.le (normalizedKernel (aSeq n) (haSeq_pos n)) =
              ((Real.exp (-(u * aSeq n)) : ℝ) : ℂ) • normalizedKernel (aSeq n) (haSeq_pos n) := by
            unfold normalizedKernel
            rw [map_smul, leftShift_expKernel u hu.le (aSeq n) (haSeq_pos n), smul_comm]
          rw [hl, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            normalizedKernel_norm, mul_one]
        have h2 : ‖(starRingEnd ℂ (θ (aSeq n))) • leftShift u hu.le (J (normalizedKernel (aSeq n) (haSeq_pos n)))‖ ≤
            ‖θ (aSeq n)‖ := by
          rw [norm_smul, Complex.norm_conj]
          have hls_le : ‖leftShift u hu.le (J (normalizedKernel (aSeq n) (haSeq_pos n)))‖ ≤ 1 := by
            calc
              ‖leftShift u hu.le (J (normalizedKernel (aSeq n) (haSeq_pos n)))‖
                  ≤ ‖leftShift u hu.le‖ * ‖J (normalizedKernel (aSeq n) (haSeq_pos n))‖ :=
                    ContinuousLinearMap.le_opNorm _ _
              _ ≤ 1 * 1 := by
                    rw [hJ_iso, normalizedKernel_norm]
                    exact mul_le_mul_of_nonneg_right
                      (LinearMap.mkContinuous_norm_le _ zero_le_one _) zero_le_one
              _ = 1 := one_mul 1
          calc
            ‖θ (aSeq n)‖ * ‖leftShift u hu.le (J (normalizedKernel (aSeq n) (haSeq_pos n)))‖
                ≤ ‖θ (aSeq n)‖ * 1 := mul_le_mul_of_nonneg_left hls_le (norm_nonneg _)
            _ = ‖θ (aSeq n)‖ := mul_one _
        calc
          ‖leftShift u hu.le (normalizedKernel (aSeq n) (haSeq_pos n)) -
              (starRingEnd ℂ (θ (aSeq n))) • leftShift u hu.le (J (normalizedKernel (aSeq n) (haSeq_pos n)))‖
              ≤ ‖leftShift u hu.le (normalizedKernel (aSeq n) (haSeq_pos n))‖ +
                ‖(starRingEnd ℂ (θ (aSeq n))) • leftShift u hu.le (J (normalizedKernel (aSeq n) (haSeq_pos n)))‖ :=
                norm_sub_le _ _
          _ ≤ Real.exp (-(u * aSeq n)) + ‖θ (aSeq n)‖ := by linarith
      exact mul_le_mul hinv hstep (norm_nonneg _) (by norm_num)
    refine squeeze_zero (fun _ => norm_nonneg _) hle ?_
    have hexp_lim : Tendsto (fun n : ℕ => Real.exp (-(u * aSeq n))) atTop (nhds 0) := by
      have ha_top : Tendsto aSeq atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N₀)).atTop_add tendsto_const_nhds
      have hneg : Tendsto (fun n : ℕ => -(u * aSeq n)) atTop atBot := by
        rw [tendsto_neg_atBot_iff]
        exact ha_top.const_mul_atTop hu
      exact Real.tendsto_exp_atBot.comp hneg
    have hθ_lim : Tendsto (fun n : ℕ => ‖θ (aSeq n)‖) atTop (nhds 0) := by
      exact hθ_norm.comp (tendsto_add_atTop_nat N₀)
    have hadd : Tendsto (fun n : ℕ => Real.exp (-(u * aSeq n)) + ‖θ (aSeq n)‖) atTop (nhds (0 + 0)) := by
      exact hexp_lim.add hθ_lim
    have hmul : Tendsto (fun n : ℕ => 2 * (Real.exp (-(u * aSeq n)) + ‖θ (aSeq n)‖)) atTop (nhds (2 * (0 + 0))) := by
      exact hadd.const_mul 2
    rw [add_zero, mul_zero] at hmul
    exact hmul
  exact hasNullVectorsOnFiniteCodim_of_weaklyNull_unit_seq v hv_norm hv_weak hv_S

/-- **Specialization to the Concrete Zeta Scattering Symbol `modularTheta` (`ModularEndpoint`, §8):**
Using `modularTheta_tendsto_zero_real_ray` (proved in `ScatteringInnerProperties`), ANY
shift-commuting isometry `J` on `HardySpace` realizing the concrete zeta scattering symbol
`modularTheta` yields `HasNullVectorsOnFiniteCodim (compressedShiftAdj J hcomm u hu.le)`! -/
theorem modularTheta_compressedShiftAdj_hasNullVectors
    (J : HardySpace →L[ℂ] HardySpace)
    (hJ_iso : ∀ f : HardySpace, ‖J f‖ = ‖f‖)
    (hcomm : ∀ (u : ℝ) (hu : 0 ≤ u), J * rightShift u hu = rightShift u hu * J)
    (hsymbol : ∀ (a : ℝ) (ha : 0 < a) (f : HardySpace),
      ⟪expKernel a ha, J f⟫_ℂ = ModularEndpoint.ZetaScatteringInner.modularTheta (a : ℂ) * ⟪expKernel a ha, f⟫_ℂ)
    (u : ℝ) (hu : 0 < u) :
    HasNullVectorsOnFiniteCodim (compressedShiftAdj J hcomm u hu.le) :=
  compressedShiftAdj_hasNullVectorsOnFiniteCodim J hJ_iso hcomm
    (fun a => ModularEndpoint.ZetaScatteringInner.modularTheta (a : ℂ))
    hsymbol modularTheta_tendsto_zero_real_ray u hu

/-- **100% Concrete Non-Trivial Model Space Witness (`J = rightShift c hc`, `M_J ≅ L²(0, c)`):**
For any `c > 0`, the concrete model space `ModelSpace (rightShift c hc.le)` carries the concrete
compressed Lax–Phillips shift adjoint `compressedShiftAdj (rightShift c hc.le) ... u hu.le`,
which obeys `HasNullVectorsOnFiniteCodim` for EVERY `u > 0`! -/
theorem pureShift_compressedShiftAdj_hasNullVectors (c : ℝ) (hc : 0 < c) (u : ℝ) (hu : 0 < u) :
    HasNullVectorsOnFiniteCodim
      (compressedShiftAdj (rightShift c hc.le) (fun v hv => rightShift_comm c v hc.le hv) u hu.le) := by
  refine compressedShiftAdj_hasNullVectorsOnFiniteCodim (rightShift c hc.le)
    (rightShift_isometry c hc.le) (fun v hv => rightShift_comm c v hc.le hv)
    (fun a => ((Real.exp (-(c * a)) : ℝ) : ℂ))
    (fun a ha f => expKernel_inner_rightShift c hc.le a ha f) ?_ u hu
  have hreal : Tendsto (fun a : ℝ => Real.exp (-(c * a))) atTop (nhds 0) := by
    have hneg : Tendsto (fun a : ℝ => -(c * a)) atTop atBot := by
      rw [tendsto_neg_atBot_iff]
      exact tendsto_id.const_mul_atTop hc
    exact Real.tendsto_exp_atBot.comp hneg
  have hcomp : Tendsto (fun a : ℝ => ((Real.exp (-(c * a)) : ℝ) : ℂ)) atTop (nhds ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp hreal
  simpa using hcomp

/-- Non-triviality: for `0 < u < c`, `compressedShiftAdj (rightShift c) u` is strictly NONZERO! -/
theorem pureShift_compressedShiftAdj_ne_zero {c u : ℝ} (hu : 0 < u) (huc : u < c) :
    compressedShiftAdj (rightShift c (by linarith)) (fun v hv => rightShift_comm c v (by linarith) hv)
      u hu.le ≠ 0 := by
  intro hzero
  have hmem : MemLp (Set.indicator (Set.Ioo u c) (fun _ : ℝ => (1 : ℂ))) 2 halfLineMeasure := by
    rw [memLp_two_iff_integrable_sq_norm]
    · have h1 : Integrable (Set.indicator (Set.Ioo u c) (fun _ : ℝ => (1 : ℝ))) halfLineMeasure := by
        rw [integrable_indicator_iff measurableSet_Ioo]
        exact integrableOn_const (ne_of_lt (by
          change volume.restrict (Set.Ioi (0 : ℝ)) (Set.Ioo u c) < ⊤
          rw [Measure.restrict_apply measurableSet_Ioo]
          have hsub : Set.Ioo u c ∩ Set.Ioi (0 : ℝ) ⊆ Set.Ioo u c := Set.inter_subset_left
          exact lt_of_le_of_lt (measure_mono hsub)
            (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)))
      refine h1.congr (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Set.Ioo u c <;> simp [ht]
    · exact aestronglyMeasurable_const.indicator measurableSet_Ioo
  let g : HardySpace := hmem.toLp _
  have hg_in_M : g ∈ ModelSpace (rightShift c (by linarith)) := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨f, rfl⟩
    change ⟪rightShift c (by linarith) f, g⟫_ℂ = 0
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [rightShift_ae c (by linarith) f, hmem.coeFn_toLp] with t h1 h2
    rw [h1]
    change inner ℂ _ ((hmem.toLp _ : ℝ → ℂ) t) = 0
    rw [h2]
    by_cases htc : t ∈ Set.Ioi c
    · have hnot : t ∉ Set.Ioo u c := fun h => by simp only [Set.mem_Ioi] at htc; linarith [h.2]
      simp [hnot]
    · simp [htc]
  let gM : ModelSpace (rightShift c (by linarith)) := ⟨g, hg_in_M⟩
  have hact : compressedShiftAdj (rightShift c (by linarith))
      (fun v hv => rightShift_comm c v (by linarith) hv) u hu.le gM = 0 := by
    rw [hzero]; rfl
  have hnorm0 : ‖leftShift u hu.le g‖ ^ 2 = 0 := by
    have hval : ((compressedShiftAdj (rightShift c (by linarith))
        (fun v hv => rightShift_comm c v (by linarith) hv) u hu.le gM : ModelSpace _) : HardySpace) = 0 :=
      congrArg Subtype.val hact
    change ‖leftShift u hu.le g‖ ^ 2 = 0
    have hls : leftShift u hu.le g = 0 := hval
    rw [hls, norm_zero, zero_pow two_ne_zero]
  have hnorm_pos : ‖leftShift u hu.le g‖ ^ 2 = c - u := by
    rw [hardy_norm_sq]
    have hmp := measurePreserving_add_Ioi u
    have hae : ∀ᵐ t ∂halfLineMeasure,
        ‖((leftShift u hu.le g : HardySpace) : ℝ → ℂ) t‖ ^ 2 =
          Set.indicator (Set.Ioo 0 (c - u)) (fun _ : ℝ => (1 : ℝ)) t := by
      have hg_add : ∀ᵐ t ∂halfLineMeasure,
          (g : ℝ → ℂ) (t + u) = Set.indicator (Set.Ioo u c) (fun _ : ℝ => (1 : ℂ)) (t + u) :=
        hmp.quasiMeasurePreserving.ae
          (ae_mono (Measure.restrict_mono (Set.Ioi_subset_Ioi hu.le) le_rfl) hmem.coeFn_toLp)
      filter_upwards [leftShift_ae u hu.le g, hg_add] with t h1 h2
      rw [h1, h2]
      by_cases ht : t ∈ Set.Ioo 0 (c - u)
      · have htu : t + u ∈ Set.Ioo u c := by simp only [Set.mem_Ioo] at ht ⊢; constructor <;> linarith
        simp [ht, htu]
      · have htu : t + u ∉ Set.Ioo u c := by
          intro h; apply ht; simp only [Set.mem_Ioo] at h ⊢; constructor <;> linarith
        simp [ht, htu]
    have hsub : Set.Ioo (0 : ℝ) (c - u) ⊆ Set.Ioi (0 : ℝ) := fun _ h => h.1
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo]
    change (∫ _t : ℝ in Set.Ioo (0 : ℝ) (c - u), (1 : ℝ) ∂(volume.restrict (Set.Ioi (0 : ℝ)))) = c - u
    rw [Measure.restrict_restrict_of_subset hsub, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    ring
  linarith

end ModelSpaceAndCompressedShift

#print axioms hasNullVectorsOnFiniteCodim_of_weaklyNull_unit_seq
#print axioms expKernel_norm_sq
#print axioms expKernel_inner
#print axioms normalizedKernel_tendsto_weak_zero
#print axioms rightShift_isometry
#print axioms rightShift_inner_leftShift
#print axioms leftShift_expKernel
#print axioms compressedShift_adjoint_eq
#print axioms compressedShiftAdj_hasNullVectorsOnFiniteCodim
#print axioms modularTheta_compressedShiftAdj_hasNullVectors
#print axioms pureShift_compressedShiftAdj_hasNullVectors
#print axioms pureShift_compressedShiftAdj_ne_zero

end ModularEndpoint.HardyModelSpace
