-- Verified locally on Lean v4.36.0 / Mathlib fc4f59e5 (zero sorries)
/-
ζ-free Infinite-Dimensional Schur-Complement Positivity & Path-Orbit Shift Norm Bounds
(`HilbertPolya/Analytic/SchurCertificate.lean`).

Mechanizes the exact operator-theoretic theorems powering finite-block Schur-complement
positivity certificates on infinite-dimensional complex Hilbert spaces, together with
the exact spectral norm bound `2 cos(π / (n + 1))` for finite path-orbit shift operators:

1. **Orthogonal Projection Complement Identities**:
   - `starProjection_comp_compl`: `P ∘L Q = 0` and `Q ∘L P = 0`
   - `compl_isSelfAdjoint`: `IsSelfAdjoint Q` and `Q ∘L Q = Q`
   - `inner_orthogonal_decomp`: `⟪P z, Q z⟫_ℂ = 0` and `P z + Q z = z`
2. **Exact Cross-Term Identity (`B B* = P G² P - (P G P)²`)**:
   - `schur_cross_term_identity`:
     `(P ∘L G ∘L Q) ∘L (Q ∘L G ∘L P) = P ∘L G² ∘L P - (P ∘L G ∘L P)²`
   - `schur_cross_term_norm_sq`:
     `‖Q (G (P x))‖^2 = (⟪((P ∘L G ∘L Q) ∘L (Q ∘L G ∘L P)) x, x⟫_ℂ).re`
3. **Infinite-Dimensional Hilbert-Space Block Schur-Complement Positivity**:
   - `schur_complement_lower_bound`:
     `c * ‖P z‖^2 + δ * (‖Q z‖ - δ⁻¹ * ‖Q (G (P z))‖)^2 ≤ (⟪G z, z⟫_ℂ).re`
   - `schur_complement_nonneg`: `0 ≤ (⟪G z, z⟫_ℂ).re`
   - `schur_complement_strict_pos`: `0 < c → z ≠ 0 → 0 < (⟪G z, z⟫_ℂ).re`
4. **Exact Path-Orbit Shift Norm Bound (`‖S_n‖ ≤ 2 cos(π / (n + 1))`)**:
   - `path_shift_quadratic_le`
   - `abs_path_shift_quadratic_le`
5. **Exact Weighted Schur-Test Quadratic Form Bound**:
   - `weighted_schur_test_quadratic_le`
   - `abs_weighted_schur_test_quadratic_le`
6. **Operator-Matrix Cross-Term Convexity Bound**:
   - `weighted_sum_sq_le`
   - `operator_sum_norm_sq_le`
7. **Variational Parallel-Sum PSD-Shift Schur Positivity (Round 8 Theorem 2)**:
   - `parallel_sum_psd_shift_bound`
   - `parallel_sum_schur_lower_bound`
   - `parallel_sum_schur_nonneg`
   - `parallel_sum_schur_strict_pos`
8. **Multi-Cross-Term Variational Parallel-Sum Schur Positivity (`P G Q = P M Q + P N₁ Q + P N₂ Q`
   and general finite sum `P G Q = P M Q + ∑ j ∈ s, P N_j Q` with explicit `θ`-split)**:
   - `parallel_sum_multi_cross_lower_bound`
   - `parallel_sum_multi_cross_nonneg`
   - `parallel_sum_multi_cross_strict_pos`
   - `parallel_sum_finset_cross_lower_bound`
   - `parallel_sum_finset_cross_nonneg`
   - `parallel_sum_finset_cross_strict_pos`
9. **Continuum Measure-Space Integral-Kernel Weighted Schur-Test Theorem**:
   - `continuum_schur_test_integrable`
   - `continuum_schur_test_le`
   - `abs_continuum_schur_test_le`
10. **Continuum Translation-Shift Weighted Schur-Test Theorem** (for finite sums of
    translation shifts `H_pr = ∑ i, w i * (T_{u_i} + T_{-u_i})` on `L²([-L, L])`):
   - `translation_shift_schur_test_le`
   - `abs_translation_shift_schur_test_le`
   - `abs_translation_shift_operator_le`

Scope note: This module formalizes abstract operator-theoretic positivity theorems on complex
Hilbert spaces and abstract measure-space / translation-shift Schur-test bounds. It does NOT instantiate `WeilForm`
(`weilFormZeta`, `weilFormDH`, `weilFormEpstein`) directly and does NOT construct a Hilbert–Pólya
operator or `IsHilbertPolyaCompact` witness; connecting concrete Weil quadratic forms to the
hypotheses `hQ`, `hcross`, and `hP` remains separate work.

Strictly ζ-free: zero imports or dependencies on `LSeries`, `RiemannZeta`, `hardyZ`,
or `RiemannHypothesis`.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# `HilbertPolya.Analytic.SchurCertificate`

Schur-complement matrix positivity certificates for finite-support Weil tests.
-/

namespace HilbertPolya

open scoped InnerProductSpace BigOperators

section OrthogonalProjectionComplement

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The orthogonal projection `P = V.starProjection` and its complement `Q = 1 - P` satisfy
`P ∘L Q = 0` and `Q ∘L P = 0`. -/
theorem starProjection_comp_compl (V : Submodule ℂ H) [V.HasOrthogonalProjection] :
    V.starProjection.comp (ContinuousLinearMap.id ℂ H - V.starProjection) = 0 ∧
    (ContinuousLinearMap.id ℂ H - V.starProjection).comp V.starProjection = 0 := by
  have hidem : V.starProjection.comp V.starProjection = V.starProjection :=
    V.isIdempotentElem_starProjection.eq
  constructor
  · rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, hidem, sub_self]
  · rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp, hidem, sub_self]

/-- The complementary orthogonal projection `Q = 1 - V.starProjection` is self-adjoint and
idempotent (`Q ∘L Q = Q`). -/
theorem compl_isSelfAdjoint [CompleteSpace H] (V : Submodule ℂ H) [V.HasOrthogonalProjection] :
    IsSelfAdjoint (ContinuousLinearMap.id ℂ H - V.starProjection) ∧
    (ContinuousLinearMap.id ℂ H - V.starProjection).comp
      (ContinuousLinearMap.id ℂ H - V.starProjection) =
      ContinuousLinearMap.id ℂ H - V.starProjection := by
  have hP_sa : IsSelfAdjoint V.starProjection := isSelfAdjoint_starProjection V
  have hId_sa : IsSelfAdjoint (ContinuousLinearMap.id ℂ H) := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id]
  have hQP : (ContinuousLinearMap.id ℂ H - V.starProjection).comp V.starProjection = 0 :=
    (starProjection_comp_compl V).2
  constructor
  · exact hId_sa.sub hP_sa
  · rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, hQP, sub_zero]

/-- Orthogonal decomposition of any vector `z : H` under `P = V.starProjection` and
`Q = 1 - P`: `⟪P z, Q z⟫_ℂ = 0` and `P z + Q z = z`. -/
theorem inner_orthogonal_decomp (V : Submodule ℂ H) [V.HasOrthogonalProjection] :
    ∀ z : H,
      ⟪V.starProjection z, (ContinuousLinearMap.id ℂ H - V.starProjection) z⟫_ℂ = 0 ∧
      V.starProjection z + (ContinuousLinearMap.id ℂ H - V.starProjection) z = z := by
  intro z
  have hPQ : V.starProjection.comp (ContinuousLinearMap.id ℂ H - V.starProjection) = 0 :=
    (starProjection_comp_compl V).1
  constructor
  · have hsymm : ⟪V.starProjection z, (ContinuousLinearMap.id ℂ H - V.starProjection) z⟫_ℂ =
        ⟪z, V.starProjection ((ContinuousLinearMap.id ℂ H - V.starProjection) z)⟫_ℂ :=
      V.starProjection_isSymmetric z ((ContinuousLinearMap.id ℂ H - V.starProjection) z)
    rw [hsymm]
    change ⟪z, (V.starProjection.comp (ContinuousLinearMap.id ℂ H - V.starProjection)) z⟫_ℂ = 0
    simp [hPQ]
  · simp

end OrthogonalProjectionComplement

section SchurCrossTerm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Exact operator cross-term identity `B B* = P G² P - (P G P)²`:
for `P = V.starProjection`, `Q = 1 - P`, and any bounded operator `G : H →L[ℂ] H`,
`(P ∘L G ∘L Q) ∘L (Q ∘L G ∘L P) = P ∘L (G ∘L G) ∘L P - (P ∘L G ∘L P) ∘L (P ∘L G ∘L P)`. -/
theorem schur_cross_term_identity (V : Submodule ℂ H) [V.HasOrthogonalProjection]
    (G : H →L[ℂ] H) :
    let P := V.starProjection
    let Q := ContinuousLinearMap.id ℂ H - P
    (P.comp (G.comp Q)).comp (Q.comp (G.comp P)) =
      P.comp ((G.comp G).comp P) - (P.comp (G.comp P)).comp (P.comp (G.comp P)) := by
  intro P Q
  have hQ_idem : Q.comp Q = Q := (compl_isSelfAdjoint V).2
  have hP_idem : P.comp P = P := V.isIdempotentElem_starProjection.eq
  have hright :
      P.comp (G.comp (P.comp (G.comp P))) = (P.comp (G.comp P)).comp (P.comp (G.comp P)) := by
    calc
      P.comp (G.comp (P.comp (G.comp P)))
          = P.comp (G.comp ((P.comp P).comp (G.comp P))) := by rw [hP_idem]
      _ = (P.comp (G.comp P)).comp (P.comp (G.comp P)) := by
          simp only [ContinuousLinearMap.comp_assoc]
  calc
    (P.comp (G.comp Q)).comp (Q.comp (G.comp P))
        = P.comp (G.comp ((Q.comp Q).comp (G.comp P))) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = P.comp (G.comp (Q.comp (G.comp P))) := by
          rw [hQ_idem]
    _ = P.comp (G.comp ((ContinuousLinearMap.id ℂ H - P).comp (G.comp P))) := rfl
    _ = P.comp (G.comp (G.comp P - P.comp (G.comp P))) := by
          rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp]
    _ = P.comp (G.comp (G.comp P) - G.comp (P.comp (G.comp P))) := by
          rw [ContinuousLinearMap.comp_sub]
    _ = P.comp (G.comp (G.comp P)) - P.comp (G.comp (P.comp (G.comp P))) := by
          rw [ContinuousLinearMap.comp_sub]
    _ = P.comp ((G.comp G).comp P) - (P.comp (G.comp P)).comp (P.comp (G.comp P)) := by
          rw [hright]
          simp only [ContinuousLinearMap.comp_assoc]

/-- Quadratic-form equivalence for the Schur cross-term: for self-adjoint `G`,
`‖Q (G (P x))‖^2 = (⟪((P ∘L G ∘L Q) ∘L (Q ∘L G ∘L P)) x, x⟫_ℂ).re`. -/
theorem schur_cross_term_norm_sq (V : Submodule ℂ H) [V.HasOrthogonalProjection]
    (G : H →L[ℂ] H) (hG : IsSelfAdjoint G) (x : H) :
    let P := V.starProjection
    let Q := ContinuousLinearMap.id ℂ H - P
    ‖Q (G (P x))‖ ^ 2 =
      (⟪((P.comp (G.comp Q)).comp (Q.comp (G.comp P))) x, x⟫_ℂ).re := by
  intro P Q
  have hP_adj : ContinuousLinearMap.adjoint P = P := (isSelfAdjoint_starProjection V).adjoint_eq
  have hQ_adj : ContinuousLinearMap.adjoint Q = Q := (compl_isSelfAdjoint V).1.adjoint_eq
  have hG_adj : ContinuousLinearMap.adjoint G = G := hG.adjoint_eq
  have hB_adj : ContinuousLinearMap.adjoint (P.comp (G.comp Q)) = Q.comp (G.comp P) := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      hP_adj, hG_adj, hQ_adj, ContinuousLinearMap.comp_assoc]
  have hinner :
      ⟪((P.comp (G.comp Q)).comp (Q.comp (G.comp P))) x, x⟫_ℂ =
        ⟪Q (G (P x)), Q (G (P x))⟫_ℂ := by
    change ⟪(P.comp (G.comp Q)) ((Q.comp (G.comp P)) x), x⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_right, hB_adj]
    rfl
  rw [hinner]
  have hnorm : (⟪Q (G (P x)), Q (G (P x))⟫_ℂ).re = ‖Q (G (P x))‖ ^ 2 := by
    simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  exact hnorm.symm

end SchurCrossTerm

section SchurComplementPositivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Quantitative infinite-dimensional Hilbert-space block Schur-complement lower bound:
if `G` is self-adjoint, `Q G Q ≥ δ Q` with `δ > 0`, and the finite-block Schur complement
satisfies `P G P - δ⁻¹ (P G Q)(Q G P) ≥ c P`, then for every `z : H`,
`c * ‖P z‖^2 + δ * (‖Q z‖ - δ⁻¹ * ‖Q (G (P z))‖)^2 ≤ (⟪G z, z⟫_ℂ).re`. -/
theorem schur_complement_lower_bound (V : Submodule ℂ H) [V.HasOrthogonalProjection]
    (G : H →L[ℂ] H) (hG : IsSelfAdjoint G) {δ c : ℝ} (hδ : 0 < δ)
    (hQ : ∀ y : H, δ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection) y‖ ^ 2 ≤
      (⟪G ((ContinuousLinearMap.id ℂ H - V.starProjection) y),
         (ContinuousLinearMap.id ℂ H - V.starProjection) y⟫_ℂ).re)
    (hP : ∀ x : H, c * ‖V.starProjection x‖ ^ 2 ≤
      (⟪G (V.starProjection x), V.starProjection x⟫_ℂ).re -
        δ⁻¹ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection) (G (V.starProjection x))‖ ^ 2)
    (z : H) :
    let P := V.starProjection
    let Q := ContinuousLinearMap.id ℂ H - P
    c * ‖P z‖ ^ 2 + δ * (‖Q z‖ - δ⁻¹ * ‖Q (G (P z))‖) ^ 2 ≤ (⟪G z, z⟫_ℂ).re := by
  intro P Q
  set u : H := P z
  set v : H := Q z
  have hz : u + v = z := (inner_orthogonal_decomp V z).2
  have hQ_symm := (compl_isSelfAdjoint V).1.isSymmetric
  have hG_symm := hG.isSymmetric
  have hQv : Q v = v := by
    exact congrArg (fun f : H →L[ℂ] H => f z) (compl_isSelfAdjoint V).2
  have hcross_symm : (⟪G v, u⟫_ℂ).re = (⟪G u, v⟫_ℂ).re := by
    have h1 : ⟪G v, u⟫_ℂ = ⟪v, G u⟫_ℂ := hG_symm v u
    rw [h1]
    have hconj := congrArg Complex.re (inner_conj_symm (G u) v)
    rw [Complex.conj_re] at hconj
    exact hconj
  have hcross_Q : ⟪G u, v⟫_ℂ = ⟪Q (G u), v⟫_ℂ := by
    have h1 : ⟪Q (G u), v⟫_ℂ = ⟪G u, Q v⟫_ℂ := hQ_symm (G u) v
    rw [h1, hQv]
  have hexpand : (⟪G z, z⟫_ℂ).re =
      (⟪G u, u⟫_ℂ).re + 2 * (⟪Q (G u), v⟫_ℂ).re + (⟪G v, v⟫_ℂ).re := by
    conv_lhs => rw [← hz]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right]
    simp only [Complex.add_re]
    rw [hcross_symm, hcross_Q]
    ring
  have hcs : -(‖Q (G u)‖ * ‖v‖) ≤ (⟪Q (G u), v⟫_ℂ).re := by
    have h1 : |(⟪Q (G u), v⟫_ℂ).re| ≤ ‖⟪Q (G u), v⟫_ℂ‖ := Complex.abs_re_le_norm _
    have h2 : ‖⟪Q (G u), v⟫_ℂ‖ ≤ ‖Q (G u)‖ * ‖v‖ := norm_inner_le_norm _ _
    have h3 : |(⟪Q (G u), v⟫_ℂ).re| ≤ ‖Q (G u)‖ * ‖v‖ := le_trans h1 h2
    exact (abs_le.mp h3).1
  have hv_coerc : δ * ‖v‖ ^ 2 ≤ (⟪G v, v⟫_ℂ).re := hQ z
  have hu_schur : c * ‖u‖ ^ 2 ≤ (⟪G u, u⟫_ℂ).re - δ⁻¹ * ‖Q (G u)‖ ^ 2 := hP z
  have hsq :
      δ * (‖v‖ - δ⁻¹ * ‖Q (G u)‖) ^ 2 =
        δ * ‖v‖ ^ 2 - 2 * (‖Q (G u)‖ * ‖v‖) + δ⁻¹ * ‖Q (G u)‖ ^ 2 := by
    have hδ0 : δ ≠ 0 := hδ.ne'
    field_simp
    ring
  linarith

/-- Infinite-dimensional Hilbert-space block Schur-complement nonnegativity theorem:
if `G` is bounded self-adjoint, `Q G Q ≥ δ Q` with `δ > 0`, and
`P G P - δ⁻¹ (P G Q)(Q G P) ≥ c P` with `c ≥ 0`, then `0 ≤ (⟪G z, z⟫_ℂ).re` for all `z : H`. -/
theorem schur_complement_nonneg (V : Submodule ℂ H) [V.HasOrthogonalProjection]
    (G : H →L[ℂ] H) (hG : IsSelfAdjoint G) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c)
    (hQ : ∀ y : H, δ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection) y‖ ^ 2 ≤
      (⟪G ((ContinuousLinearMap.id ℂ H - V.starProjection) y),
         (ContinuousLinearMap.id ℂ H - V.starProjection) y⟫_ℂ).re)
    (hP : ∀ x : H, c * ‖V.starProjection x‖ ^ 2 ≤
      (⟪G (V.starProjection x), V.starProjection x⟫_ℂ).re -
        δ⁻¹ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection) (G (V.starProjection x))‖ ^ 2) :
    ∀ z : H, 0 ≤ (⟪G z, z⟫_ℂ).re := by
  intro z
  have hlb := schur_complement_lower_bound V G hG hδ hQ hP z
  have h1 : 0 ≤ c * ‖V.starProjection z‖ ^ 2 := by positivity
  have h2 : 0 ≤ δ * (‖(ContinuousLinearMap.id ℂ H - V.starProjection) z‖ -
      δ⁻¹ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection) (G (V.starProjection z))‖) ^ 2 := by
    positivity
  linarith

/-- Infinite-dimensional Hilbert-space block Schur-complement strict positivity theorem:
under the same hypotheses with `0 < c`, every nonzero `z : H` satisfies `0 < (⟪G z, z⟫_ℂ).re`. -/
theorem schur_complement_strict_pos (V : Submodule ℂ H) [V.HasOrthogonalProjection]
    (G : H →L[ℂ] H) (hG : IsSelfAdjoint G) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (hQ : ∀ y : H, δ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection) y‖ ^ 2 ≤
      (⟪G ((ContinuousLinearMap.id ℂ H - V.starProjection) y),
         (ContinuousLinearMap.id ℂ H - V.starProjection) y⟫_ℂ).re)
    (hP : ∀ x : H, c * ‖V.starProjection x‖ ^ 2 ≤
      (⟪G (V.starProjection x), V.starProjection x⟫_ℂ).re -
        δ⁻¹ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection) (G (V.starProjection x))‖ ^ 2) :
    ∀ z : H, z ≠ 0 → 0 < (⟪G z, z⟫_ℂ).re := by
  intro z hz
  have hlb := schur_complement_lower_bound V G hG hδ hQ hP z
  by_contra hle
  push Not at hle
  set P := V.starProjection
  set Q := ContinuousLinearMap.id ℂ H - P
  have h1 : 0 ≤ c * ‖P z‖ ^ 2 := by positivity
  have h2 : 0 ≤ δ * (‖Q z‖ - δ⁻¹ * ‖Q (G (P z))‖) ^ 2 := by positivity
  have hterm1 : c * ‖P z‖ ^ 2 = 0 := by linarith
  have hterm2 : δ * (‖Q z‖ - δ⁻¹ * ‖Q (G (P z))‖) ^ 2 = 0 := by linarith
  have hPz_norm : ‖P z‖ = 0 := by
    have hsq0 : ‖P z‖ ^ 2 = 0 := (mul_eq_zero.mp hterm1).resolve_left hc.ne'
    exact sq_eq_zero_iff.mp hsq0
  have hPz : P z = 0 := norm_eq_zero.mp hPz_norm
  have hQGPz : ‖Q (G (P z))‖ = 0 := by
    rw [hPz, map_zero, map_zero, norm_zero]
  have hQz_norm : ‖Q z‖ = 0 := by
    rw [hQGPz, mul_zero, sub_zero] at hterm2
    have hsq0 : ‖Q z‖ ^ 2 = 0 := (mul_eq_zero.mp hterm2).resolve_left hδ.ne'
    exact sq_eq_zero_iff.mp hsq0
  have hQz : Q z = 0 := norm_eq_zero.mp hQz_norm
  have hz0 : z = 0 := by
    have hdecomp := (inner_orthogonal_decomp V z).2
    rw [hPz, hQz, add_zero] at hdecomp
    exact hdecomp.symm
  exact hz hz0

end SchurComplementPositivity

section PathShiftNormBound

/-- Weighted AM-GM inequality `2 a b ≤ (q / p) a^2 + (p / q) b^2` for `p, q > 0`. -/
private lemma two_mul_le_weighted_sq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a b : ℝ) :
    2 * a * b ≤ (q / p) * a ^ 2 + (p / q) * b ^ 2 := by
  have hsq : 0 ≤ (q * a - p * b) ^ 2 / (p * q) := div_nonneg (sq_nonneg _) (mul_pos hp hq).le
  have hident :
      (q * a - p * b) ^ 2 / (p * q) = (q / p) * a ^ 2 + (p / q) * b ^ 2 - 2 * a * b := by
    have hp0 : p ≠ 0 := hp.ne'
    have hq0 : q ≠ 0 := hq.ne'
    field_simp
    ring
  linarith

/-- Trigonometric recurrence `sin (j * θ) + sin ((j + 2) * θ) = 2 cos θ * sin ((j + 1) * θ)`. -/
private lemma sin_add_sin_two_step (j : ℕ) (θ : ℝ) :
    Real.sin ((j : ℝ) * θ) + Real.sin (((j + 2 : ℕ) : ℝ) * θ) =
      2 * Real.cos θ * Real.sin (((j + 1 : ℕ) : ℝ) * θ) := by
  have h1 : (j : ℝ) * θ = ((j + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
  have h2 : ((j + 2 : ℕ) : ℝ) * θ = ((j + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
  rw [h1, h2, Real.sin_sub, Real.sin_add]
  ring

/-- Exact path-orbit shift quadratic form bound: for any `n > 0` and `x : Fin n → ℝ`,
`∑_{k=0}^{n-2} 2 x_k x_{k+1} ≤ 2 cos(π / (n + 1)) * ∑_{k=0}^{n-1} x_k^2`. -/
theorem path_shift_quadratic_le {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∑ k : Fin (n - 1), 2 * x ⟨k.1, by omega⟩ * x ⟨k.1 + 1, by omega⟩ ≤
      2 * Real.cos (Real.pi / (n + 1 : ℝ)) * ∑ k : Fin n, (x k) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  set θ : ℝ := Real.pi / ((m + 1 : ℕ) + 1 : ℝ)
  set s : ℕ → ℝ := fun r => Real.sin ((r : ℝ) * θ)
  have hden_pos : (0 : ℝ) < ((m + 1 : ℕ) + 1 : ℝ) := by positivity
  have hs_pos : ∀ r : ℕ, 0 < r → r ≤ m + 1 → 0 < s r := by
    intro r hr0 hrm
    apply Real.sin_pos_of_pos_of_lt_pi
    · have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr0
      have hθ_pos : 0 < θ := div_pos Real.pi_pos hden_pos
      exact mul_pos hr_pos hθ_pos
    · have hr_lt : (r : ℝ) < ((m + 1 : ℕ) + 1 : ℝ) := by
        exact_mod_cast (Nat.lt_succ_of_le hrm)
      calc
        (r : ℝ) * θ = ((r : ℝ) / ((m + 1 : ℕ) + 1 : ℝ)) * Real.pi := by
          dsimp [θ]; ring
        _ < 1 * Real.pi := by
          apply mul_lt_mul_of_pos_right
          · exact (div_lt_one hden_pos).mpr hr_lt
          · exact Real.pi_pos
        _ = Real.pi := one_mul _
  have hs0 : s 0 = 0 := by simp [s]
  have hs_end : s (m + 2) = 0 := by
    have harg : ((m + 2 : ℕ) : ℝ) * θ = Real.pi := by
      dsimp [θ]
      have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) + 1 : ℝ) := by push_cast; ring
      rw [hcast]
      exact mul_div_cancel₀ Real.pi hden_pos.ne'
    dsimp only [s]
    rw [harg, Real.sin_pi]
  have hstep :
      ∑ k : Fin m, 2 * x ⟨k.1, by omega⟩ * x ⟨k.1 + 1, by omega⟩ ≤
        (∑ k : Fin m, (s (k.1 + 2) / s (k.1 + 1)) * (x ⟨k.1, by omega⟩) ^ 2) +
        (∑ k : Fin m, (s (k.1 + 1) / s (k.1 + 2)) * (x ⟨k.1 + 1, by omega⟩) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    exact two_mul_le_weighted_sq
      (hs_pos (k.1 + 1) (Nat.succ_pos _) (by omega))
      (hs_pos (k.1 + 2) (Nat.succ_pos _) (by omega))
      (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩)
  have hsum1 :
      ∑ k : Fin m, (s (k.1 + 2) / s (k.1 + 1)) * (x ⟨k.1, by omega⟩) ^ 2 =
        ∑ j : Fin (m + 1), (s (j.1 + 2) / s (j.1 + 1)) * (x j) ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    have hlast : (s ((Fin.last m).1 + 2) / s ((Fin.last m).1 + 1)) * (x (Fin.last m)) ^ 2 = 0 := by
      simp [Fin.last, hs_end]
    rw [hlast, add_zero]
    rfl
  have hsum2 :
      ∑ k : Fin m, (s (k.1 + 1) / s (k.1 + 2)) * (x ⟨k.1 + 1, by omega⟩) ^ 2 =
        ∑ j : Fin (m + 1), (s j.1 / s (j.1 + 1)) * (x j) ^ 2 := by
    rw [Fin.sum_univ_succ]
    have hfirst : (s (0 : Fin (m + 1)).1 / s ((0 : Fin (m + 1)).1 + 1)) * (x 0) ^ 2 = 0 := by
      simp [hs0]
    rw [hfirst, zero_add]
    rfl
  have hcombine :
      (∑ j : Fin (m + 1), (s (j.1 + 2) / s (j.1 + 1)) * (x j) ^ 2) +
      (∑ j : Fin (m + 1), (s j.1 / s (j.1 + 1)) * (x j) ^ 2) =
        2 * Real.cos θ * ∑ j : Fin (m + 1), (x j) ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpos : s (j.1 + 1) ≠ 0 := (hs_pos (j.1 + 1) (Nat.succ_pos _) (by omega)).ne'
    have htrig : s j.1 + s (j.1 + 2) = 2 * Real.cos θ * s (j.1 + 1) :=
      sin_add_sin_two_step j.1 θ
    calc
      (s (j.1 + 2) / s (j.1 + 1)) * (x j) ^ 2 + (s j.1 / s (j.1 + 1)) * (x j) ^ 2
          = ((s j.1 + s (j.1 + 2)) / s (j.1 + 1)) * (x j) ^ 2 := by ring
      _ = ((2 * Real.cos θ * s (j.1 + 1)) / s (j.1 + 1)) * (x j) ^ 2 := by rw [htrig]
      _ = 2 * Real.cos θ * (x j) ^ 2 := by
        rw [mul_div_cancel_right₀ _ hpos]
  have hbound :
      ∑ k : Fin m, 2 * x ⟨k.1, by omega⟩ * x ⟨k.1 + 1, by omega⟩ ≤
        2 * Real.cos θ * ∑ j : Fin (m + 1), (x j) ^ 2 := by
    calc
      ∑ k : Fin m, 2 * x ⟨k.1, by omega⟩ * x ⟨k.1 + 1, by omega⟩
          ≤ (∑ k : Fin m, (s (k.1 + 2) / s (k.1 + 1)) * (x ⟨k.1, by omega⟩) ^ 2) +
            (∑ k : Fin m, (s (k.1 + 1) / s (k.1 + 2)) * (x ⟨k.1 + 1, by omega⟩) ^ 2) := hstep
      _ = (∑ j : Fin (m + 1), (s (j.1 + 2) / s (j.1 + 1)) * (x j) ^ 2) +
          (∑ j : Fin (m + 1), (s j.1 / s (j.1 + 1)) * (x j) ^ 2) := by rw [hsum1, hsum2]
      _ = 2 * Real.cos θ * ∑ j : Fin (m + 1), (x j) ^ 2 := hcombine
  simpa [θ] using hbound

/-- Absolute-value version of the path-orbit shift norm bound: for any `n > 0` and
`x : Fin n → ℝ`,
`|∑_{k=0}^{n-2} 2 x_k x_{k+1}| ≤ 2 cos(π / (n + 1)) * ∑_{k=0}^{n-1} x_k^2`. -/
theorem abs_path_shift_quadratic_le {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    |∑ k : Fin (n - 1), 2 * x ⟨k.1, by omega⟩ * x ⟨k.1 + 1, by omega⟩| ≤
      2 * Real.cos (Real.pi / (n + 1 : ℝ)) * ∑ k : Fin n, (x k) ^ 2 := by
  calc
    |∑ k : Fin (n - 1), 2 * x ⟨k.1, by omega⟩ * x ⟨k.1 + 1, by omega⟩|
        ≤ ∑ k : Fin (n - 1), |2 * x ⟨k.1, by omega⟩ * x ⟨k.1 + 1, by omega⟩| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin (n - 1), 2 * |x ⟨k.1, by omega⟩| * |x ⟨k.1 + 1, by omega⟩| := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * Real.cos (Real.pi / (n + 1 : ℝ)) * ∑ k : Fin n, |x k| ^ 2 :=
          path_shift_quadratic_le hn (fun k => |x k|)
    _ = 2 * Real.cos (Real.pi / (n + 1 : ℝ)) * ∑ k : Fin n, (x k) ^ 2 := by
          simp [sq_abs]

end PathShiftNormBound

section WeightedSchurTest

/-- Exact weighted Schur-test quadratic form bound: for any finite index type `ι`,
symmetric nonnegative kernel `K : ι → ι → ℝ`, strictly positive weights `q : ι → ℝ`,
row-sum bound `∑ j, K i j * q j ≤ M * q i`, and vector `x : ι → ℝ`,
`∑ i, ∑ j, K i j * x i * x j ≤ M * ∑ i, (x i) ^ 2`. -/
theorem weighted_schur_test_quadratic_le {ι : Type*} [Fintype ι]
    (K : ι → ι → ℝ) (hK_nonneg : ∀ i j, 0 ≤ K i j) (hK_symm : ∀ i j, K i j = K j i)
    (q : ι → ℝ) (hq : ∀ i, 0 < q i) {M : ℝ} (hrow : ∀ i, ∑ j, K i j * q j ≤ M * q i)
    (x : ι → ℝ) :
    ∑ i, ∑ j, K i j * x i * x j ≤ M * ∑ i, (x i) ^ 2 := by
  have h2 :
      2 * ∑ i, ∑ j, K i j * x i * x j ≤
        (∑ i, ∑ j, K i j * ((q j / q i) * (x i) ^ 2)) +
        (∑ i, ∑ j, K i j * ((q i / q j) * (x j) ^ 2)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hmul : 2 * (K i j * x i * x j) = K i j * (2 * x i * x j) := by ring
    rw [hmul, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (two_mul_le_weighted_sq (hq i) (hq j) (x i) (x j)) (hK_nonneg i j)
  have hswap :
      ∑ i, ∑ j, K i j * ((q i / q j) * (x j) ^ 2) =
        ∑ i, ∑ j, K i j * ((q j / q i) * (x i) ^ 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hK_symm i j]
  have hhalf :
      ∑ i, ∑ j, K i j * x i * x j ≤ ∑ i, ∑ j, K i j * ((q j / q i) * (x i) ^ 2) := by
    rw [hswap] at h2
    linarith
  calc
    ∑ i, ∑ j, K i j * x i * x j
        ≤ ∑ i, ∑ j, K i j * ((q j / q i) * (x i) ^ 2) := hhalf
    _ ≤ ∑ i, M * (x i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hfactor :
          ∑ j, K i j * ((q j / q i) * (x i) ^ 2) =
            ((∑ j, K i j * q j) / q i) * (x i) ^ 2 := by
        rw [Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hfactor]
      have hdiv : (∑ j, K i j * q j) / q i ≤ M := by
        rw [div_le_iff₀ (hq i)]
        exact hrow i
      exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg (x i))
    _ = M * ∑ i, (x i) ^ 2 := by rw [Finset.mul_sum]

/-- Absolute-value weighted Schur-test quadratic form bound: under the same hypotheses,
`|∑ i, ∑ j, K i j * x i * x j| ≤ M * ∑ i, (x i) ^ 2`. -/
theorem abs_weighted_schur_test_quadratic_le {ι : Type*} [Fintype ι]
    (K : ι → ι → ℝ) (hK_nonneg : ∀ i j, 0 ≤ K i j) (hK_symm : ∀ i j, K i j = K j i)
    (q : ι → ℝ) (hq : ∀ i, 0 < q i) {M : ℝ} (hrow : ∀ i, ∑ j, K i j * q j ≤ M * q i)
    (x : ι → ℝ) :
    |∑ i, ∑ j, K i j * x i * x j| ≤ M * ∑ i, (x i) ^ 2 := by
  calc
    |∑ i, ∑ j, K i j * x i * x j|
        ≤ ∑ i, |∑ j, K i j * x i * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |K i j * x i * x j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ j, K i j * |x i| * |x j| := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hK_nonneg i j)]
    _ ≤ M * ∑ i, |x i| ^ 2 :=
          weighted_schur_test_quadratic_le K hK_nonneg hK_symm q hq hrow (fun i => |x i|)
    _ = M * ∑ i, (x i) ^ 2 := by simp [sq_abs]

end WeightedSchurTest

section OperatorCrossTermConvexity

/-- Weighted Cauchy–Schwarz / Jensen convexity bound on finite real sums:
for nonnegative weights `w q ≥ 0`, `(∑ q ∈ s, w q * a q) ^ 2 ≤ (∑ q ∈ s, w q) * ∑ q ∈ s, w q * (a q) ^ 2`. -/
theorem weighted_sum_sq_le {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ q ∈ s, 0 ≤ w q) :
    (∑ q ∈ s, w q * a q) ^ 2 ≤ (∑ q ∈ s, w q) * ∑ q ∈ s, w q * (a q) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (a i - a j) ^ 2 := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
    exact mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)
  have hident :
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * (a i - a j) ^ 2 =
        2 * ((∑ i ∈ s, w i) * (∑ j ∈ s, w j * (a j) ^ 2) - (∑ i ∈ s, w i * a i) ^ 2) := by
    have hexp :
        ∑ i ∈ s, ∑ j ∈ s, w i * w j * (a i - a j) ^ 2 =
          (∑ i ∈ s, ∑ j ∈ s, (w i * (a i) ^ 2) * w j) -
          2 * (∑ i ∈ s, ∑ j ∈ s, (w i * a i) * (w j * a j)) +
          (∑ i ∈ s, ∑ j ∈ s, w i * (w j * (a j) ^ 2)) := by
      have hterm : ∀ i j : ι,
          w i * w j * (a i - a j) ^ 2 =
            (w i * (a i) ^ 2) * w j - 2 * ((w i * a i) * (w j * a j)) +
              w i * (w j * (a j) ^ 2) := fun i j => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hexp]
    have h1 : ∑ i ∈ s, ∑ j ∈ s, (w i * (a i) ^ 2) * w j =
        (∑ i ∈ s, w i * (a i) ^ 2) * (∑ j ∈ s, w j) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : ∑ i ∈ s, ∑ j ∈ s, (w i * a i) * (w j * a j) =
        (∑ i ∈ s, w i * a i) * (∑ j ∈ s, w j * a j) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h3 : ∑ i ∈ s, ∑ j ∈ s, w i * (w j * (a j) ^ 2) =
        (∑ i ∈ s, w i) * (∑ j ∈ s, w j * (a j) ^ 2) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [h1, h2, h3]
    ring
  linarith

/-- Operator-matrix cross-term convexity bound: in any real normed space (in particular any
complex Hilbert space `H` or operator space `H →L[ℂ] H`), for any finite index type `ι` and
nonnegative weights `w : ι → ℝ`,
`‖∑ q, w q • v q‖ ^ 2 ≤ (∑ q, w q) * ∑ q, w q * ‖v q‖ ^ 2`. -/
theorem operator_sum_norm_sq_le {ι : Type*} [Fintype ι]
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (w : ι → ℝ) (hw : ∀ q, 0 ≤ w q) (v : ι → E) :
    ‖∑ q, w q • v q‖ ^ 2 ≤ (∑ q, w q) * ∑ q, w q * ‖v q‖ ^ 2 := by
  have htri : ‖∑ q, w q • v q‖ ≤ ∑ q, w q * ‖v q‖ := by
    calc
      ‖∑ q, w q • v q‖
          ≤ ∑ q, ‖w q • v q‖ := norm_sum_le _ _
      _ = ∑ q, w q * ‖v q‖ := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (hw q)]
  have hsq : ‖∑ q, w q • v q‖ ^ 2 ≤ (∑ q, w q * ‖v q‖) ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  exact le_trans hsq (weighted_sum_sq_le Finset.univ w (fun q => ‖v q‖) (fun q _ => hw q))

end OperatorCrossTermConvexity

section VariationalParallelSumSchur

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Exact quantitative variational parallel-sum identity/inequality before discarding the two
nonnegative residual terms `δ * (‖v‖ - δ⁻¹ * ‖Q (M (u - w))‖)^2` and
`(⟪M (v + w), v + w⟫_ℂ).re`. -/
private lemma parallel_sum_psd_shift_core (V : Submodule ℂ H) [V.HasOrthogonalProjection]
    (M : H →L[ℂ] H) (hM_sa : IsSelfAdjoint M) {δ : ℝ} (hδ : 0 < δ)
    (u v w : H) (hv : (ContinuousLinearMap.id ℂ H - V.starProjection) v = v) :
    let Q := ContinuousLinearMap.id ℂ H - V.starProjection
    δ * (‖v‖ - δ⁻¹ * ‖Q (M (u - w))‖) ^ 2 + (⟪M (v + w), v + w⟫_ℂ).re ≤
      2 * (⟪M u, v⟫_ℂ).re + δ * ‖v‖ ^ 2 + (⟪M v, v⟫_ℂ).re +
        δ⁻¹ * ‖Q (M (u - w))‖ ^ 2 + (⟪M w, w⟫_ℂ).re := by
  intro Q
  have hQ_symm := (compl_isSelfAdjoint V).1.isSymmetric
  have hM_symm := hM_sa.isSymmetric
  have hM_cross : (⟪M v, w⟫_ℂ).re = (⟪M w, v⟫_ℂ).re := by
    have h1 : ⟪M v, w⟫_ℂ = ⟪v, M w⟫_ℂ := hM_symm v w
    rw [h1]
    have hconj := congrArg Complex.re (inner_conj_symm (M w) v)
    rw [Complex.conj_re] at hconj
    exact hconj
  have hM_expand : (⟪M (v + w), v + w⟫_ℂ).re =
      (⟪M v, v⟫_ℂ).re + 2 * (⟪M w, v⟫_ℂ).re + (⟪M w, w⟫_ℂ).re := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right]
    simp only [Complex.add_re]
    rw [hM_cross]
    ring
  have hcross_Q : ⟪M (u - w), v⟫_ℂ = ⟪Q (M (u - w)), v⟫_ℂ := by
    have h1 : ⟪Q (M (u - w)), v⟫_ℂ = ⟪M (u - w), Q v⟫_ℂ := hQ_symm (M (u - w)) v
    rw [h1, hv]
  have hcs : -(‖Q (M (u - w))‖ * ‖v‖) ≤ (⟪Q (M (u - w)), v⟫_ℂ).re := by
    have h1 : |(⟪Q (M (u - w)), v⟫_ℂ).re| ≤ ‖⟪Q (M (u - w)), v⟫_ℂ‖ :=
      Complex.abs_re_le_norm _
    have h2 : ‖⟪Q (M (u - w)), v⟫_ℂ‖ ≤ ‖Q (M (u - w))‖ * ‖v‖ := norm_inner_le_norm _ _
    exact (abs_le.mp (le_trans h1 h2)).1
  have hsplit : (⟪M u, v⟫_ℂ).re = (⟪Q (M (u - w)), v⟫_ℂ).re + (⟪M w, v⟫_ℂ).re := by
    have huw : (u - w) + w = u := sub_add_cancel u w
    conv_lhs => rw [← huw]
    rw [map_add, inner_add_left, Complex.add_re, hcross_Q]
  have hsq :
      δ * (‖v‖ - δ⁻¹ * ‖Q (M (u - w))‖) ^ 2 =
        δ * ‖v‖ ^ 2 - 2 * (‖Q (M (u - w))‖ * ‖v‖) + δ⁻¹ * ‖Q (M (u - w))‖ ^ 2 := by
    have hδ0 : δ ≠ 0 := hδ.ne'
    field_simp
    ring
  linarith

/-- **Exact Variational Parallel-Sum Complement Inequality** (Round 8 Theorem 2):
for any orthogonal projection `P = V.starProjection`, `Q = 1 - P`, positive-semidefinite
self-adjoint operator `M : H →L[ℂ] H`, `δ > 0`, arbitrary bounded operator `T : H →L[ℂ] H`,
vector `u : H`, and `v ∈ Vᗮ` (`Q v = v`), writing `w := P (T u)`:
`-(δ⁻¹ * ‖Q (M (u - w))‖^2 + (⟪M w, w⟫_ℂ).re) ≤ 2 * (⟪M u, v⟫_ℂ).re + δ * ‖v‖^2 + (⟪M v, v⟫_ℂ).re`.

Eliminates matrix inversion on infinite-dimensional Hilbert spaces by combining
`0 ≤ (⟪M (v + w), v + w⟫_ℂ).re` with Cauchy–Schwarz/AM–GM on `Q (M (u - w))` and `v`. -/
theorem parallel_sum_psd_shift_bound (V : Submodule ℂ H) [V.HasOrthogonalProjection]
    (M T : H →L[ℂ] H) (hM_sa : IsSelfAdjoint M)
    (hM_pos : ∀ z : H, 0 ≤ (⟪M z, z⟫_ℂ).re)
    {δ : ℝ} (hδ : 0 < δ) (u v : H)
    (hv : (ContinuousLinearMap.id ℂ H - V.starProjection) v = v) :
    let P := V.starProjection
    let Q := ContinuousLinearMap.id ℂ H - P
    let w := P (T u);
    -(δ⁻¹ * ‖Q (M (u - w))‖ ^ 2 + (⟪M w, w⟫_ℂ).re) ≤
      2 * (⟪M u, v⟫_ℂ).re + δ * ‖v‖ ^ 2 + (⟪M v, v⟫_ℂ).re := by
  intro P Q w
  have hcore := parallel_sum_psd_shift_core V M hM_sa hδ u v w hv
  have h1 : 0 ≤ δ * (‖v‖ - δ⁻¹ * ‖Q (M (u - w))‖) ^ 2 := by positivity
  have h2 : 0 ≤ (⟪M (v + w), v + w⟫_ℂ).re := hM_pos (v + w)
  linarith

/-- Quantitative variational parallel-sum PSD-shift Schur lower bound on an infinite-dimensional
complex Hilbert space: if `G` and `M` are bounded self-adjoint operators with
`Q G Q ≥ δ Q + Q M Q` (`δ > 0`), `P G Q = P M Q`, and the variational Schur complement
on `V` satisfies
`c * ‖u‖^2 ≤ (⟪G u, u⟫_ℂ).re - δ⁻¹ * ‖Q (M (u - P (T u)))‖^2 - (⟪M (P (T u)), P (T u)⟫_ℂ).re`
for all `u = P x`, then for every `z : H`:
`c * ‖P z‖^2 + δ * (‖Q z‖ - δ⁻¹ * ‖Q (M (P z - P (T (P z))))‖)^2 + (⟪M (Q z + P (T (P z))), Q z + P (T (P z))⟫_ℂ).re ≤ (⟪G z, z⟫_ℂ).re`. -/
theorem parallel_sum_schur_lower_bound (V : Submodule ℂ H) [V.HasOrthogonalProjection]
    (G M T : H →L[ℂ] H) (hG : IsSelfAdjoint G) (hM_sa : IsSelfAdjoint M)
    {δ c : ℝ} (hδ : 0 < δ)
    (hQ : ∀ y : H,
      δ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection) y‖ ^ 2 +
        (⟪M ((ContinuousLinearMap.id ℂ H - V.starProjection) y),
           (ContinuousLinearMap.id ℂ H - V.starProjection) y⟫_ℂ).re ≤
      (⟪G ((ContinuousLinearMap.id ℂ H - V.starProjection) y),
         (ContinuousLinearMap.id ℂ H - V.starProjection) y⟫_ℂ).re)
    (hcross :
      V.starProjection.comp (G.comp (ContinuousLinearMap.id ℂ H - V.starProjection)) =
      V.starProjection.comp (M.comp (ContinuousLinearMap.id ℂ H - V.starProjection)))
    (hP : ∀ x : H,
      c * ‖V.starProjection x‖ ^ 2 ≤
        (⟪G (V.starProjection x), V.starProjection x⟫_ℂ).re -
          δ⁻¹ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection)
            (M (V.starProjection x - V.starProjection (T (V.starProjection x))))‖ ^ 2 -
          (⟪M (V.starProjection (T (V.starProjection x))),
             V.starProjection (T (V.starProjection x))⟫_ℂ).re)
    (z : H) :
    let P := V.starProjection
    let Q := ContinuousLinearMap.id ℂ H - P
    let w := P (T (P z))
    c * ‖P z‖ ^ 2 +
      δ * (‖Q z‖ - δ⁻¹ * ‖Q (M (P z - w))‖) ^ 2 +
      (⟪M (Q z + w), Q z + w⟫_ℂ).re ≤ (⟪G z, z⟫_ℂ).re := by
  intro P Q w
  set u : H := P z
  set v : H := Q z
  have hz : u + v = z := (inner_orthogonal_decomp V z).2
  have hPu : P u = u :=
    congrArg (fun f : H →L[ℂ] H => f z) V.isIdempotentElem_starProjection.eq
  have hQv : Q v = v :=
    congrArg (fun f : H →L[ℂ] H => f z) (compl_isSelfAdjoint V).2
  have hG_symm := hG.isSymmetric
  have hG_cross_symm : (⟪G v, u⟫_ℂ).re = (⟪G u, v⟫_ℂ).re := by
    have h1 : ⟪G v, u⟫_ℂ = ⟪v, G u⟫_ℂ := hG_symm v u
    rw [h1]
    have hconj := congrArg Complex.re (inner_conj_symm (G u) v)
    rw [Complex.conj_re] at hconj
    exact hconj
  have hcross_uv : ⟪G u, v⟫_ℂ = ⟪M u, v⟫_ℂ := by
    calc
      ⟪G u, v⟫_ℂ = ⟪u, G v⟫_ℂ := hG_symm u v
      _ = ⟪P u, G v⟫_ℂ := by rw [hPu]
      _ = ⟪u, P (G v)⟫_ℂ := V.starProjection_isSymmetric u (G v)
      _ = ⟪u, (P.comp (G.comp Q)) z⟫_ℂ := rfl
      _ = ⟪u, (P.comp (M.comp Q)) z⟫_ℂ := by rw [hcross]
      _ = ⟪u, P (M v)⟫_ℂ := rfl
      _ = ⟪P u, M v⟫_ℂ := (V.starProjection_isSymmetric u (M v)).symm
      _ = ⟪u, M v⟫_ℂ := by rw [hPu]
      _ = ⟪M u, v⟫_ℂ := (hM_sa.isSymmetric u v).symm
  have hexpand : (⟪G z, z⟫_ℂ).re =
      (⟪G u, u⟫_ℂ).re + 2 * (⟪M u, v⟫_ℂ).re + (⟪G v, v⟫_ℂ).re := by
    conv_lhs => rw [← hz]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right]
    simp only [Complex.add_re]
    rw [hG_cross_symm, hcross_uv]
    ring
  have hcore := parallel_sum_psd_shift_core V M hM_sa hδ u v w hQv
  have hv_coerc : δ * ‖v‖ ^ 2 + (⟪M v, v⟫_ℂ).re ≤ (⟪G v, v⟫_ℂ).re := hQ z
  have hu_schur : c * ‖u‖ ^ 2 ≤
      (⟪G u, u⟫_ℂ).re - δ⁻¹ * ‖Q (M (u - w))‖ ^ 2 - (⟪M w, w⟫_ℂ).re := hP z
  linarith

/-- Variational parallel-sum PSD-shift Schur nonnegativity theorem on an infinite-dimensional
complex Hilbert space: under the block hypotheses `Q G Q ≥ δ Q + Q M Q` (`δ > 0`),
`P G Q = P M Q`, `M ≥ 0`, and variational Schur lower bound `c ≥ 0` on `V`,
`0 ≤ (⟪G z, z⟫_ℂ).re` holds for every `z : H`. -/
theorem parallel_sum_schur_nonneg (V : Submodule ℂ H) [V.HasOrthogonalProjection]
    (G M T : H →L[ℂ] H) (hG : IsSelfAdjoint G) (hM_sa : IsSelfAdjoint M)
    (hM_pos : ∀ z : H, 0 ≤ (⟪M z, z⟫_ℂ).re)
    {δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c)
    (hQ : ∀ y : H,
      δ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection) y‖ ^ 2 +
        (⟪M ((ContinuousLinearMap.id ℂ H - V.starProjection) y),
           (ContinuousLinearMap.id ℂ H - V.starProjection) y⟫_ℂ).re ≤
      (⟪G ((ContinuousLinearMap.id ℂ H - V.starProjection) y),
         (ContinuousLinearMap.id ℂ H - V.starProjection) y⟫_ℂ).re)
    (hcross :
      V.starProjection.comp (G.comp (ContinuousLinearMap.id ℂ H - V.starProjection)) =
      V.starProjection.comp (M.comp (ContinuousLinearMap.id ℂ H - V.starProjection)))
    (hP : ∀ x : H,
      c * ‖V.starProjection x‖ ^ 2 ≤
        (⟪G (V.starProjection x), V.starProjection x⟫_ℂ).re -
          δ⁻¹ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection)
            (M (V.starProjection x - V.starProjection (T (V.starProjection x))))‖ ^ 2 -
          (⟪M (V.starProjection (T (V.starProjection x))),
             V.starProjection (T (V.starProjection x))⟫_ℂ).re) :
    ∀ z : H, 0 ≤ (⟪G z, z⟫_ℂ).re := by
  intro z
  have hlb := parallel_sum_schur_lower_bound V G M T hG hM_sa hδ hQ hcross hP z
  set P := V.starProjection
  set Q := ContinuousLinearMap.id ℂ H - P
  set w := P (T (P z))
  have h1 : 0 ≤ c * ‖P z‖ ^ 2 := by positivity
  have h2 : 0 ≤ δ * (‖Q z‖ - δ⁻¹ * ‖Q (M (P z - w))‖) ^ 2 := by positivity
  have h3 : 0 ≤ (⟪M (Q z + w), Q z + w⟫_ℂ).re := hM_pos (Q z + w)
  linarith

/-- Variational parallel-sum PSD-shift Schur strict positivity theorem on an
infinite-dimensional complex Hilbert space: under the same hypotheses with `0 < c`,
every nonzero `z : H` satisfies `0 < (⟪G z, z⟫_ℂ).re`. -/
theorem parallel_sum_schur_strict_pos (V : Submodule ℂ H) [V.HasOrthogonalProjection]
    (G M T : H →L[ℂ] H) (hG : IsSelfAdjoint G) (hM_sa : IsSelfAdjoint M)
    (hM_pos : ∀ z : H, 0 ≤ (⟪M z, z⟫_ℂ).re)
    {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (hQ : ∀ y : H,
      δ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection) y‖ ^ 2 +
        (⟪M ((ContinuousLinearMap.id ℂ H - V.starProjection) y),
           (ContinuousLinearMap.id ℂ H - V.starProjection) y⟫_ℂ).re ≤
      (⟪G ((ContinuousLinearMap.id ℂ H - V.starProjection) y),
         (ContinuousLinearMap.id ℂ H - V.starProjection) y⟫_ℂ).re)
    (hcross :
      V.starProjection.comp (G.comp (ContinuousLinearMap.id ℂ H - V.starProjection)) =
      V.starProjection.comp (M.comp (ContinuousLinearMap.id ℂ H - V.starProjection)))
    (hP : ∀ x : H,
      c * ‖V.starProjection x‖ ^ 2 ≤
        (⟪G (V.starProjection x), V.starProjection x⟫_ℂ).re -
          δ⁻¹ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection)
            (M (V.starProjection x - V.starProjection (T (V.starProjection x))))‖ ^ 2 -
          (⟪M (V.starProjection (T (V.starProjection x))),
             V.starProjection (T (V.starProjection x))⟫_ℂ).re) :
    ∀ z : H, z ≠ 0 → 0 < (⟪G z, z⟫_ℂ).re := by
  intro z hz
  have hlb := parallel_sum_schur_lower_bound V G M T hG hM_sa hδ hQ hcross hP z
  by_contra hle
  push Not at hle
  set P := V.starProjection
  set Q := ContinuousLinearMap.id ℂ H - P
  set w := P (T (P z))
  have h1 : 0 ≤ c * ‖P z‖ ^ 2 := by positivity
  have h2 : 0 ≤ δ * (‖Q z‖ - δ⁻¹ * ‖Q (M (P z - w))‖) ^ 2 := by positivity
  have h3 : 0 ≤ (⟪M (Q z + w), Q z + w⟫_ℂ).re := hM_pos (Q z + w)
  have hterm1 : c * ‖P z‖ ^ 2 = 0 := by linarith
  have hterm2 : δ * (‖Q z‖ - δ⁻¹ * ‖Q (M (P z - w))‖) ^ 2 = 0 := by linarith
  have hPz_norm : ‖P z‖ = 0 := by
    have hsq0 : ‖P z‖ ^ 2 = 0 := (mul_eq_zero.mp hterm1).resolve_left hc.ne'
    exact sq_eq_zero_iff.mp hsq0
  have hPz : P z = 0 := norm_eq_zero.mp hPz_norm
  have hw0 : w = 0 := by
    dsimp [w]
    rw [hPz, map_zero, map_zero]
  have hQM0 : ‖Q (M (P z - w))‖ = 0 := by
    rw [hPz, hw0, sub_self, map_zero, map_zero, norm_zero]
  have hQz_norm : ‖Q z‖ = 0 := by
    rw [hQM0, mul_zero, sub_zero] at hterm2
    have hsq0 : ‖Q z‖ ^ 2 = 0 := (mul_eq_zero.mp hterm2).resolve_left hδ.ne'
    exact sq_eq_zero_iff.mp hsq0
  have hQz : Q z = 0 := norm_eq_zero.mp hQz_norm
  have hz0 : z = 0 := by
    have hdecomp := (inner_orthogonal_decomp V z).2
    rw [hPz, hQz, add_zero] at hdecomp
    exact hdecomp.symm
  exact hz hz0

end VariationalParallelSumSchur

section MultiCrossParallelSumSchur

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Elementary Cauchy–Schwarz / completing-the-square lower bound for a single auxiliary
cross-term `2 * (⟪N u, v⟫_ℂ).re` with `v ∈ Vᗮ` (`Q v = v`) and weight `α > 0`. -/
private lemma single_cross_term_bound (V : Submodule ℂ H) [V.HasOrthogonalProjection]
    (N : H →L[ℂ] H) {α : ℝ} (hα : 0 < α)
    (u v : H) (hv : (ContinuousLinearMap.id ℂ H - V.starProjection) v = v) :
    let Q := ContinuousLinearMap.id ℂ H - V.starProjection
    α * (‖v‖ - α⁻¹ * ‖Q (N u)‖) ^ 2 ≤
      2 * (⟪N u, v⟫_ℂ).re + α * ‖v‖ ^ 2 + α⁻¹ * ‖Q (N u)‖ ^ 2 := by
  intro Q
  have hQ_symm := (compl_isSelfAdjoint V).1.isSymmetric
  have hcross_Q : ⟪N u, v⟫_ℂ = ⟪Q (N u), v⟫_ℂ := by
    have h1 : ⟪Q (N u), v⟫_ℂ = ⟪N u, Q v⟫_ℂ := hQ_symm (N u) v
    rw [h1, hv]
  have hcs : -(‖Q (N u)‖ * ‖v‖) ≤ (⟪Q (N u), v⟫_ℂ).re := by
    have h1 : |(⟪Q (N u), v⟫_ℂ).re| ≤ ‖⟪Q (N u), v⟫_ℂ‖ := Complex.abs_re_le_norm _
    have h2 : ‖⟪Q (N u), v⟫_ℂ‖ ≤ ‖Q (N u)‖ * ‖v‖ := norm_inner_le_norm _ _
    exact (abs_le.mp (le_trans h1 h2)).1
  have hsq :
      α * (‖v‖ - α⁻¹ * ‖Q (N u)‖) ^ 2 =
        α * ‖v‖ ^ 2 - 2 * (‖Q (N u)‖ * ‖v‖) + α⁻¹ * ‖Q (N u)‖ ^ 2 := by
    have hα0 : α ≠ 0 := hα.ne'
    field_simp
    ring
  rw [hcross_Q]
  linarith

/-- Quantitative multi-cross-term variational parallel-sum Schur lower bound with explicit
`θ₁ + θ₂ + θ₃ = 1` split (`P ∘L G ∘L Q = P ∘L M ∘L Q + P ∘L N₁ ∘L Q + P ∘L N₂ ∘L Q`):
models the Round-8 three-way cross-term decomposition (`B_pr + B_KR + B_pole`) where the
parallel-sum PSD shift `M` absorbs the `θ₁` share and the auxiliary self-adjoint operators
`N₁, N₂` absorb the `θ₂, θ₃` shares of the complement coercivity `δ * ‖Q y‖^2`. -/
theorem parallel_sum_multi_cross_lower_bound (V : Submodule ℂ H) [V.HasOrthogonalProjection]
    (G M N₁ N₂ T : H →L[ℂ] H)
    (hG : IsSelfAdjoint G) (hM_sa : IsSelfAdjoint M)
    (hN₁_sa : IsSelfAdjoint N₁) (hN₂_sa : IsSelfAdjoint N₂)
    {δ θ₁ θ₂ θ₃ c : ℝ}
    (hδ : 0 < δ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hθ₃ : 0 < θ₃)
    (hθ_sum : θ₁ + θ₂ + θ₃ = 1)
    (hQ : ∀ y : H,
      δ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection) y‖ ^ 2 +
        (⟪M ((ContinuousLinearMap.id ℂ H - V.starProjection) y),
           (ContinuousLinearMap.id ℂ H - V.starProjection) y⟫_ℂ).re ≤
      (⟪G ((ContinuousLinearMap.id ℂ H - V.starProjection) y),
         (ContinuousLinearMap.id ℂ H - V.starProjection) y⟫_ℂ).re)
    (hcross :
      V.starProjection.comp (G.comp (ContinuousLinearMap.id ℂ H - V.starProjection)) =
      V.starProjection.comp (M.comp (ContinuousLinearMap.id ℂ H - V.starProjection)) +
      V.starProjection.comp (N₁.comp (ContinuousLinearMap.id ℂ H - V.starProjection)) +
      V.starProjection.comp (N₂.comp (ContinuousLinearMap.id ℂ H - V.starProjection)))
    (hP : ∀ x : H,
      c * ‖V.starProjection x‖ ^ 2 ≤
        (⟪G (V.starProjection x), V.starProjection x⟫_ℂ).re -
          (θ₁ * δ)⁻¹ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection)
            (M (V.starProjection x - V.starProjection (T (V.starProjection x))))‖ ^ 2 -
          (⟪M (V.starProjection (T (V.starProjection x))),
             V.starProjection (T (V.starProjection x))⟫_ℂ).re -
          (θ₂ * δ)⁻¹ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection)
            (N₁ (V.starProjection x))‖ ^ 2 -
          (θ₃ * δ)⁻¹ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection)
            (N₂ (V.starProjection x))‖ ^ 2)
    (z : H) :
    let P := V.starProjection
    let Q := ContinuousLinearMap.id ℂ H - P
    let w := P (T (P z))
    c * ‖P z‖ ^ 2 +
      (θ₁ * δ) * (‖Q z‖ - (θ₁ * δ)⁻¹ * ‖Q (M (P z - w))‖) ^ 2 +
      (⟪M (Q z + w), Q z + w⟫_ℂ).re +
      (θ₂ * δ) * (‖Q z‖ - (θ₂ * δ)⁻¹ * ‖Q (N₁ (P z))‖) ^ 2 +
      (θ₃ * δ) * (‖Q z‖ - (θ₃ * δ)⁻¹ * ‖Q (N₂ (P z))‖) ^ 2 ≤
      (⟪G z, z⟫_ℂ).re := by
  intro P Q w
  set u : H := P z
  set v : H := Q z
  have hz : u + v = z := (inner_orthogonal_decomp V z).2
  have hPu : P u = u :=
    congrArg (fun f : H →L[ℂ] H => f z) V.isIdempotentElem_starProjection.eq
  have hQv : Q v = v :=
    congrArg (fun f : H →L[ℂ] H => f z) (compl_isSelfAdjoint V).2
  have hG_symm := hG.isSymmetric
  have hG_cross_symm : (⟪G v, u⟫_ℂ).re = (⟪G u, v⟫_ℂ).re := by
    have h1 : ⟪G v, u⟫_ℂ = ⟪v, G u⟫_ℂ := hG_symm v u
    rw [h1]
    have hconj := congrArg Complex.re (inner_conj_symm (G u) v)
    rw [Complex.conj_re] at hconj
    exact hconj
  have hcross_uv : ⟪G u, v⟫_ℂ = ⟪M u, v⟫_ℂ + ⟪N₁ u, v⟫_ℂ + ⟪N₂ u, v⟫_ℂ := by
    calc
      ⟪G u, v⟫_ℂ = ⟪u, G v⟫_ℂ := hG_symm u v
      _ = ⟪P u, G v⟫_ℂ := by rw [hPu]
      _ = ⟪u, P (G v)⟫_ℂ := V.starProjection_isSymmetric u (G v)
      _ = ⟪u, (P.comp (G.comp Q)) z⟫_ℂ := rfl
      _ = ⟪u, (P.comp (M.comp Q) + P.comp (N₁.comp Q) + P.comp (N₂.comp Q)) z⟫_ℂ := by
            rw [hcross]
      _ = ⟪u, P (M v) + P (N₁ v) + P (N₂ v)⟫_ℂ := rfl
      _ = ⟪u, P (M v)⟫_ℂ + ⟪u, P (N₁ v)⟫_ℂ + ⟪u, P (N₂ v)⟫_ℂ := by
            rw [inner_add_right, inner_add_right]
      _ = ⟪P u, M v⟫_ℂ + ⟪P u, N₁ v⟫_ℂ + ⟪P u, N₂ v⟫_ℂ := by
            have h1 : ⟪u, P (M v)⟫_ℂ = ⟪P u, M v⟫_ℂ := (V.starProjection_isSymmetric u (M v)).symm
            have h2 : ⟪u, P (N₁ v)⟫_ℂ = ⟪P u, N₁ v⟫_ℂ := (V.starProjection_isSymmetric u (N₁ v)).symm
            have h3 : ⟪u, P (N₂ v)⟫_ℂ = ⟪P u, N₂ v⟫_ℂ := (V.starProjection_isSymmetric u (N₂ v)).symm
            rw [h1, h2, h3]
      _ = ⟪u, M v⟫_ℂ + ⟪u, N₁ v⟫_ℂ + ⟪u, N₂ v⟫_ℂ := by rw [hPu]
      _ = ⟪M u, v⟫_ℂ + ⟪N₁ u, v⟫_ℂ + ⟪N₂ u, v⟫_ℂ := by
            have h1 : ⟪u, M v⟫_ℂ = ⟪M u, v⟫_ℂ := (hM_sa.isSymmetric u v).symm
            have h2 : ⟪u, N₁ v⟫_ℂ = ⟪N₁ u, v⟫_ℂ := (hN₁_sa.isSymmetric u v).symm
            have h3 : ⟪u, N₂ v⟫_ℂ = ⟪N₂ u, v⟫_ℂ := (hN₂_sa.isSymmetric u v).symm
            rw [h1, h2, h3]
  have hexpand : (⟪G z, z⟫_ℂ).re =
      (⟪G u, u⟫_ℂ).re +
        2 * (⟪M u, v⟫_ℂ).re + 2 * (⟪N₁ u, v⟫_ℂ).re + 2 * (⟪N₂ u, v⟫_ℂ).re +
        (⟪G v, v⟫_ℂ).re := by
    conv_lhs => rw [← hz]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right]
    simp only [Complex.add_re]
    rw [hG_cross_symm, hcross_uv]
    simp only [Complex.add_re]
    ring
  have hδ₁ : 0 < θ₁ * δ := mul_pos hθ₁ hδ
  have hδ₂ : 0 < θ₂ * δ := mul_pos hθ₂ hδ
  have hδ₃ : 0 < θ₃ * δ := mul_pos hθ₃ hδ
  have hcore := parallel_sum_psd_shift_core V M hM_sa hδ₁ u v w hQv
  have hN₁_bound := single_cross_term_bound V N₁ hδ₂ u v hQv
  have hN₂_bound := single_cross_term_bound V N₂ hδ₃ u v hQv
  have hδ_split :
      δ * ‖v‖ ^ 2 = (θ₁ * δ) * ‖v‖ ^ 2 + (θ₂ * δ) * ‖v‖ ^ 2 + (θ₃ * δ) * ‖v‖ ^ 2 := by
    calc
      δ * ‖v‖ ^ 2 = (θ₁ + θ₂ + θ₃) * δ * ‖v‖ ^ 2 := by rw [hθ_sum, one_mul]
      _ = (θ₁ * δ) * ‖v‖ ^ 2 + (θ₂ * δ) * ‖v‖ ^ 2 + (θ₃ * δ) * ‖v‖ ^ 2 := by ring
  have hv_coerc : δ * ‖v‖ ^ 2 + (⟪M v, v⟫_ℂ).re ≤ (⟪G v, v⟫_ℂ).re := hQ z
  have hu_schur : c * ‖u‖ ^ 2 ≤
      (⟪G u, u⟫_ℂ).re - (θ₁ * δ)⁻¹ * ‖Q (M (u - w))‖ ^ 2 - (⟪M w, w⟫_ℂ).re -
        (θ₂ * δ)⁻¹ * ‖Q (N₁ u)‖ ^ 2 - (θ₃ * δ)⁻¹ * ‖Q (N₂ u)‖ ^ 2 := hP z
  linarith

/-- Multi-cross-term variational parallel-sum Schur nonnegativity theorem (`θ₁ + θ₂ + θ₃ = 1`):
under `Q G Q ≥ δ Q + Q M Q`, `M ≥ 0`, `P G Q = P M Q + P N₁ Q + P N₂ Q`, and finite-block lower
bound `c ≥ 0`, `0 ≤ (⟪G z, z⟫_ℂ).re` holds for every `z : H`. -/
theorem parallel_sum_multi_cross_nonneg (V : Submodule ℂ H) [V.HasOrthogonalProjection]
    (G M N₁ N₂ T : H →L[ℂ] H)
    (hG : IsSelfAdjoint G) (hM_sa : IsSelfAdjoint M)
    (hN₁_sa : IsSelfAdjoint N₁) (hN₂_sa : IsSelfAdjoint N₂)
    (hM_pos : ∀ z : H, 0 ≤ (⟪M z, z⟫_ℂ).re)
    {δ θ₁ θ₂ θ₃ c : ℝ}
    (hδ : 0 < δ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hθ₃ : 0 < θ₃)
    (hθ_sum : θ₁ + θ₂ + θ₃ = 1) (hc : 0 ≤ c)
    (hQ : ∀ y : H,
      δ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection) y‖ ^ 2 +
        (⟪M ((ContinuousLinearMap.id ℂ H - V.starProjection) y),
           (ContinuousLinearMap.id ℂ H - V.starProjection) y⟫_ℂ).re ≤
      (⟪G ((ContinuousLinearMap.id ℂ H - V.starProjection) y),
         (ContinuousLinearMap.id ℂ H - V.starProjection) y⟫_ℂ).re)
    (hcross :
      V.starProjection.comp (G.comp (ContinuousLinearMap.id ℂ H - V.starProjection)) =
      V.starProjection.comp (M.comp (ContinuousLinearMap.id ℂ H - V.starProjection)) +
      V.starProjection.comp (N₁.comp (ContinuousLinearMap.id ℂ H - V.starProjection)) +
      V.starProjection.comp (N₂.comp (ContinuousLinearMap.id ℂ H - V.starProjection)))
    (hP : ∀ x : H,
      c * ‖V.starProjection x‖ ^ 2 ≤
        (⟪G (V.starProjection x), V.starProjection x⟫_ℂ).re -
          (θ₁ * δ)⁻¹ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection)
            (M (V.starProjection x - V.starProjection (T (V.starProjection x))))‖ ^ 2 -
          (⟪M (V.starProjection (T (V.starProjection x))),
             V.starProjection (T (V.starProjection x))⟫_ℂ).re -
          (θ₂ * δ)⁻¹ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection)
            (N₁ (V.starProjection x))‖ ^ 2 -
          (θ₃ * δ)⁻¹ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection)
            (N₂ (V.starProjection x))‖ ^ 2) :
    ∀ z : H, 0 ≤ (⟪G z, z⟫_ℂ).re := by
  intro z
  have hlb := parallel_sum_multi_cross_lower_bound V G M N₁ N₂ T
    hG hM_sa hN₁_sa hN₂_sa hδ hθ₁ hθ₂ hθ₃ hθ_sum hQ hcross hP z
  set P := V.starProjection
  set Q := ContinuousLinearMap.id ℂ H - P
  set w := P (T (P z))
  have h1 : 0 ≤ c * ‖P z‖ ^ 2 := by positivity
  have h2 : 0 ≤ (θ₁ * δ) * (‖Q z‖ - (θ₁ * δ)⁻¹ * ‖Q (M (P z - w))‖) ^ 2 := by positivity
  have h3 : 0 ≤ (⟪M (Q z + w), Q z + w⟫_ℂ).re := hM_pos (Q z + w)
  have h4 : 0 ≤ (θ₂ * δ) * (‖Q z‖ - (θ₂ * δ)⁻¹ * ‖Q (N₁ (P z))‖) ^ 2 := by positivity
  have h5 : 0 ≤ (θ₃ * δ) * (‖Q z‖ - (θ₃ * δ)⁻¹ * ‖Q (N₂ (P z))‖) ^ 2 := by positivity
  linarith

/-- Multi-cross-term variational parallel-sum Schur strict positivity theorem (`θ₁ + θ₂ + θ₃ = 1`):
under the same hypotheses with `0 < c`, every nonzero `z : H` satisfies `0 < (⟪G z, z⟫_ℂ).re`. -/
theorem parallel_sum_multi_cross_strict_pos (V : Submodule ℂ H) [V.HasOrthogonalProjection]
    (G M N₁ N₂ T : H →L[ℂ] H)
    (hG : IsSelfAdjoint G) (hM_sa : IsSelfAdjoint M)
    (hN₁_sa : IsSelfAdjoint N₁) (hN₂_sa : IsSelfAdjoint N₂)
    (hM_pos : ∀ z : H, 0 ≤ (⟪M z, z⟫_ℂ).re)
    {δ θ₁ θ₂ θ₃ c : ℝ}
    (hδ : 0 < δ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hθ₃ : 0 < θ₃)
    (hθ_sum : θ₁ + θ₂ + θ₃ = 1) (hc : 0 < c)
    (hQ : ∀ y : H,
      δ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection) y‖ ^ 2 +
        (⟪M ((ContinuousLinearMap.id ℂ H - V.starProjection) y),
           (ContinuousLinearMap.id ℂ H - V.starProjection) y⟫_ℂ).re ≤
      (⟪G ((ContinuousLinearMap.id ℂ H - V.starProjection) y),
         (ContinuousLinearMap.id ℂ H - V.starProjection) y⟫_ℂ).re)
    (hcross :
      V.starProjection.comp (G.comp (ContinuousLinearMap.id ℂ H - V.starProjection)) =
      V.starProjection.comp (M.comp (ContinuousLinearMap.id ℂ H - V.starProjection)) +
      V.starProjection.comp (N₁.comp (ContinuousLinearMap.id ℂ H - V.starProjection)) +
      V.starProjection.comp (N₂.comp (ContinuousLinearMap.id ℂ H - V.starProjection)))
    (hP : ∀ x : H,
      c * ‖V.starProjection x‖ ^ 2 ≤
        (⟪G (V.starProjection x), V.starProjection x⟫_ℂ).re -
          (θ₁ * δ)⁻¹ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection)
            (M (V.starProjection x - V.starProjection (T (V.starProjection x))))‖ ^ 2 -
          (⟪M (V.starProjection (T (V.starProjection x))),
             V.starProjection (T (V.starProjection x))⟫_ℂ).re -
          (θ₂ * δ)⁻¹ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection)
            (N₁ (V.starProjection x))‖ ^ 2 -
          (θ₃ * δ)⁻¹ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection)
            (N₂ (V.starProjection x))‖ ^ 2) :
    ∀ z : H, z ≠ 0 → 0 < (⟪G z, z⟫_ℂ).re := by
  intro z hz
  have hlb := parallel_sum_multi_cross_lower_bound V G M N₁ N₂ T
    hG hM_sa hN₁_sa hN₂_sa hδ hθ₁ hθ₂ hθ₃ hθ_sum hQ hcross hP z
  by_contra hle
  push Not at hle
  set P := V.starProjection
  set Q := ContinuousLinearMap.id ℂ H - P
  set w := P (T (P z))
  have hδ₁ : 0 < θ₁ * δ := mul_pos hθ₁ hδ
  have h1 : 0 ≤ c * ‖P z‖ ^ 2 := by positivity
  have h2 : 0 ≤ (θ₁ * δ) * (‖Q z‖ - (θ₁ * δ)⁻¹ * ‖Q (M (P z - w))‖) ^ 2 := by positivity
  have h3 : 0 ≤ (⟪M (Q z + w), Q z + w⟫_ℂ).re := hM_pos (Q z + w)
  have h4 : 0 ≤ (θ₂ * δ) * (‖Q z‖ - (θ₂ * δ)⁻¹ * ‖Q (N₁ (P z))‖) ^ 2 := by positivity
  have h5 : 0 ≤ (θ₃ * δ) * (‖Q z‖ - (θ₃ * δ)⁻¹ * ‖Q (N₂ (P z))‖) ^ 2 := by positivity
  have hterm1 : c * ‖P z‖ ^ 2 = 0 := by linarith
  have hterm2 : (θ₁ * δ) * (‖Q z‖ - (θ₁ * δ)⁻¹ * ‖Q (M (P z - w))‖) ^ 2 = 0 := by linarith
  have hPz_norm : ‖P z‖ = 0 := by
    have hsq0 : ‖P z‖ ^ 2 = 0 := (mul_eq_zero.mp hterm1).resolve_left hc.ne'
    exact sq_eq_zero_iff.mp hsq0
  have hPz : P z = 0 := norm_eq_zero.mp hPz_norm
  have hw0 : w = 0 := by
    dsimp [w]
    rw [hPz, map_zero, map_zero]
  have hQM0 : ‖Q (M (P z - w))‖ = 0 := by
    rw [hPz, hw0, sub_self, map_zero, map_zero, norm_zero]
  have hQz_norm : ‖Q z‖ = 0 := by
    rw [hQM0, mul_zero, sub_zero] at hterm2
    have hsq0 : ‖Q z‖ ^ 2 = 0 := (mul_eq_zero.mp hterm2).resolve_left hδ₁.ne'
    exact sq_eq_zero_iff.mp hsq0
  have hQz : Q z = 0 := norm_eq_zero.mp hQz_norm
  have hz0 : z = 0 := by
    have hdecomp := (inner_orthogonal_decomp V z).2
    rw [hPz, hQz, add_zero] at hdecomp
    exact hdecomp.symm
  exact hz hz0

/-- General finite-sum multi-cross-term variational parallel-sum Schur lower bound:
for any finite index set `s : Finset ι`, auxiliary self-adjoint operators `N : ι → (H →L[ℂ] H)`,
and positive weights `θ₀ > 0`, `θ j > 0` satisfying `θ₀ + ∑ j ∈ s, θ j = 1`, with
`P ∘L G ∘L Q = P ∘L M ∘L Q + ∑ j ∈ s, P ∘L (N j) ∘L Q`. -/
theorem parallel_sum_finset_cross_lower_bound {ι : Type*} (s : Finset ι)
    (V : Submodule ℂ H) [V.HasOrthogonalProjection]
    (G M T : H →L[ℂ] H) (N : ι → H →L[ℂ] H)
    (hG : IsSelfAdjoint G) (hM_sa : IsSelfAdjoint M)
    (hN_sa : ∀ j ∈ s, IsSelfAdjoint (N j))
    {δ θ₀ c : ℝ} (θ : ι → ℝ)
    (hδ : 0 < δ) (hθ₀ : 0 < θ₀) (hθ : ∀ j ∈ s, 0 < θ j)
    (hθ_sum : θ₀ + ∑ j ∈ s, θ j = 1)
    (hQ : ∀ y : H,
      δ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection) y‖ ^ 2 +
        (⟪M ((ContinuousLinearMap.id ℂ H - V.starProjection) y),
           (ContinuousLinearMap.id ℂ H - V.starProjection) y⟫_ℂ).re ≤
      (⟪G ((ContinuousLinearMap.id ℂ H - V.starProjection) y),
         (ContinuousLinearMap.id ℂ H - V.starProjection) y⟫_ℂ).re)
    (hcross :
      V.starProjection.comp (G.comp (ContinuousLinearMap.id ℂ H - V.starProjection)) =
      V.starProjection.comp (M.comp (ContinuousLinearMap.id ℂ H - V.starProjection)) +
        ∑ j ∈ s, V.starProjection.comp ((N j).comp (ContinuousLinearMap.id ℂ H - V.starProjection)))
    (hP : ∀ x : H,
      c * ‖V.starProjection x‖ ^ 2 ≤
        (⟪G (V.starProjection x), V.starProjection x⟫_ℂ).re -
          (θ₀ * δ)⁻¹ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection)
            (M (V.starProjection x - V.starProjection (T (V.starProjection x))))‖ ^ 2 -
          (⟪M (V.starProjection (T (V.starProjection x))),
             V.starProjection (T (V.starProjection x))⟫_ℂ).re -
          ∑ j ∈ s, (θ j * δ)⁻¹ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection)
            (N j (V.starProjection x))‖ ^ 2)
    (z : H) :
    let P := V.starProjection
    let Q := ContinuousLinearMap.id ℂ H - P
    let w := P (T (P z))
    c * ‖P z‖ ^ 2 +
      (θ₀ * δ) * (‖Q z‖ - (θ₀ * δ)⁻¹ * ‖Q (M (P z - w))‖) ^ 2 +
      (⟪M (Q z + w), Q z + w⟫_ℂ).re +
      ∑ j ∈ s, (θ j * δ) * (‖Q z‖ - (θ j * δ)⁻¹ * ‖Q (N j (P z))‖) ^ 2 ≤
      (⟪G z, z⟫_ℂ).re := by
  intro P Q w
  set u : H := P z
  set v : H := Q z
  have hz : u + v = z := (inner_orthogonal_decomp V z).2
  have hPu : P u = u :=
    congrArg (fun f : H →L[ℂ] H => f z) V.isIdempotentElem_starProjection.eq
  have hQv : Q v = v :=
    congrArg (fun f : H →L[ℂ] H => f z) (compl_isSelfAdjoint V).2
  have hG_symm := hG.isSymmetric
  have hG_cross_symm : (⟪G v, u⟫_ℂ).re = (⟪G u, v⟫_ℂ).re := by
    have h1 : ⟪G v, u⟫_ℂ = ⟪v, G u⟫_ℂ := hG_symm v u
    rw [h1]
    have hconj := congrArg Complex.re (inner_conj_symm (G u) v)
    rw [Complex.conj_re] at hconj
    exact hconj
  have hcross_uv : ⟪G u, v⟫_ℂ = ⟪M u, v⟫_ℂ + ∑ j ∈ s, ⟪N j u, v⟫_ℂ := by
    have hsum_apply :
        (∑ j ∈ s, P.comp ((N j).comp Q)) z = ∑ j ∈ s, P (N j v) := by
      simp [v]
    calc
      ⟪G u, v⟫_ℂ = ⟪u, G v⟫_ℂ := hG_symm u v
      _ = ⟪P u, G v⟫_ℂ := by rw [hPu]
      _ = ⟪u, P (G v)⟫_ℂ := V.starProjection_isSymmetric u (G v)
      _ = ⟪u, (P.comp (G.comp Q)) z⟫_ℂ := rfl
      _ = ⟪u, (P.comp (M.comp Q) + ∑ j ∈ s, P.comp ((N j).comp Q)) z⟫_ℂ := by rw [hcross]
      _ = ⟪u, P (M v) + ∑ j ∈ s, P (N j v)⟫_ℂ := by
            rw [add_apply, hsum_apply]; rfl
      _ = ⟪u, P (M v)⟫_ℂ + ∑ j ∈ s, ⟪u, P (N j v)⟫_ℂ := by
            rw [inner_add_right, inner_sum]
      _ = ⟪P u, M v⟫_ℂ + ∑ j ∈ s, ⟪P u, N j v⟫_ℂ := by
            have h1 : ⟪u, P (M v)⟫_ℂ = ⟪P u, M v⟫_ℂ := (V.starProjection_isSymmetric u (M v)).symm
            rw [h1]
            congr 1
            refine Finset.sum_congr rfl fun j _ => (V.starProjection_isSymmetric u (N j v)).symm
      _ = ⟪u, M v⟫_ℂ + ∑ j ∈ s, ⟪u, N j v⟫_ℂ := by rw [hPu]
      _ = ⟪M u, v⟫_ℂ + ∑ j ∈ s, ⟪N j u, v⟫_ℂ := by
            have h1 : ⟪u, M v⟫_ℂ = ⟪M u, v⟫_ℂ := (hM_sa.isSymmetric u v).symm
            rw [h1]
            congr 1
            refine Finset.sum_congr rfl fun j hj => ((hN_sa j hj).isSymmetric u v).symm
  have hexpand : (⟪G z, z⟫_ℂ).re =
      (⟪G u, u⟫_ℂ).re +
        2 * (⟪M u, v⟫_ℂ).re + (∑ j ∈ s, 2 * (⟪N j u, v⟫_ℂ).re) +
        (⟪G v, v⟫_ℂ).re := by
    conv_lhs => rw [← hz]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right]
    simp only [Complex.add_re]
    rw [hG_cross_symm, hcross_uv, Complex.add_re, Complex.re_sum, ← Finset.mul_sum]
    ring
  have hδ₀ : 0 < θ₀ * δ := mul_pos hθ₀ hδ
  have hcore := parallel_sum_psd_shift_core V M hM_sa hδ₀ u v w hQv
  have hN_sum_bound :
      ∑ j ∈ s, (θ j * δ) * (‖v‖ - (θ j * δ)⁻¹ * ‖Q (N j u)‖) ^ 2 ≤
        (∑ j ∈ s, 2 * (⟪N j u, v⟫_ℂ).re) +
        (∑ j ∈ s, (θ j * δ) * ‖v‖ ^ 2) +
        (∑ j ∈ s, (θ j * δ)⁻¹ * ‖Q (N j u)‖ ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    exact single_cross_term_bound V (N j) (mul_pos (hθ j hj) hδ) u v hQv
  have hδ_split :
      δ * ‖v‖ ^ 2 = (θ₀ * δ) * ‖v‖ ^ 2 + ∑ j ∈ s, (θ j * δ) * ‖v‖ ^ 2 := by
    calc
      δ * ‖v‖ ^ 2 = (θ₀ + ∑ j ∈ s, θ j) * (δ * ‖v‖ ^ 2) := by rw [hθ_sum, one_mul]
      _ = θ₀ * (δ * ‖v‖ ^ 2) + (∑ j ∈ s, θ j) * (δ * ‖v‖ ^ 2) := by ring
      _ = (θ₀ * δ) * ‖v‖ ^ 2 + ∑ j ∈ s, (θ j * δ) * ‖v‖ ^ 2 := by
            rw [Finset.sum_mul]
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun j _ => by ring
  have hv_coerc : δ * ‖v‖ ^ 2 + (⟪M v, v⟫_ℂ).re ≤ (⟪G v, v⟫_ℂ).re := hQ z
  have hu_schur : c * ‖u‖ ^ 2 ≤
      (⟪G u, u⟫_ℂ).re - (θ₀ * δ)⁻¹ * ‖Q (M (u - w))‖ ^ 2 - (⟪M w, w⟫_ℂ).re -
        ∑ j ∈ s, (θ j * δ)⁻¹ * ‖Q (N j u)‖ ^ 2 := hP z
  linarith

/-- General finite-sum multi-cross-term variational parallel-sum Schur nonnegativity theorem. -/
theorem parallel_sum_finset_cross_nonneg {ι : Type*} (s : Finset ι)
    (V : Submodule ℂ H) [V.HasOrthogonalProjection]
    (G M T : H →L[ℂ] H) (N : ι → H →L[ℂ] H)
    (hG : IsSelfAdjoint G) (hM_sa : IsSelfAdjoint M)
    (hN_sa : ∀ j ∈ s, IsSelfAdjoint (N j))
    (hM_pos : ∀ z : H, 0 ≤ (⟪M z, z⟫_ℂ).re)
    {δ θ₀ c : ℝ} (θ : ι → ℝ)
    (hδ : 0 < δ) (hθ₀ : 0 < θ₀) (hθ : ∀ j ∈ s, 0 < θ j)
    (hθ_sum : θ₀ + ∑ j ∈ s, θ j = 1) (hc : 0 ≤ c)
    (hQ : ∀ y : H,
      δ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection) y‖ ^ 2 +
        (⟪M ((ContinuousLinearMap.id ℂ H - V.starProjection) y),
           (ContinuousLinearMap.id ℂ H - V.starProjection) y⟫_ℂ).re ≤
      (⟪G ((ContinuousLinearMap.id ℂ H - V.starProjection) y),
         (ContinuousLinearMap.id ℂ H - V.starProjection) y⟫_ℂ).re)
    (hcross :
      V.starProjection.comp (G.comp (ContinuousLinearMap.id ℂ H - V.starProjection)) =
      V.starProjection.comp (M.comp (ContinuousLinearMap.id ℂ H - V.starProjection)) +
        ∑ j ∈ s, V.starProjection.comp ((N j).comp (ContinuousLinearMap.id ℂ H - V.starProjection)))
    (hP : ∀ x : H,
      c * ‖V.starProjection x‖ ^ 2 ≤
        (⟪G (V.starProjection x), V.starProjection x⟫_ℂ).re -
          (θ₀ * δ)⁻¹ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection)
            (M (V.starProjection x - V.starProjection (T (V.starProjection x))))‖ ^ 2 -
          (⟪M (V.starProjection (T (V.starProjection x))),
             V.starProjection (T (V.starProjection x))⟫_ℂ).re -
          ∑ j ∈ s, (θ j * δ)⁻¹ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection)
            (N j (V.starProjection x))‖ ^ 2) :
    ∀ z : H, 0 ≤ (⟪G z, z⟫_ℂ).re := by
  intro z
  have hlb := parallel_sum_finset_cross_lower_bound s V G M T N
    hG hM_sa hN_sa θ hδ hθ₀ hθ hθ_sum hQ hcross hP z
  set P := V.starProjection
  set Q := ContinuousLinearMap.id ℂ H - P
  set w := P (T (P z))
  have h1 : 0 ≤ c * ‖P z‖ ^ 2 := by positivity
  have h2 : 0 ≤ (θ₀ * δ) * (‖Q z‖ - (θ₀ * δ)⁻¹ * ‖Q (M (P z - w))‖) ^ 2 := by positivity
  have h3 : 0 ≤ (⟪M (Q z + w), Q z + w⟫_ℂ).re := hM_pos (Q z + w)
  have h4 : 0 ≤ ∑ j ∈ s, (θ j * δ) * (‖Q z‖ - (θ j * δ)⁻¹ * ‖Q (N j (P z))‖) ^ 2 := by
    refine Finset.sum_nonneg fun j hj => ?_
    have hθj : 0 < θ j := hθ j hj
    positivity
  linarith

/-- General finite-sum multi-cross-term variational parallel-sum Schur strict positivity theorem. -/
theorem parallel_sum_finset_cross_strict_pos {ι : Type*} (s : Finset ι)
    (V : Submodule ℂ H) [V.HasOrthogonalProjection]
    (G M T : H →L[ℂ] H) (N : ι → H →L[ℂ] H)
    (hG : IsSelfAdjoint G) (hM_sa : IsSelfAdjoint M)
    (hN_sa : ∀ j ∈ s, IsSelfAdjoint (N j))
    (hM_pos : ∀ z : H, 0 ≤ (⟪M z, z⟫_ℂ).re)
    {δ θ₀ c : ℝ} (θ : ι → ℝ)
    (hδ : 0 < δ) (hθ₀ : 0 < θ₀) (hθ : ∀ j ∈ s, 0 < θ j)
    (hθ_sum : θ₀ + ∑ j ∈ s, θ j = 1) (hc : 0 < c)
    (hQ : ∀ y : H,
      δ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection) y‖ ^ 2 +
        (⟪M ((ContinuousLinearMap.id ℂ H - V.starProjection) y),
           (ContinuousLinearMap.id ℂ H - V.starProjection) y⟫_ℂ).re ≤
      (⟪G ((ContinuousLinearMap.id ℂ H - V.starProjection) y),
         (ContinuousLinearMap.id ℂ H - V.starProjection) y⟫_ℂ).re)
    (hcross :
      V.starProjection.comp (G.comp (ContinuousLinearMap.id ℂ H - V.starProjection)) =
      V.starProjection.comp (M.comp (ContinuousLinearMap.id ℂ H - V.starProjection)) +
        ∑ j ∈ s, V.starProjection.comp ((N j).comp (ContinuousLinearMap.id ℂ H - V.starProjection)))
    (hP : ∀ x : H,
      c * ‖V.starProjection x‖ ^ 2 ≤
        (⟪G (V.starProjection x), V.starProjection x⟫_ℂ).re -
          (θ₀ * δ)⁻¹ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection)
            (M (V.starProjection x - V.starProjection (T (V.starProjection x))))‖ ^ 2 -
          (⟪M (V.starProjection (T (V.starProjection x))),
             V.starProjection (T (V.starProjection x))⟫_ℂ).re -
          ∑ j ∈ s, (θ j * δ)⁻¹ * ‖(ContinuousLinearMap.id ℂ H - V.starProjection)
            (N j (V.starProjection x))‖ ^ 2) :
    ∀ z : H, z ≠ 0 → 0 < (⟪G z, z⟫_ℂ).re := by
  intro z hz
  have hlb := parallel_sum_finset_cross_lower_bound s V G M T N
    hG hM_sa hN_sa θ hδ hθ₀ hθ hθ_sum hQ hcross hP z
  by_contra hle
  push Not at hle
  set P := V.starProjection
  set Q := ContinuousLinearMap.id ℂ H - P
  set w := P (T (P z))
  have hδ₀ : 0 < θ₀ * δ := mul_pos hθ₀ hδ
  have h1 : 0 ≤ c * ‖P z‖ ^ 2 := by positivity
  have h2 : 0 ≤ (θ₀ * δ) * (‖Q z‖ - (θ₀ * δ)⁻¹ * ‖Q (M (P z - w))‖) ^ 2 := by positivity
  have h3 : 0 ≤ (⟪M (Q z + w), Q z + w⟫_ℂ).re := hM_pos (Q z + w)
  have h4 : 0 ≤ ∑ j ∈ s, (θ j * δ) * (‖Q z‖ - (θ j * δ)⁻¹ * ‖Q (N j (P z))‖) ^ 2 := by
    refine Finset.sum_nonneg fun j hj => ?_
    have hθj : 0 < θ j := hθ j hj
    positivity
  have hterm1 : c * ‖P z‖ ^ 2 = 0 := by linarith
  have hterm2 : (θ₀ * δ) * (‖Q z‖ - (θ₀ * δ)⁻¹ * ‖Q (M (P z - w))‖) ^ 2 = 0 := by linarith
  have hPz_norm : ‖P z‖ = 0 := by
    have hsq0 : ‖P z‖ ^ 2 = 0 := (mul_eq_zero.mp hterm1).resolve_left hc.ne'
    exact sq_eq_zero_iff.mp hsq0
  have hPz : P z = 0 := norm_eq_zero.mp hPz_norm
  have hw0 : w = 0 := by
    dsimp [w]
    rw [hPz, map_zero, map_zero]
  have hQM0 : ‖Q (M (P z - w))‖ = 0 := by
    rw [hPz, hw0, sub_self, map_zero, map_zero, norm_zero]
  have hQz_norm : ‖Q z‖ = 0 := by
    rw [hQM0, mul_zero, sub_zero] at hterm2
    have hsq0 : ‖Q z‖ ^ 2 = 0 := (mul_eq_zero.mp hterm2).resolve_left hδ₀.ne'
    exact sq_eq_zero_iff.mp hsq0
  have hQz : Q z = 0 := norm_eq_zero.mp hQz_norm
  have hz0 : z = 0 := by
    have hdecomp := (inner_orthogonal_decomp V z).2
    rw [hPz, hQz, add_zero] at hdecomp
    exact hdecomp.symm
  exact hz hz0

end MultiCrossParallelSumSchur

section ContinuumWeightedSchurTest

open MeasureTheory

/-- Auxiliary integrability of the AM–GM dominating product function
`(x, y) ↦ K x y * ((q y / q x) * (f x) ^ 2)` on `μ.prod μ` under the continuum Schur-test
row-integral and `L²` hypotheses. -/
private lemma continuum_schur_dom_integrable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ]
    (K : α → α → ℝ) (hK_nonneg : ∀ x y, 0 ≤ K x y)
    (hK_meas : AEStronglyMeasurable (fun p : α × α => K p.1 p.2) (μ.prod μ))
    (q : α → ℝ) (hq : ∀ x, 0 < q x) (hq_meas : AEStronglyMeasurable q μ)
    {M : ℝ} (hrow_int : ∀ x, Integrable (fun y => K x y * q y) μ)
    (hrow : ∀ x, (∫ y, K x y * q y ∂μ) ≤ M * q x)
    (f : α → ℝ) (hf_meas : AEStronglyMeasurable f μ)
    (hf_sq : Integrable (fun x => (f x) ^ 2) μ) :
    Integrable (fun p : α × α => K p.1 p.2 * ((q p.2 / q p.1) * (f p.1) ^ 2)) (μ.prod μ) := by
  have hg₁_meas :
      AEStronglyMeasurable (fun p : α × α => K p.1 p.2 * ((q p.2 / q p.1) * (f p.1) ^ 2))
        (μ.prod μ) := by
    have hq_div : AEStronglyMeasurable (fun p : α × α => q p.2 / q p.1) (μ.prod μ) :=
      ((hq_meas.comp_snd).aemeasurable.div (hq_meas.comp_fst).aemeasurable).aestronglyMeasurable
    exact hK_meas.mul (hq_div.mul ((hf_meas.comp_fst).pow 2))
  rw [integrable_prod_iff hg₁_meas]
  refine ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩
  · have hrew :
        (fun y => K x y * ((q y / q x) * (f x) ^ 2)) =
          (fun y => ((f x) ^ 2 / q x) * (K x y * q y)) := by
      funext y; ring
    rw [hrew]
    exact (hrow_int x).const_mul ((f x) ^ 2 / q x)
  · refine (hf_sq.const_mul M).mono' hg₁_meas.norm.integral_prod_right'
      (Filter.Eventually.of_forall fun x => ?_)
    have hnonneg : ∀ y, 0 ≤ K x y * ((q y / q x) * (f x) ^ 2) := fun y => by
      have h1 : 0 ≤ K x y := hK_nonneg x y
      have h2 : 0 < q y := hq y
      have h3 : 0 < q x := hq x
      positivity
    have hnorm_eq :
        ∫ y, ‖K x y * ((q y / q x) * (f x) ^ 2)‖ ∂μ =
          ((f x) ^ 2 / q x) * ∫ y, K x y * q y ∂μ := by
      have hrew :
          (fun y => ‖K x y * ((q y / q x) * (f x) ^ 2)‖) =
            (fun y => ((f x) ^ 2 / q x) * (K x y * q y)) := by
        funext y
        rw [Real.norm_of_nonneg (hnonneg y)]
        ring
      rw [hrew, integral_const_mul]
    rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _), hnorm_eq]
    have hfac_nonneg : 0 ≤ (f x) ^ 2 / q x := div_nonneg (sq_nonneg _) (hq x).le
    calc
      ((f x) ^ 2 / q x) * ∫ y, K x y * q y ∂μ
          ≤ ((f x) ^ 2 / q x) * (M * q x) :=
            mul_le_mul_of_nonneg_left (hrow x) hfac_nonneg
      _ = M * (f x) ^ 2 := by
            have hqx : q x ≠ 0 := (hq x).ne'
            field_simp

/-- Product-measure integrability of `K x y * |f x| * |f y|` (and hence `K x y * f x * f y`)
under the continuum weighted Schur-test hypotheses. -/
theorem continuum_schur_test_integrable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ]
    (K : α → α → ℝ) (hK_nonneg : ∀ x y, 0 ≤ K x y) (hK_symm : ∀ x y, K x y = K y x)
    (hK_meas : AEStronglyMeasurable (fun p : α × α => K p.1 p.2) (μ.prod μ))
    (q : α → ℝ) (hq : ∀ x, 0 < q x) (hq_meas : AEStronglyMeasurable q μ)
    {M : ℝ} (hrow_int : ∀ x, Integrable (fun y => K x y * q y) μ)
    (hrow : ∀ x, (∫ y, K x y * q y ∂μ) ≤ M * q x)
    (f : α → ℝ) (hf_meas : AEStronglyMeasurable f μ)
    (hf_sq : Integrable (fun x => (f x) ^ 2) μ) :
    Integrable (fun p : α × α => K p.1 p.2 * |f p.1| * |f p.2|) (μ.prod μ) := by
  have hg₁_int :=
    continuum_schur_dom_integrable μ K hK_nonneg hK_meas q hq hq_meas hrow_int hrow f hf_meas hf_sq
  have hg₂_int :
      Integrable (fun p : α × α => K p.1 p.2 * ((q p.1 / q p.2) * (f p.2) ^ 2)) (μ.prod μ) := by
    have hrew :
        (fun p : α × α => K p.1 p.2 * ((q p.1 / q p.2) * (f p.2) ^ 2)) =
          (fun p : α × α => K p.swap.1 p.swap.2 * ((q p.swap.2 / q p.swap.1) * (f p.swap.1) ^ 2)) := by
      funext ⟨x, y⟩
      simp [hK_symm x y]
    rw [hrew]
    exact hg₁_int.swap
  have habs_meas :
      AEStronglyMeasurable (fun p : α × α => K p.1 p.2 * |f p.1| * |f p.2|) (μ.prod μ) :=
    (hK_meas.mul (hf_meas.comp_fst).norm).mul (hf_meas.comp_snd).norm
  refine ((hg₁_int.add hg₂_int).const_mul (1 / 2 : ℝ)).mono' habs_meas
    (Filter.Eventually.of_forall fun p => ?_)
  have hnonneg : 0 ≤ K p.1 p.2 * |f p.1| * |f p.2| := by
    have h1 : 0 ≤ K p.1 p.2 := hK_nonneg p.1 p.2
    positivity
  rw [Real.norm_of_nonneg hnonneg]
  dsimp only [Pi.add_apply]
  have hamgm := two_mul_le_weighted_sq (hq p.1) (hq p.2) |f p.1| |f p.2|
  rw [sq_abs, sq_abs] at hamgm
  have hmul := mul_le_mul_of_nonneg_left hamgm (hK_nonneg p.1 p.2)
  linarith

/-- **Continuum Measure-Space Integral-Kernel Weighted Schur-Test Theorem**:
for any `SigmaFinite` measure `μ` on `α`, symmetric nonnegative measurable integral kernel
`K : α → α → ℝ` against `μ.prod μ`, measurable positive weight `q : α → ℝ` with row-integral
bound `∫ y, K x y * q y ∂μ ≤ M * q x`, and measurable `f ∈ L²(μ)`,
`∫ x, (∫ y, K x y * |f x| * |f y| ∂μ) ∂μ ≤ M * ∫ x, (f x) ^ 2 ∂μ`.

Note: this theorem covers integral-kernel operators on `μ.prod μ`; for finite sums of
translation shifts `∑ i, w i * (T_{u_i} + T_{-u_i})` on `L²([-L, L])` (such as `H_pr`), see
`translation_shift_schur_test_le`, `abs_translation_shift_schur_test_le`, and
`abs_translation_shift_operator_le` below.

Proof via AM–GM (`2 |f x| |f y| ≤ (q y / q x) (f x)^2 + (q x / q y) (f y)^2`) and Fubini swap
(`MeasureTheory.integral_integral_swap`). -/
theorem continuum_schur_test_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ]
    (K : α → α → ℝ) (hK_nonneg : ∀ x y, 0 ≤ K x y) (hK_symm : ∀ x y, K x y = K y x)
    (hK_meas : AEStronglyMeasurable (fun p : α × α => K p.1 p.2) (μ.prod μ))
    (q : α → ℝ) (hq : ∀ x, 0 < q x) (hq_meas : AEStronglyMeasurable q μ)
    {M : ℝ} (hrow_int : ∀ x, Integrable (fun y => K x y * q y) μ)
    (hrow : ∀ x, (∫ y, K x y * q y ∂μ) ≤ M * q x)
    (f : α → ℝ) (hf_meas : AEStronglyMeasurable f μ)
    (hf_sq : Integrable (fun x => (f x) ^ 2) μ) :
    ∫ x, (∫ y, K x y * |f x| * |f y| ∂μ) ∂μ ≤ M * ∫ x, (f x) ^ 2 ∂μ := by
  have hg₁_int :=
    continuum_schur_dom_integrable μ K hK_nonneg hK_meas q hq hq_meas hrow_int hrow f hf_meas hf_sq
  have hg₂_int :
      Integrable (fun p : α × α => K p.1 p.2 * ((q p.1 / q p.2) * (f p.2) ^ 2)) (μ.prod μ) := by
    have hrew :
        (fun p : α × α => K p.1 p.2 * ((q p.1 / q p.2) * (f p.2) ^ 2)) =
          (fun p : α × α => K p.swap.1 p.swap.2 * ((q p.swap.2 / q p.swap.1) * (f p.swap.1) ^ 2)) := by
      funext ⟨x, y⟩
      simp [hK_symm x y]
    rw [hrew]
    exact hg₁_int.swap
  have habs_int :=
    continuum_schur_test_integrable μ K hK_nonneg hK_symm hK_meas q hq hq_meas
      hrow_int hrow f hf_meas hf_sq
  have h2 :
      2 * ∫ p : α × α, K p.1 p.2 * |f p.1| * |f p.2| ∂(μ.prod μ) ≤
        (∫ p : α × α, K p.1 p.2 * ((q p.2 / q p.1) * (f p.1) ^ 2) ∂(μ.prod μ)) +
        (∫ p : α × α, K p.1 p.2 * ((q p.1 / q p.2) * (f p.2) ^ 2) ∂(μ.prod μ)) := by
    rw [← integral_const_mul, ← integral_add hg₁_int hg₂_int]
    refine integral_mono (habs_int.const_mul 2) (hg₁_int.add hg₂_int) fun p => ?_
    have hamgm := two_mul_le_weighted_sq (hq p.1) (hq p.2) |f p.1| |f p.2|
    rw [sq_abs, sq_abs] at hamgm
    have hmul := mul_le_mul_of_nonneg_left hamgm (hK_nonneg p.1 p.2)
    linarith
  have hswap :
      ∫ x, (∫ y, K x y * ((q x / q y) * (f y) ^ 2) ∂μ) ∂μ =
        ∫ x, (∫ y, K x y * ((q y / q x) * (f x) ^ 2) ∂μ) ∂μ := by
    rw [MeasureTheory.integral_integral_swap hg₂_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hK_symm x y]
  have h2_iter :
      2 * ∫ x, (∫ y, K x y * |f x| * |f y| ∂μ) ∂μ ≤
        2 * ∫ x, (∫ y, K x y * ((q y / q x) * (f x) ^ 2) ∂μ) ∂μ := by
    rw [← integral_prod _ habs_int]
    rw [integral_prod _ hg₁_int, integral_prod _ hg₂_int, hswap] at h2
    linarith
  have hhalf :
      ∫ x, (∫ y, K x y * |f x| * |f y| ∂μ) ∂μ ≤
        ∫ x, (∫ y, K x y * ((q y / q x) * (f x) ^ 2) ∂μ) ∂μ := by
    linarith
  calc
    ∫ x, (∫ y, K x y * |f x| * |f y| ∂μ) ∂μ
        ≤ ∫ x, (∫ y, K x y * ((q y / q x) * (f x) ^ 2) ∂μ) ∂μ := hhalf
    _ ≤ ∫ x, M * (f x) ^ 2 ∂μ := by
      refine integral_mono hg₁_int.integral_prod_left (hf_sq.const_mul M) fun x => ?_
      have hfactor :
          ∫ y, K x y * ((q y / q x) * (f x) ^ 2) ∂μ =
            ((f x) ^ 2 / q x) * ∫ y, K x y * q y ∂μ := by
        have hrew :
            (fun y => K x y * ((q y / q x) * (f x) ^ 2)) =
              (fun y => ((f x) ^ 2 / q x) * (K x y * q y)) := by
          funext y; ring
        rw [hrew, integral_const_mul]
      rw [hfactor]
      have hfac_nonneg : 0 ≤ (f x) ^ 2 / q x := div_nonneg (sq_nonneg _) (hq x).le
      calc
        ((f x) ^ 2 / q x) * ∫ y, K x y * q y ∂μ
            ≤ ((f x) ^ 2 / q x) * (M * q x) :=
              mul_le_mul_of_nonneg_left (hrow x) hfac_nonneg
        _ = M * (f x) ^ 2 := by
              have hqx : q x ≠ 0 := (hq x).ne'
              field_simp
    _ = M * ∫ x, (f x) ^ 2 ∂μ := integral_const_mul M _

/-- Signed absolute-value continuum weighted Schur-test quadratic form bound:
under the same hypotheses,
`|∫ x, (∫ y, K x y * f x * f y ∂μ) ∂μ| ≤ M * ∫ x, (f x) ^ 2 ∂μ`. -/
theorem abs_continuum_schur_test_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ]
    (K : α → α → ℝ) (hK_nonneg : ∀ x y, 0 ≤ K x y) (hK_symm : ∀ x y, K x y = K y x)
    (hK_meas : AEStronglyMeasurable (fun p : α × α => K p.1 p.2) (μ.prod μ))
    (q : α → ℝ) (hq : ∀ x, 0 < q x) (hq_meas : AEStronglyMeasurable q μ)
    {M : ℝ} (hrow_int : ∀ x, Integrable (fun y => K x y * q y) μ)
    (hrow : ∀ x, (∫ y, K x y * q y ∂μ) ≤ M * q x)
    (f : α → ℝ) (hf_meas : AEStronglyMeasurable f μ)
    (hf_sq : Integrable (fun x => (f x) ^ 2) μ) :
    |∫ x, (∫ y, K x y * f x * f y ∂μ) ∂μ| ≤ M * ∫ x, (f x) ^ 2 ∂μ := by
  have habs_int :=
    continuum_schur_test_integrable μ K hK_nonneg hK_symm hK_meas q hq hq_meas
      hrow_int hrow f hf_meas hf_sq
  have hsigned_meas :
      AEStronglyMeasurable (fun p : α × α => K p.1 p.2 * f p.1 * f p.2) (μ.prod μ) :=
    (hK_meas.mul hf_meas.comp_fst).mul hf_meas.comp_snd
  have hsigned_int :
      Integrable (fun p : α × α => K p.1 p.2 * f p.1 * f p.2) (μ.prod μ) := by
    refine habs_int.mono' hsigned_meas (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK_nonneg p.1 p.2)]
  calc
    |∫ x, (∫ y, K x y * f x * f y ∂μ) ∂μ|
        = |∫ p : α × α, K p.1 p.2 * f p.1 * f p.2 ∂(μ.prod μ)| := by
            rw [← integral_prod _ hsigned_int]
    _ ≤ ∫ p : α × α, |K p.1 p.2 * f p.1 * f p.2| ∂(μ.prod μ) :=
          abs_integral_le_integral_abs
    _ = ∫ p : α × α, K p.1 p.2 * |f p.1| * |f p.2| ∂(μ.prod μ) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
          dsimp only
          rw [abs_mul, abs_mul, abs_of_nonneg (hK_nonneg p.1 p.2)]
    _ = ∫ x, (∫ y, K x y * |f x| * |f y| ∂μ) ∂μ :=
          integral_prod _ habs_int
    _ ≤ M * ∫ x, (f x) ^ 2 ∂μ :=
          continuum_schur_test_le μ K hK_nonneg hK_symm hK_meas q hq hq_meas
            hrow_int hrow f hf_meas hf_sq

end ContinuumWeightedSchurTest

section TranslationShiftSchurTest

open MeasureTheory

/-- On `ℝ` with Lebesgue measure, right-translation `(· + a)` with `a ≥ 0` is
quasi-measure-preserving from `volume.restrict (Icc (-L) (L - a))` to `volume.restrict (Icc (-L) L)`. -/
private lemma quasiMeasurePreserving_add_right_Icc (L a : ℝ) (ha : 0 ≤ a) :
    QuasiMeasurePreserving (· + a)
      (volume.restrict (Set.Icc (-L) (L - a)))
      (volume.restrict (Set.Icc (-L) L)) := by
  refine ⟨(measurable_add_const a).aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs hzero => ?_⟩
  rw [Measure.map_apply (measurable_add_const a) hs,
    Measure.restrict_apply ((measurable_add_const a) hs)]
  rw [Measure.restrict_apply hs] at hzero
  have hsub : (· + a) ⁻¹' s ∩ Set.Icc (-L) (L - a) ⊆ (· + a) ⁻¹' (s ∩ Set.Icc (-L) L) := by
    intro x ⟨hxs, hx1, hx2⟩
    exact ⟨hxs, by linarith, by linarith⟩
  have hle :
      volume ((· + a) ⁻¹' s ∩ Set.Icc (-L) (L - a)) ≤
        volume ((· + a) ⁻¹' (s ∩ Set.Icc (-L) L)) :=
    measure_mono hsub
  have hmp := MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) a
  rw [hmp.measure_preimage (hs.inter measurableSet_Icc).nullMeasurableSet] at hle
  exact nonpos_iff_eq_zero.mp (hle.trans_eq hzero)

/-- On `ℝ` with Lebesgue measure, right-subtraction `(· - a)` with `a ≥ 0` is
quasi-measure-preserving from `volume.restrict (Icc (-L + a) L)` to `volume.restrict (Icc (-L) L)`. -/
private lemma quasiMeasurePreserving_sub_right_Icc (L a : ℝ) (ha : 0 ≤ a) :
    QuasiMeasurePreserving (· - a)
      (volume.restrict (Set.Icc (-L + a) L))
      (volume.restrict (Set.Icc (-L) L)) := by
  refine ⟨(measurable_sub_const a).aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs hzero => ?_⟩
  rw [Measure.map_apply (measurable_sub_const a) hs,
    Measure.restrict_apply ((measurable_sub_const a) hs)]
  rw [Measure.restrict_apply hs] at hzero
  have hsub : (· - a) ⁻¹' s ∩ Set.Icc (-L + a) L ⊆ (· - a) ⁻¹' (s ∩ Set.Icc (-L) L) := by
    intro x ⟨hxs, hx1, hx2⟩
    exact ⟨hxs, by linarith, by linarith⟩
  have hle :
      volume ((· - a) ⁻¹' s ∩ Set.Icc (-L + a) L) ≤
        volume ((· - a) ⁻¹' (s ∩ Set.Icc (-L) L)) :=
    measure_mono hsub
  have hmp := MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ) a
  rw [hmp.measure_preimage (hs.inter measurableSet_Icc).nullMeasurableSet] at hle
  exact nonpos_iff_eq_zero.mp (hle.trans_eq hzero)

/-- Pointwise indicator shift identity on `Icc (-L) (L - a)` vs `Icc (-L + a) L`. -/
private lemma indicator_Icc_shift (L a : ℝ) (g : ℝ → ℝ) :
    (Set.Icc (-L) (L - a)).indicator (fun x => g (x + a)) =
      fun x => (Set.Icc (-L + a) L).indicator g (x + a) := by
  funext x
  by_cases hx : x ∈ Set.Icc (-L) (L - a)
  · have hxa : x + a ∈ Set.Icc (-L + a) L := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp [Set.indicator_of_mem hx, Set.indicator_of_mem hxa]
  · have hxa : x + a ∉ Set.Icc (-L + a) L := fun h =>
      hx ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hxa]

/-- Translation change of variables on `[−L, L − a]` vs `[−L + a, L]` for Lebesgue measure. -/
private lemma integral_Icc_shift_eq (L a : ℝ) (g : ℝ → ℝ) :
    ∫ x in Set.Icc (-L) (L - a), g (x + a) = ∫ y in Set.Icc (-L + a) L, g y := by
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
    indicator_Icc_shift L a g]
  exact integral_add_right_eq_self ((Set.Icc (-L + a) L).indicator g) a

/-- Translation integrability equivalence on `[−L, L − a]` vs `[−L + a, L]`. -/
private lemma integrableOn_Icc_shift_iff (L a : ℝ) (g : ℝ → ℝ) :
    IntegrableOn (fun x => g (x + a)) (Set.Icc (-L) (L - a)) volume ↔
      IntegrableOn g (Set.Icc (-L + a) L) volume := by
  rw [← integrable_indicator_iff measurableSet_Icc, ← integrable_indicator_iff measurableSet_Icc,
    indicator_Icc_shift L a g]
  constructor
  · intro h
    have hsub := h.comp_sub_right a
    simpa [sub_add_cancel] using hsub
  · intro h
    exact h.comp_add_right a

/-- Rewriting an integral on `Icc (-L) (L - a)` (`a ≥ 0`) as an integral on `Icc (-L) L`
with the cutoff `if x + a ≤ L then g x else 0`. -/
private lemma setIntegral_Icc_left_eq_if (L a : ℝ) (ha : 0 ≤ a) (g : ℝ → ℝ) :
    ∫ x in Set.Icc (-L) (L - a), g x =
      ∫ x in Set.Icc (-L) L, if x + a ≤ L then g x else 0 := by
  have hsub : Set.Icc (-L) (L - a) ⊆ Set.Icc (-L) L := by
    intro x ⟨hx1, hx2⟩
    exact ⟨hx1, by linarith⟩
  have hinter : Set.Icc (-L) L ∩ Set.Icc (-L) (L - a) = Set.Icc (-L) (L - a) :=
    Set.inter_eq_right.mpr hsub
  rw [← hinter, ← setIntegral_indicator measurableSet_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  by_cases hxa : x + a ≤ L
  · have hmem : x ∈ Set.Icc (-L) (L - a) := ⟨hx.1, by linarith⟩
    simp [Set.indicator_of_mem hmem, hxa]
  · have hmem : x ∉ Set.Icc (-L) (L - a) := fun h => hxa (by linarith [h.2])
    simp [Set.indicator_of_notMem hmem, hxa]

/-- Rewriting an integral on `Icc (-L + a) L` (`a ≥ 0`) as an integral on `Icc (-L) L`
with the cutoff `if -L ≤ x - a then g x else 0`. -/
private lemma setIntegral_Icc_right_eq_if (L a : ℝ) (ha : 0 ≤ a) (g : ℝ → ℝ) :
    ∫ x in Set.Icc (-L + a) L, g x =
      ∫ x in Set.Icc (-L) L, if -L ≤ x - a then g x else 0 := by
  have hsub : Set.Icc (-L + a) L ⊆ Set.Icc (-L) L := by
    intro x ⟨hx1, hx2⟩
    exact ⟨by linarith, hx2⟩
  have hinter : Set.Icc (-L) L ∩ Set.Icc (-L + a) L = Set.Icc (-L + a) L :=
    Set.inter_eq_right.mpr hsub
  rw [← hinter, ← setIntegral_indicator measurableSet_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  by_cases hxa : -L ≤ x - a
  · have hmem : x ∈ Set.Icc (-L + a) L := ⟨by linarith, hx.2⟩
    simp [Set.indicator_of_mem hmem, hxa]
  · have hmem : x ∉ Set.Icc (-L + a) L := fun h => hxa (by linarith [h.1])
    simp [Set.indicator_of_notMem hmem, hxa]

/-- Extending `IntegrableOn` from `Icc (-L) (L - a)` to `Icc (-L) L` with cutoff
`if x + a ≤ L then g x else 0`. -/
private lemma integrableOn_Icc_left_if (L a : ℝ) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Icc (-L) (L - a)) volume) :
    IntegrableOn (fun x => if x + a ≤ L then g x else 0) (Set.Icc (-L) L) volume := by
  have hind : IntegrableOn ((Set.Icc (-L) (L - a)).indicator g) (Set.Icc (-L) L) volume :=
    ((integrable_indicator_iff measurableSet_Icc).mpr hg).integrableOn
  refine hind.congr_fun (fun x hx => ?_) measurableSet_Icc
  by_cases hxa : x + a ≤ L
  · have hmem : x ∈ Set.Icc (-L) (L - a) := ⟨hx.1, by linarith⟩
    simp [Set.indicator_of_mem hmem, hxa]
  · have hmem : x ∉ Set.Icc (-L) (L - a) := fun h => hxa (by linarith [h.2])
    simp [Set.indicator_of_notMem hmem, hxa]

/-- Extending `IntegrableOn` from `Icc (-L + a) L` to `Icc (-L) L` with cutoff
`if -L ≤ x - a then g x else 0`. -/
private lemma integrableOn_Icc_right_if (L a : ℝ) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Icc (-L + a) L) volume) :
    IntegrableOn (fun x => if -L ≤ x - a then g x else 0) (Set.Icc (-L) L) volume := by
  have hind : IntegrableOn ((Set.Icc (-L + a) L).indicator g) (Set.Icc (-L) L) volume :=
    ((integrable_indicator_iff measurableSet_Icc).mpr hg).integrableOn
  refine hind.congr_fun (fun x hx => ?_) measurableSet_Icc
  by_cases hxa : -L ≤ x - a
  · have hmem : x ∈ Set.Icc (-L + a) L := ⟨by linarith, hx.2⟩
    simp [Set.indicator_of_mem hmem, hxa]
  · have hmem : x ∉ Set.Icc (-L + a) L := fun h => hxa (by linarith [h.1])
    simp [Set.indicator_of_notMem hmem, hxa]

/-- Pointwise single-term domination for the forward shift term from the Schur row bound. -/
private lemma shift_forward_term_le {ι : Type*} [Fintype ι]
    (L : ℝ) (u : ι → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (q : ℝ → ℝ) (hq : ∀ x, 0 < q x) {M : ℝ}
    (hrow : ∀ x ∈ Set.Icc (-L) L,
      (∑ i, w i * (if x + u i ≤ L then q (x + u i) else 0)) +
      (∑ i, w i * (if -L ≤ x - u i then q (x - u i) else 0)) ≤ M * q x)
    (i : ι) {x : ℝ} (hx : x ∈ Set.Icc (-L) L) (hxa : x + u i ≤ L) :
    w i * (q (x + u i) / q x) ≤ M := by
  have h1 : w i * (if x + u i ≤ L then q (x + u i) else 0) ≤
      ∑ j, w j * (if x + u j ≤ L then q (x + u j) else 0) :=
    Finset.single_le_sum (f := fun j => w j * (if x + u j ≤ L then q (x + u j) else 0))
      (fun j _ => mul_nonneg (hw j) (by split_ifs <;> linarith [hq (x + u j)]))
      (Finset.mem_univ i)
  have h2 : 0 ≤ ∑ j, w j * (if -L ≤ x - u j then q (x - u j) else 0) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (hw j) (by split_ifs <;> linarith [hq (x - u j)])
  have hle : w i * q (x + u i) ≤ M * q x := by
    have hrowx := hrow x hx
    simp only [hxa, ↓reduceIte] at h1
    linarith
  have hqx : 0 < q x := hq x
  rw [← mul_div_assoc, div_le_iff₀ hqx]
  exact hle

/-- Pointwise single-term domination for the backward shift term from the Schur row bound. -/
private lemma shift_backward_term_le {ι : Type*} [Fintype ι]
    (L : ℝ) (u : ι → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (q : ℝ → ℝ) (hq : ∀ x, 0 < q x) {M : ℝ}
    (hrow : ∀ x ∈ Set.Icc (-L) L,
      (∑ i, w i * (if x + u i ≤ L then q (x + u i) else 0)) +
      (∑ i, w i * (if -L ≤ x - u i then q (x - u i) else 0)) ≤ M * q x)
    (i : ι) {x : ℝ} (hx : x ∈ Set.Icc (-L) L) (hxa : -L ≤ x - u i) :
    w i * (q (x - u i) / q x) ≤ M := by
  have h1 : 0 ≤ ∑ j, w j * (if x + u j ≤ L then q (x + u j) else 0) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (hw j) (by split_ifs <;> linarith [hq (x + u j)])
  have h2 : w i * (if -L ≤ x - u i then q (x - u i) else 0) ≤
      ∑ j, w j * (if -L ≤ x - u j then q (x - u j) else 0) :=
    Finset.single_le_sum (f := fun j => w j * (if -L ≤ x - u j then q (x - u j) else 0))
      (fun j _ => mul_nonneg (hw j) (by split_ifs <;> linarith [hq (x - u j)]))
      (Finset.mem_univ i)
  have hle : w i * q (x - u i) ≤ M * q x := by
    have hrowx := hrow x hx
    simp only [hxa, ↓reduceIte] at h2
    linarith
  have hqx : 0 < q x := hq x
  rw [← mul_div_assoc, div_le_iff₀ hqx]
  exact hle

/-- **Exact Continuum Translation-Shift Weighted Schur-Test Theorem** on `L²([-L, L])` with
Lebesgue measure (`volume`): for a finite family of nonnegative translation shifts `u : ι → ℝ`,
nonnegative weights `w : ι → ℝ`, strictly positive measurable weight `q : ℝ → ℝ` satisfying the
exact pointwise Schur row bound
`∑ i, w i * (if x + u i ≤ L then q (x + u i) else 0) + ∑ i, w i * (if -L ≤ x - u i then q (x - u i) else 0) ≤ M * q x`
for all `x ∈ Set.Icc (-L) L`, and any measurable `f ∈ L²([-L, L])`,
`∑ i, w i * ∫ x in Set.Icc (-L) (L - u i), 2 * |f x| * |f (x + u i)| ≤ M * ∫ x in Set.Icc (-L) L, (f x) ^ 2`.

Directly formalizes the `S_Schur` weighted Schur test for finite sums of translation operators
`H_pr = ∑ i, w i * (T_{u_i} + T_{-u_i})` on `L²([-L, L])`. -/
theorem translation_shift_schur_test_le {ι : Type*} [Fintype ι]
    (L : ℝ) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (q : ℝ → ℝ) (hq : ∀ x, 0 < q x)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Set.Icc (-L) L)))
    {M : ℝ}
    (hrow : ∀ x ∈ Set.Icc (-L) L,
      (∑ i, w i * (if x + u i ≤ L then q (x + u i) else 0)) +
      (∑ i, w i * (if -L ≤ x - u i then q (x - u i) else 0)) ≤ M * q x)
    (f : ℝ → ℝ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) L)))
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-L) L) volume) :
    ∑ i, w i * ∫ x in Set.Icc (-L) (L - u i), 2 * |f x| * |f (x + u i)| ≤
      M * ∫ x in Set.Icc (-L) L, (f x) ^ 2 := by
  have hsub_left : ∀ i, Set.Icc (-L) (L - u i) ⊆ Set.Icc (-L) L := fun i x ⟨h1, h2⟩ =>
    ⟨h1, by linarith [hu i]⟩
  have hsub_right : ∀ i, Set.Icc (-L + u i) L ⊆ Set.Icc (-L) L := fun i x ⟨h1, h2⟩ =>
    ⟨by linarith [hu i], h2⟩
  -- Integrability of forward weighted square term on `Icc (-L) (L - u i)`
  have hfwd_int : ∀ i,
      IntegrableOn (fun x => w i * ((q (x + u i) / q x) * (f x) ^ 2))
        (Set.Icc (-L) (L - u i)) volume := by
    intro i
    have hq_left : AEStronglyMeasurable q (volume.restrict (Set.Icc (-L) (L - u i))) :=
      hq_meas.mono_measure (Measure.restrict_mono (hsub_left i) le_rfl)
    have hq_shift : AEStronglyMeasurable (fun x => q (x + u i))
        (volume.restrict (Set.Icc (-L) (L - u i))) :=
      hq_meas.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_right_Icc L (u i) (hu i))
    have hf_left : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) (L - u i))) :=
      hf_meas.mono_measure (Measure.restrict_mono (hsub_left i) le_rfl)
    have hmeas : AEStronglyMeasurable (fun x => w i * ((q (x + u i) / q x) * (f x) ^ 2))
        (volume.restrict (Set.Icc (-L) (L - u i))) :=
      aestronglyMeasurable_const.mul
        ((hq_shift.aemeasurable.div hq_left.aemeasurable).aestronglyMeasurable.mul (hf_left.pow 2))
    refine ((hf_sq.mono_set (hsub_left i)).const_mul M).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hnonneg : 0 ≤ w i * ((q (x + u i) / q x) * (f x) ^ 2) := by
      have h1 : 0 ≤ w i := hw i
      have h2 : 0 < q (x + u i) := hq (x + u i)
      have h3 : 0 < q x := hq x
      positivity
    rw [Real.norm_of_nonneg hnonneg, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (shift_forward_term_le L u w hw q hq hrow i (hsub_left i hx) (by linarith [hx.2]))
      (sq_nonneg _)
  -- Integrability of backward weighted square term on `Icc (-L + u i) L`
  have hbwd_int : ∀ i,
      IntegrableOn (fun y => w i * ((q (y - u i) / q y) * (f y) ^ 2))
        (Set.Icc (-L + u i) L) volume := by
    intro i
    have hq_right : AEStronglyMeasurable q (volume.restrict (Set.Icc (-L + u i) L)) :=
      hq_meas.mono_measure (Measure.restrict_mono (hsub_right i) le_rfl)
    have hq_shift : AEStronglyMeasurable (fun y => q (y - u i))
        (volume.restrict (Set.Icc (-L + u i) L)) :=
      hq_meas.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_right_Icc L (u i) (hu i))
    have hf_right : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L + u i) L)) :=
      hf_meas.mono_measure (Measure.restrict_mono (hsub_right i) le_rfl)
    have hmeas : AEStronglyMeasurable (fun y => w i * ((q (y - u i) / q y) * (f y) ^ 2))
        (volume.restrict (Set.Icc (-L + u i) L)) :=
      aestronglyMeasurable_const.mul
        ((hq_shift.aemeasurable.div hq_right.aemeasurable).aestronglyMeasurable.mul (hf_right.pow 2))
    refine ((hf_sq.mono_set (hsub_right i)).const_mul M).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hnonneg : 0 ≤ w i * ((q (y - u i) / q y) * (f y) ^ 2) := by
      have h1 : 0 ≤ w i := hw i
      have h2 : 0 < q (y - u i) := hq (y - u i)
      have h3 : 0 < q y := hq y
      positivity
    rw [Real.norm_of_nonneg hnonneg, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (shift_backward_term_le L u w hw q hq hrow i (hsub_right i hy) (by linarith [hy.1]))
      (sq_nonneg _)
  -- Per-shift AM-GM + change of variables + indicator rewrite over `Icc (-L) L`
  have hterm : ∀ i,
      w i * ∫ x in Set.Icc (-L) (L - u i), 2 * |f x| * |f (x + u i)| ≤
        (∫ x in Set.Icc (-L) L,
          if x + u i ≤ L then w i * ((q (x + u i) / q x) * (f x) ^ 2) else 0) +
        (∫ y in Set.Icc (-L) L,
          if -L ≤ y - u i then w i * ((q (y - u i) / q y) * (f y) ^ 2) else 0) := by
    intro i
    have hbwd_pull :
        IntegrableOn (fun x => w i * ((q x / q (x + u i)) * (f (x + u i)) ^ 2))
          (Set.Icc (-L) (L - u i)) volume := by
      have hrew :
          (fun x => w i * ((q x / q (x + u i)) * (f (x + u i)) ^ 2)) =
            fun x => w i * ((q ((x + u i) - u i) / q (x + u i)) * (f (x + u i)) ^ 2) := by
        funext x; simp
      rw [hrew]
      exact (integrableOn_Icc_shift_iff L (u i)
        (fun y => w i * ((q (y - u i) / q y) * (f y) ^ 2))).mpr (hbwd_int i)
    have hf_left : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) (L - u i))) :=
      hf_meas.mono_measure (Measure.restrict_mono (hsub_left i) le_rfl)
    have hf_shift : AEStronglyMeasurable (fun x => f (x + u i))
        (volume.restrict (Set.Icc (-L) (L - u i))) :=
      hf_meas.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_right_Icc L (u i) (hu i))
    have hlhs_meas : AEStronglyMeasurable (fun x => w i * (2 * |f x| * |f (x + u i)|))
        (volume.restrict (Set.Icc (-L) (L - u i))) :=
      aestronglyMeasurable_const.mul ((aestronglyMeasurable_const.mul hf_left.norm).mul hf_shift.norm)
    have hlhs_int : IntegrableOn (fun x => w i * (2 * |f x| * |f (x + u i)|))
        (Set.Icc (-L) (L - u i)) volume := by
      refine ((hfwd_int i).add hbwd_pull).mono' hlhs_meas (Filter.Eventually.of_forall fun x => ?_)
      have hnonneg : 0 ≤ w i * (2 * |f x| * |f (x + u i)|) := by
        have h1 : 0 ≤ w i := hw i
        positivity
      rw [Real.norm_of_nonneg hnonneg]
      dsimp only [Pi.add_apply]
      have hamgm := two_mul_le_weighted_sq (hq x) (hq (x + u i)) |f x| |f (x + u i)|
      rw [sq_abs, sq_abs] at hamgm
      have hmul := mul_le_mul_of_nonneg_left hamgm (hw i)
      linarith
    have hstep1 :
        w i * ∫ x in Set.Icc (-L) (L - u i), 2 * |f x| * |f (x + u i)| ≤
          (∫ x in Set.Icc (-L) (L - u i), w i * ((q (x + u i) / q x) * (f x) ^ 2)) +
          (∫ x in Set.Icc (-L) (L - u i), w i * ((q x / q (x + u i)) * (f (x + u i)) ^ 2)) := by
      rw [← integral_const_mul, ← integral_add (hfwd_int i) hbwd_pull]
      refine integral_mono hlhs_int ((hfwd_int i).add hbwd_pull) fun x => ?_
      have hamgm := two_mul_le_weighted_sq (hq x) (hq (x + u i)) |f x| |f (x + u i)|
      rw [sq_abs, sq_abs] at hamgm
      have hmul := mul_le_mul_of_nonneg_left hamgm (hw i)
      linarith
    have hshift_eq :
        ∫ x in Set.Icc (-L) (L - u i), w i * ((q x / q (x + u i)) * (f (x + u i)) ^ 2) =
          ∫ y in Set.Icc (-L + u i) L, w i * ((q (y - u i) / q y) * (f y) ^ 2) := by
      have hrew :
          (fun x => w i * ((q x / q (x + u i)) * (f (x + u i)) ^ 2)) =
            fun x => w i * ((q ((x + u i) - u i) / q (x + u i)) * (f (x + u i)) ^ 2) := by
        funext x; simp
      rw [hrew]
      exact integral_Icc_shift_eq L (u i) (fun y => w i * ((q (y - u i) / q y) * (f y) ^ 2))
    rw [hshift_eq,
      setIntegral_Icc_left_eq_if L (u i) (hu i) (fun x => w i * ((q (x + u i) / q x) * (f x) ^ 2)),
      setIntegral_Icc_right_eq_if L (u i) (hu i) (fun y => w i * ((q (y - u i) / q y) * (f y) ^ 2))]
      at hstep1
    exact hstep1
  -- Sum over `i` and apply the pointwise Schur row bound on `Icc (-L) L`
  have hfwd_if_int : ∀ i ∈ (Finset.univ : Finset ι),
      IntegrableOn (fun x => if x + u i ≤ L then w i * ((q (x + u i) / q x) * (f x) ^ 2) else 0)
        (Set.Icc (-L) L) volume :=
    fun i _ => integrableOn_Icc_left_if L (u i) (hfwd_int i)
  have hbwd_if_int : ∀ i ∈ (Finset.univ : Finset ι),
      IntegrableOn (fun y => if -L ≤ y - u i then w i * ((q (y - u i) / q y) * (f y) ^ 2) else 0)
        (Set.Icc (-L) L) volume :=
    fun i _ => integrableOn_Icc_right_if L (u i) (hbwd_int i)
  have hsum_fwd_int :
      IntegrableOn
        (fun x => ∑ i, if x + u i ≤ L then w i * ((q (x + u i) / q x) * (f x) ^ 2) else 0)
        (Set.Icc (-L) L) volume :=
    integrable_finsetSum _ hfwd_if_int
  have hsum_bwd_int :
      IntegrableOn
        (fun x => ∑ i, if -L ≤ x - u i then w i * ((q (x - u i) / q x) * (f x) ^ 2) else 0)
        (Set.Icc (-L) L) volume :=
    integrable_finsetSum _ hbwd_if_int
  calc
    ∑ i, w i * ∫ x in Set.Icc (-L) (L - u i), 2 * |f x| * |f (x + u i)|
        ≤ (∑ i, ∫ x in Set.Icc (-L) L,
            if x + u i ≤ L then w i * ((q (x + u i) / q x) * (f x) ^ 2) else 0) +
          (∑ i, ∫ x in Set.Icc (-L) L,
            if -L ≤ x - u i then w i * ((q (x - u i) / q x) * (f x) ^ 2) else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ => hterm i
    _ = (∫ x in Set.Icc (-L) L,
            ∑ i, if x + u i ≤ L then w i * ((q (x + u i) / q x) * (f x) ^ 2) else 0) +
        (∫ x in Set.Icc (-L) L,
            ∑ i, if -L ≤ x - u i then w i * ((q (x - u i) / q x) * (f x) ^ 2) else 0) := by
          rw [← integral_finsetSum _ hfwd_if_int, ← integral_finsetSum _ hbwd_if_int]
    _ = ∫ x in Set.Icc (-L) L,
          ((∑ i, if x + u i ≤ L then w i * ((q (x + u i) / q x) * (f x) ^ 2) else 0) +
           (∑ i, if -L ≤ x - u i then w i * ((q (x - u i) / q x) * (f x) ^ 2) else 0)) := by
          rw [← integral_add hsum_fwd_int hsum_bwd_int]
    _ ≤ ∫ x in Set.Icc (-L) L, M * (f x) ^ 2 := by
          refine setIntegral_mono_on (hsum_fwd_int.add hsum_bwd_int) (hf_sq.const_mul M)
            measurableSet_Icc fun x hx => ?_
          have hrew1 :
              (∑ i, if x + u i ≤ L then w i * ((q (x + u i) / q x) * (f x) ^ 2) else 0) =
                (∑ i, w i * (if x + u i ≤ L then q (x + u i) else 0)) * ((f x) ^ 2 / q x) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> ring
          have hrew2 :
              (∑ i, if -L ≤ x - u i then w i * ((q (x - u i) / q x) * (f x) ^ 2) else 0) =
                (∑ i, w i * (if -L ≤ x - u i then q (x - u i) else 0)) * ((f x) ^ 2 / q x) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> ring
          rw [hrew1, hrew2, ← add_mul]
          have hfac_nonneg : 0 ≤ (f x) ^ 2 / q x := div_nonneg (sq_nonneg _) (hq x).le
          calc
            ((∑ i, w i * (if x + u i ≤ L then q (x + u i) else 0)) +
              (∑ i, w i * (if -L ≤ x - u i then q (x - u i) else 0))) * ((f x) ^ 2 / q x)
                ≤ (M * q x) * ((f x) ^ 2 / q x) :=
                  mul_le_mul_of_nonneg_right (hrow x hx) hfac_nonneg
            _ = M * (f x) ^ 2 := by
                  have hqx : q x ≠ 0 := (hq x).ne'
                  field_simp
    _ = M * ∫ x in Set.Icc (-L) L, (f x) ^ 2 := integral_const_mul M _

/-- Signed absolute-value continuum translation-shift weighted Schur-test bound:
under the same hypotheses as `translation_shift_schur_test_le`,
`|∑ i, w i * ∫ x in Set.Icc (-L) (L - u i), 2 * f x * f (x + u i)| ≤ M * ∫ x in Set.Icc (-L) L, (f x) ^ 2`. -/
theorem abs_translation_shift_schur_test_le {ι : Type*} [Fintype ι]
    (L : ℝ) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (q : ℝ → ℝ) (hq : ∀ x, 0 < q x)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Set.Icc (-L) L)))
    {M : ℝ}
    (hrow : ∀ x ∈ Set.Icc (-L) L,
      (∑ i, w i * (if x + u i ≤ L then q (x + u i) else 0)) +
      (∑ i, w i * (if -L ≤ x - u i then q (x - u i) else 0)) ≤ M * q x)
    (f : ℝ → ℝ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) L)))
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-L) L) volume) :
    |∑ i, w i * ∫ x in Set.Icc (-L) (L - u i), 2 * f x * f (x + u i)| ≤
      M * ∫ x in Set.Icc (-L) L, (f x) ^ 2 := by
  calc
    |∑ i, w i * ∫ x in Set.Icc (-L) (L - u i), 2 * f x * f (x + u i)|
        ≤ ∑ i, |w i * ∫ x in Set.Icc (-L) (L - u i), 2 * f x * f (x + u i)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, w i * |∫ x in Set.Icc (-L) (L - u i), 2 * f x * f (x + u i)| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (hw i)]
    _ ≤ ∑ i, w i * ∫ x in Set.Icc (-L) (L - u i), |2 * f x * f (x + u i)| := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (hw i)
    _ = ∑ i, w i * ∫ x in Set.Icc (-L) (L - u i), 2 * |f x| * |f (x + u i)| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ M * ∫ x in Set.Icc (-L) L, (f x) ^ 2 :=
          translation_shift_schur_test_le L u hu w hw q hq hq_meas hrow f hf_meas hf_sq

/-- Operator-form continuum translation-shift weighted Schur-test bound on `L²([-L, L])`:
directly bounds the quadratic form `|⟨f, H_pr f⟩|` for the symmetric shift sum
`(H_pr f)(x) = ∑ i, w i * ((if x + u i ≤ L then f (x + u i) else 0) + (if -L ≤ x - u i then f (x - u i) else 0))`
by `M * ∫ x in Set.Icc (-L) L, (f x) ^ 2`. -/
theorem abs_translation_shift_operator_le {ι : Type*} [Fintype ι]
    (L : ℝ) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (q : ℝ → ℝ) (hq : ∀ x, 0 < q x)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Set.Icc (-L) L)))
    {M : ℝ}
    (hrow : ∀ x ∈ Set.Icc (-L) L,
      (∑ i, w i * (if x + u i ≤ L then q (x + u i) else 0)) +
      (∑ i, w i * (if -L ≤ x - u i then q (x - u i) else 0)) ≤ M * q x)
    (f : ℝ → ℝ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) L)))
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-L) L) volume) :
    |∫ x in Set.Icc (-L) L,
        f x * ∑ i, w i *
          ((if x + u i ≤ L then f (x + u i) else 0) +
           (if -L ≤ x - u i then f (x - u i) else 0))| ≤
      M * ∫ x in Set.Icc (-L) L, (f x) ^ 2 := by
  have hsub_left : ∀ i, Set.Icc (-L) (L - u i) ⊆ Set.Icc (-L) L := fun i x ⟨h1, h2⟩ =>
    ⟨h1, by linarith [hu i]⟩
  have hsub_right : ∀ i, Set.Icc (-L + u i) L ⊆ Set.Icc (-L) L := fun i x ⟨h1, h2⟩ =>
    ⟨by linarith [hu i], h2⟩
  -- Pointwise domination of each signed forward/backward integrand on `Icc (-L) L`
  have hfwd_dom : ∀ i,
      IntegrableOn (fun x => w i * ((q (x + u i) / q x) * (f x) ^ 2))
        (Set.Icc (-L) (L - u i)) volume := by
    intro i
    have hq_left : AEStronglyMeasurable q (volume.restrict (Set.Icc (-L) (L - u i))) :=
      hq_meas.mono_measure (Measure.restrict_mono (hsub_left i) le_rfl)
    have hq_shift : AEStronglyMeasurable (fun x => q (x + u i))
        (volume.restrict (Set.Icc (-L) (L - u i))) :=
      hq_meas.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_right_Icc L (u i) (hu i))
    have hf_left : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) (L - u i))) :=
      hf_meas.mono_measure (Measure.restrict_mono (hsub_left i) le_rfl)
    have hmeas : AEStronglyMeasurable (fun x => w i * ((q (x + u i) / q x) * (f x) ^ 2))
        (volume.restrict (Set.Icc (-L) (L - u i))) :=
      aestronglyMeasurable_const.mul
        ((hq_shift.aemeasurable.div hq_left.aemeasurable).aestronglyMeasurable.mul (hf_left.pow 2))
    refine ((hf_sq.mono_set (hsub_left i)).const_mul M).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hnonneg : 0 ≤ w i * ((q (x + u i) / q x) * (f x) ^ 2) := by
      have h1 : 0 ≤ w i := hw i
      have h2 : 0 < q (x + u i) := hq (x + u i)
      have h3 : 0 < q x := hq x
      positivity
    rw [Real.norm_of_nonneg hnonneg, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (shift_forward_term_le L u w hw q hq hrow i (hsub_left i hx) (by linarith [hx.2]))
      (sq_nonneg _)
  have hbwd_dom : ∀ i,
      IntegrableOn (fun y => w i * ((q (y - u i) / q y) * (f y) ^ 2))
        (Set.Icc (-L + u i) L) volume := by
    intro i
    have hq_right : AEStronglyMeasurable q (volume.restrict (Set.Icc (-L + u i) L)) :=
      hq_meas.mono_measure (Measure.restrict_mono (hsub_right i) le_rfl)
    have hq_shift : AEStronglyMeasurable (fun y => q (y - u i))
        (volume.restrict (Set.Icc (-L + u i) L)) :=
      hq_meas.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_right_Icc L (u i) (hu i))
    have hf_right : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L + u i) L)) :=
      hf_meas.mono_measure (Measure.restrict_mono (hsub_right i) le_rfl)
    have hmeas : AEStronglyMeasurable (fun y => w i * ((q (y - u i) / q y) * (f y) ^ 2))
        (volume.restrict (Set.Icc (-L + u i) L)) :=
      aestronglyMeasurable_const.mul
        ((hq_shift.aemeasurable.div hq_right.aemeasurable).aestronglyMeasurable.mul (hf_right.pow 2))
    refine ((hf_sq.mono_set (hsub_right i)).const_mul M).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hnonneg : 0 ≤ w i * ((q (y - u i) / q y) * (f y) ^ 2) := by
      have h1 : 0 ≤ w i := hw i
      have h2 : 0 < q (y - u i) := hq (y - u i)
      have h3 : 0 < q y := hq y
      positivity
    rw [Real.norm_of_nonneg hnonneg, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (shift_backward_term_le L u w hw q hq hrow i (hsub_right i hy) (by linarith [hy.1]))
      (sq_nonneg _)
  have hprod_fwd_int : ∀ i,
      IntegrableOn (fun x => w i * (f x * f (x + u i))) (Set.Icc (-L) (L - u i)) volume := by
    intro i
    have hbwd_pull :
        IntegrableOn (fun x => w i * ((q x / q (x + u i)) * (f (x + u i)) ^ 2))
          (Set.Icc (-L) (L - u i)) volume := by
      have hrew :
          (fun x => w i * ((q x / q (x + u i)) * (f (x + u i)) ^ 2)) =
            fun x => w i * ((q ((x + u i) - u i) / q (x + u i)) * (f (x + u i)) ^ 2) := by
        funext x; simp
      rw [hrew]
      exact (integrableOn_Icc_shift_iff L (u i)
        (fun y => w i * ((q (y - u i) / q y) * (f y) ^ 2))).mpr (hbwd_dom i)
    have hf_left : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) (L - u i))) :=
      hf_meas.mono_measure (Measure.restrict_mono (hsub_left i) le_rfl)
    have hf_shift : AEStronglyMeasurable (fun x => f (x + u i))
        (volume.restrict (Set.Icc (-L) (L - u i))) :=
      hf_meas.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_right_Icc L (u i) (hu i))
    have hmeas : AEStronglyMeasurable (fun x => w i * (f x * f (x + u i)))
        (volume.restrict (Set.Icc (-L) (L - u i))) :=
      aestronglyMeasurable_const.mul (hf_left.mul hf_shift)
    refine (((hfwd_dom i).add hbwd_pull).const_mul (1 / 2 : ℝ)).mono' hmeas
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw i), abs_mul]
    dsimp only [Pi.add_apply]
    have hamgm := two_mul_le_weighted_sq (hq x) (hq (x + u i)) |f x| |f (x + u i)|
    rw [sq_abs, sq_abs] at hamgm
    have hmul := mul_le_mul_of_nonneg_left hamgm (hw i)
    linarith
  have hprod_bwd_int : ∀ i,
      IntegrableOn (fun y => w i * (f y * f (y - u i))) (Set.Icc (-L + u i) L) volume := by
    intro i
    rw [← integrableOn_Icc_shift_iff L (u i) (fun y => w i * (f y * f (y - u i)))]
    have hrew :
        (fun x => w i * (f (x + u i) * f ((x + u i) - u i))) =
          fun x => w i * (f x * f (x + u i)) := by
      funext x; simp [mul_comm]
    rw [hrew]
    exact hprod_fwd_int i
  have hterm_int : ∀ i ∈ (Finset.univ : Finset ι),
      IntegrableOn
        (fun x => w i * (f x * ((if x + u i ≤ L then f (x + u i) else 0) +
          (if -L ≤ x - u i then f (x - u i) else 0))))
        (Set.Icc (-L) L) volume := by
    intro i _
    have h1 := integrableOn_Icc_left_if L (u i) (hprod_fwd_int i)
    have h2 := integrableOn_Icc_right_if L (u i) (hprod_bwd_int i)
    refine (h1.add h2).congr_fun (fun x _ => ?_) measurableSet_Icc
    dsimp only [Pi.add_apply]
    split_ifs <;> ring
  have heq :
      (∫ x in Set.Icc (-L) L,
          f x * ∑ i, w i *
            ((if x + u i ≤ L then f (x + u i) else 0) +
             (if -L ≤ x - u i then f (x - u i) else 0))) =
        ∑ i, w i * ∫ x in Set.Icc (-L) (L - u i), 2 * f x * f (x + u i) := by
    have hrew_sum :
        (fun x => f x * ∑ i, w i *
            ((if x + u i ≤ L then f (x + u i) else 0) +
             (if -L ≤ x - u i then f (x - u i) else 0))) =
          fun x => ∑ i, w i * (f x * ((if x + u i ≤ L then f (x + u i) else 0) +
            (if -L ≤ x - u i then f (x - u i) else 0))) := by
      funext x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew_sum, integral_finsetSum _ hterm_int]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := integrableOn_Icc_left_if L (u i) (hprod_fwd_int i)
    have h2 := integrableOn_Icc_right_if L (u i) (hprod_bwd_int i)
    have hsplit :
        (fun x => w i * (f x * ((if x + u i ≤ L then f (x + u i) else 0) +
            (if -L ≤ x - u i then f (x - u i) else 0)))) =
          (fun x => (if x + u i ≤ L then w i * (f x * f (x + u i)) else 0) +
            (if -L ≤ x - u i then w i * (f x * f (x - u i)) else 0)) := by
      funext x
      split_ifs <;> ring
    rw [hsplit, integral_add h1 h2,
      ← setIntegral_Icc_left_eq_if L (u i) (hu i),
      ← setIntegral_Icc_right_eq_if L (u i) (hu i)]
    have hbwd_eq :
        ∫ y in Set.Icc (-L + u i) L, w i * (f y * f (y - u i)) =
          ∫ x in Set.Icc (-L) (L - u i), w i * (f x * f (x + u i)) := by
      rw [← integral_Icc_shift_eq L (u i) (fun y => w i * (f y * f (y - u i)))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [mul_comm]
    rw [hbwd_eq, ← integral_add (hprod_fwd_int i) (hprod_fwd_int i), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [Pi.add_apply]
    ring
  rw [heq]
  exact abs_translation_shift_schur_test_le L u hu w hw q hq hq_meas hrow f hf_meas hf_sq

end TranslationShiftSchurTest

end HilbertPolya
