/-
The positive square root in PrimeJacobi §2.4, without a choice of eigenvectors.
-/
import HilbertPolya.PrimeJacobi.GradeUnitary
import HilbertPolya.PrimeJacobi.Hamiltonian

/-!
# `HilbertPolya.DirectSpectrum.Root`

Exact positive C*-algebra square-root identity (`root_of_ratio`) for `X (I - X)⁻¹` in diagonal coordinates.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped InnerProductSpace
open ContinuousLinearMap

namespace HilbertPolya.DirectSpectrum
open PrimeJacobi
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem root_of_ratio (W : E ≃ₗᵢ[ℂ] lp (fun _ : I => ℂ) 2)
    (X : E →L[ℂ] E) (t : I → ℝ) (ht : ∀ i, 0 < t i)
    {c : ℝ} (hc : c < 1) (hle : ∀ i, 1/(1+(t i)^2) ≤ c)
    (hu : IsUnit (1-X))
    (hx : ∀ f i, W (X f) i = ((1/(1+(t i)^2) : ℝ) : ℂ) * W f i) :
    IsSelfAdjoint (opSqrt (X.comp (Ring.inverse (1-X)))) ∧
    ∀ f i, W (opSqrt (X.comp (Ring.inverse (1-X))) f) i =
      ((1 / t i : ℝ) : ℂ) * W f i := by
  let y (i : I) := ((1 / t i : ℝ) : ℂ)
  have hc' : 0 < 1-c := by linarith
  have hb (i : I) : ‖y i‖ ≤ 1 / Real.sqrt (1-c) := by
    have hi := ht i
    have he := (div_le_iff₀ (by positivity : 0 < 1+(t i)^2)).mp (hle i)
    have hl : 1-c ≤ (t i)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc.le) (sq_nonneg (t i))]
    change ‖((1 / t i : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hi)]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hc')
      ((Real.sqrt_le_iff).mpr ⟨hi.le,hl⟩)
  let M := diagL2 y (1 / Real.sqrt (1-c)) (by positivity) hb
  let Y := W.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (M.comp W.toContinuousLinearEquiv.toContinuousLinearMap)
  have hY (f : E) (i : I) : W (Y f) i = y i * W f i := by
    change W (W.symm (M (W f))) i = _
    rw [W.apply_symm_apply]
    rfl
  have hpos : Y.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff_complex]
    intro f
    have he : ⟪Y f,f⟫_ℂ = ((∑' i, (1/t i)*‖W f i‖^2 : ℝ) : ℂ) := by
      rw [← W.inner_map_map,lp.inner_eq_tsum,Complex.ofReal_tsum]
      refine tsum_congr fun i => ?_
      rw [hY]
      change ⟪((1 / t i : ℝ) : ℂ) • W f i,W f i⟫_ℂ = _
      rw [inner_smul_left,Complex.conj_ofReal,inner_self_eq_norm_sq_to_K]
      push_cast
      <;> rfl
    rw [he]
    exact ⟨rfl,show (0 : ℝ) ≤ ∑' i, (1/t i)*‖W f i‖^2 from
      tsum_nonneg fun i => mul_nonneg (one_div_nonneg.mpr (ht i).le) (sq_nonneg _)⟩
  have hsq : Y * Y = X.comp (Ring.inverse (1-X)) := by
    apply ContinuousLinearMap.ext
    intro f
    let v := Ring.inverse (1-X) f
    have hf : v - X v = f := by
      change ((1-X) * Ring.inverse (1-X) : E →L[ℂ] E) f = f
      rw [Ring.mul_inverse_cancel _ hu]
      rfl
    apply W.injective
    apply lp.ext
    funext i
    change W (Y (Y f)) i = W (X v) i
    rw [hY,hY,← hf,map_sub,lp.coeFn_sub,Pi.sub_apply,hx]
    have hi := (ht i).ne'
    have hi' : (t i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
    have hd : (1 : ℂ) + (t i : ℂ)^2 ≠ 0 := by
      have ha : ((1+(t i)^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      push_cast at ha
      exact ha
    simp only [y, Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_add,Complex.ofReal_pow]
    field_simp
    <;> ring
  unfold opSqrt
  rw [CFC.sqrt_unique hsq (ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos)]
  exact ⟨hpos.isSelfAdjoint,hY⟩

#print axioms root_of_ratio
end HilbertPolya.DirectSpectrum
