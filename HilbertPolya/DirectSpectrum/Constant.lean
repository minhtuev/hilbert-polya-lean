import HilbertPolya.DirectSpectrum.Levels

/-!
# `HilbertPolya.DirectSpectrum.Constant`

Evaluation of the normalization constant `m_0 < xi'(1)/xi(1) < 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex Filter
open scoped Topology Classical

namespace HilbertPolya.DirectSpectrum

noncomputable def ray (n : ℕ) : ℝ := 2*(n : ℝ) + 3/2

lemma ray_ge (n : ℕ) : 1 ≤ ray n := by
  unfold ray
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma ray_top : Tendsto ray atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro n
  unfold ray
  linarith [Nat.cast_nonneg (α := ℝ) n]

noncomputable def realL (a : ℝ) : ℝ := (logDeriv xiEntire (1/2 + (a : ℂ))).re

noncomputable def rayBound : ℝ :=
  3 + ‖(1/2 : ℂ) * (Real.log Real.pi : ℂ)‖ + primeBound

lemma ray_log_bound :
    ∀ᶠ n : ℕ in atTop, |realL (ray n) - Real.log (n : ℝ) / 2| ≤ rayBound := by
  have hc := Real.tendsto_harmonic_sub_log
  filter_upwards [hc.eventually (Metric.ball_mem_nhds _ one_pos)] with n hn
  rw [Real.dist_eq] at hn
  obtain ⟨hl,hu⟩ := abs_lt.mp hn
  let z : ℂ := 1/2 + (ray n : ℂ)
  have he : z / 2 = (n : ℂ)+1 := by
    dsimp [z,ray]
    push_cast
    ring
  have hz : 2 ≤ z.re := by
    dsimp [z,ray]
    rw [show (1/2 : ℂ).re = 1/2 by simp]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₁ : 1 ≤ ‖z‖ :=
    (by linarith : 1 ≤ z.re).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have h₂ : 1 ≤ ‖z-1‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm (z-1)))
    rw [Complex.sub_re, Complex.one_re]
    linarith
  have ha : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h₁
  have hb : ‖(z-1)⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h₂
  have ⟨ha₁,ha₂⟩ := abs_le.mp ((Complex.abs_re_le_norm _).trans ha)
  have ⟨hb₁,hb₂⟩ := abs_le.mp ((Complex.abs_re_le_norm _).trans hb)
  have ⟨hp₁,hp₂⟩ := abs_le.mp ((Complex.abs_re_le_norm _).trans (prime_deriv_norm_le hz))
  have ⟨hπ₁,hπ₂⟩ := abs_le.mp (Complex.abs_re_le_norm
    ((1/2 : ℂ) * (Real.log Real.pi : ℂ)))
  have hd : ((1/2 : ℂ) * Complex.digamma (z / 2)).re =
      ((harmonic n : ℝ) - Real.eulerMascheroniConstant) / 2 := by
    rw [he, Complex.digamma_nat_add_one]
    simp [Complex.mul_re]
    ring
  change |(logDeriv xiEntire z).re - Real.log (n : ℝ)/2| ≤ rayBound
  rw [logDeriv_apply, PrimeEstimateLaplace.deriv_xiEntire_div_xiEntire (by linarith : 1 < z.re)]
  simp only [Complex.add_re, Complex.sub_re, hd, rayBound]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma ray_unbounded : Tendsto (fun n => realL (ray n)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (2*(b+rayBound))),
    ray_log_bound] with n hn hb
  linarith [(abs_le.mp hb).1]

lemma ray_scaled_zero : Tendsto (fun n => realL (ray n) / ray n) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ) / ray n) atTop (𝓝 0) := by
    simpa [Function.comp_def,ray] using
      (Real.tendsto_pow_log_div_mul_add_atTop 2 (3/2) 1 (by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have he : Tendsto (fun n => rayBound / ray n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ray_top
  have hh : Tendsto (fun n : ℕ => (realL (ray n) - Real.log (n : ℝ)/2) / ray n)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' _ _ he
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · filter_upwards [ray_log_bound] with n hn
      have h₀ : 0 ≤ ray n := zero_le_one.trans (ray_ge n)
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg h₀]
      exact div_le_div_of_nonneg_right hn h₀
  have ht := hh.add (hl.div_const 2)
  rw [zero_div,add_zero] at ht
  exact ht.congr (fun n => by ring)

lemma total_ray_zero : Tendsto (fun n => Level.total (ray n)) atTop (𝓝 0) := by
  unfold Level.total
  rw [show (0 : ℝ) = ∑' _ : Level, (0 : ℝ) by simp]
  refine tendsto_tsum_of_dominated_convergence (f := fun n => Level.term (ray n))
    (g := fun _ => (0 : ℝ)) (Level.mass_summable.mul_left 4) ?_ ?_
  · intro q
    have htop : Tendsto (fun n => (ray n)^2 + q.y^2) atTop atTop := by
      refine tendsto_atTop_mono (f := ray) ?_ ray_top
      intro n
      nlinarith [ray_ge n,sq_nonneg q.y]
    exact tendsto_const_nhds.div_atTop htop
  · exact Eventually.of_forall fun n q => by
      rw [Real.norm_eq_abs, abs_of_pos (Level.term_pos _ _)]
      exact Level.term_le (by linarith [ray_ge n]) q

/-- The paired root sum for every a ≥ 1/2. At a = 1/2 this uses the regular
completion at 1, never the endpoint of the prime series. -/
theorem scalar_identity (h : PrimeEstimate.PrimeSumEstimate) {a : ℝ} (ha : 1/2 ≤ a) :
    realL a / a = 2 * Level.total a := by
  have h₁ : Tendsto (fun n => discrepancy (ray n)) atTop (𝓝 0) := by
    have hh := ray_scaled_zero.sub (total_ray_zero.const_mul 2)
    rw [mul_zero,sub_zero] at hh
    exact hh
  have h₂ : Tendsto (fun _ : ℕ => discrepancy a) atTop (𝓝 0) :=
    h₁.congr (fun n => discrepancy_const h (by linarith [ray_ge n]) ha)
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h₂)

theorem infinite_levels (h : PrimeEstimate.PrimeSumEstimate) : Infinite Level := by
  by_contra hf
  have : Finite Level := not_infinite_iff_finite.mp hf
  let _ := Fintype.ofFinite Level
  let M : ℝ := ∑ q : Level, (q.d : ℝ)
  obtain ⟨n, hn⟩ := (ray_unbounded.eventually (eventually_gt_atTop (2*M))).exists
  have h₁ := ray_ge n
  have h₀ : 0 < ray n := zero_lt_one.trans_le h₁
  have he : realL (ray n) = 2 * Level.total (ray n) * ray n :=
    (div_eq_iff h₀.ne').mp (scalar_identity h (by linarith))
  have hb : Level.total (ray n) * ray n ≤ M := by
    rw [Level.total, tsum_fintype, Finset.sum_mul]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [Level.term, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg q.y]) (by positivity)
  linarith

lemma derivative_at_one : deriv xiEntire 1 = completedRiemannZeta₀ 1 := by
  have h₀ := (differentiable_completedZeta₀ 1).hasDerivAt
  have h₁ := hasDerivAt_id (1 : ℂ)
  have h₂ := ((h₁.mul (h₁.sub_const 1)).mul h₀).add_const 1
  have hh : HasDerivAt (fun z : ℂ => z * (z - 1) * completedRiemannZeta₀ z + 1)
      (completedRiemannZeta₀ 1) 1 := by
    simpa [id] using h₂
  exact hh.deriv

theorem total_half (h : PrimeEstimate.PrimeSumEstimate) :
    Level.total (1/2) = (completedRiemannZeta₀ 1).re := by
  have he := scalar_identity h (a := 1/2) le_rfl
  rw [realL, show (1/2 : ℂ) + ((1/2 : ℝ) : ℂ) = 1 by push_cast; ring,
    logDeriv_apply, derivative_at_one, xiEntire_one, div_one] at he
  linarith

theorem total_one (h : PrimeEstimate.PrimeSumEstimate) :
    0 < Level.total 1 ∧ Level.total 1 < 1/35 := by
  have := infinite_levels h
  obtain ⟨q⟩ := (inferInstance : Nonempty Level)
  have hsum := Level.term_summable (a := 1) (by norm_num)
  constructor
  · exact (Level.term_pos 1 q).trans_le
      (hsum.le_tsum q fun u _ => (Level.term_pos 1 u).le)
  · have he : Level.total 1 ≤ Level.total (1/2) := by
      refine hsum.tsum_le_tsum ?_ (Level.term_summable le_rfl)
      intro p
      simp only [Level.term]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
    rw [total_half h] at he
    exact he.trans_lt ((le_abs_self _).trans_lt
      ((Complex.abs_re_le_norm _).trans_lt
        (norm_completedRiemannZeta₀_lt_one_div_35 (s := 1) (by norm_num) (by norm_num))))

theorem total_one_eq_mass : Level.total 1 = ∑' q : Level, (q.d : ℝ)*q.x := by
  refine tsum_congr fun q => ?_
  simp only [Level.term, Level.x, one_pow, mul_one_div]

#print axioms scalar_identity
#print axioms infinite_levels
#print axioms total_one

end HilbertPolya.DirectSpectrum
