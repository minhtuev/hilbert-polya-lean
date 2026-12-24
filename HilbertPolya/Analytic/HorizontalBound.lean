import Challenge
import HilbertPolya.Analytic.ZeroSummability

/-!
# `HilbertPolya.Analytic.HorizontalBound`

Horizontal contour bounds for the logarithmic derivative of the Riemann zeta function.
-/

open Complex MeasureTheory Filter Metric Set
open scoped Topology BigOperators ComplexConjugate

namespace HilbertPolya

/-! ### Part 1: Symmetry and splitting of `logDeriv completedRiemannZeta` -/

private lemma hasDerivAt_conj_of_conj {f : ℂ → ℂ} {s a : ℂ}
    (hconj : ∀ z : ℂ, f (conj z) = conj (f z))
    (hd : HasDerivAt f a s) :
    HasDerivAt f (conj a) (conj s) := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
  have h1 : Tendsto (fun t : ℂ => conj t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (Complex.continuous_conj.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun t ht => by
        simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using ht
  have h2 := (Complex.continuous_conj.tendsto a).comp (hd.comp h1)
  refine h2.congr' (eventually_nhdsWithin_of_forall fun t _ => ?_)
  simp only [Function.comp_apply, smul_eq_mul, map_mul, map_inv₀, map_sub,
    ← hconj, Complex.conj_conj, map_add]

private lemma logDeriv_completedRiemannZeta_conj {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    logDeriv completedRiemannZeta (conj s) = conj (logDeriv completedRiemannZeta s) := by
  have hd : HasDerivAt completedRiemannZeta (deriv completedRiemannZeta s) s :=
    (differentiableAt_completedZeta hs0 hs1).hasDerivAt
  have hd_conj : HasDerivAt completedRiemannZeta (conj (deriv completedRiemannZeta s)) (conj s) :=
    hasDerivAt_conj_of_conj completedRiemannZeta_conj hd
  rw [logDeriv_apply, logDeriv_apply, hd_conj.deriv, completedRiemannZeta_conj, map_div₀]

private lemma logDeriv_completedRiemannZeta_one_sub {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    logDeriv completedRiemannZeta (1 - s) = -logDeriv completedRiemannZeta s := by
  have h10 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have h11 : (1 : ℂ) - s ≠ 1 := by intro h; apply hs0; linear_combination -h
  have hcomp : completedRiemannZeta = completedRiemannZeta ∘ fun z : ℂ => 1 - z := by
    funext z
    exact (completedRiemannZeta_one_sub z).symm
  have hd1 : DifferentiableAt ℂ completedRiemannZeta (1 - s) :=
    differentiableAt_completedZeta h10 h11
  have hd2 : HasDerivAt (fun z : ℂ => (1 : ℂ) - z) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub (1 : ℂ)
  have hlog : logDeriv completedRiemannZeta s =
      logDeriv completedRiemannZeta (1 - s) * (-1) := by
    conv_lhs => rw [hcomp]
    rw [logDeriv_comp hd1 hd2.differentiableAt, hd2.deriv]
  linear_combination hlog

private lemma norm_logDeriv_completedRiemannZeta_sub_I {x t : ℝ} (ht : t ≠ 0) :
    ‖logDeriv completedRiemannZeta ((x : ℂ) - (t : ℂ) * Complex.I)‖ =
      ‖logDeriv completedRiemannZeta ((x : ℂ) + (t : ℂ) * Complex.I)‖ := by
  set s : ℂ := (x : ℂ) + (t : ℂ) * Complex.I
  have hs0 : s ≠ 0 := fun h => ht (by simpa [s] using congrArg Complex.im h)
  have hs1 : s ≠ 1 := fun h => ht (by simpa [s] using congrArg Complex.im h)
  have hconj : conj s = (x : ℂ) - (t : ℂ) * Complex.I := by
    simp [s, sub_eq_add_neg]
  rw [← hconj, logDeriv_completedRiemannZeta_conj hs0 hs1, Complex.norm_conj]

private lemma norm_logDeriv_completedRiemannZeta_reflect_re {x t : ℝ} (ht : t ≠ 0) :
    ‖logDeriv completedRiemannZeta ((x : ℂ) + (t : ℂ) * Complex.I)‖ =
      ‖logDeriv completedRiemannZeta (((1 - x : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
  set s : ℂ := (x : ℂ) + (t : ℂ) * Complex.I
  have hs0 : s ≠ 0 := fun h => ht (by simpa [s] using congrArg Complex.im h)
  have hs1 : s ≠ 1 := fun h => ht (by simpa [s] using congrArg Complex.im h)
  have h1s : (1 : ℂ) - s = ((1 - x : ℝ) : ℂ) - (t : ℂ) * Complex.I := by
    simp [s]; ring
  calc
    ‖logDeriv completedRiemannZeta s‖
      = ‖-logDeriv completedRiemannZeta s‖ := (norm_neg _).symm
    _ = ‖logDeriv completedRiemannZeta (1 - s)‖ := by
        rw [logDeriv_completedRiemannZeta_one_sub hs0 hs1]
    _ = ‖logDeriv completedRiemannZeta (((1 - x : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖ := by
        rw [h1s]
    _ = ‖logDeriv completedRiemannZeta (((1 - x : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
        norm_logDeriv_completedRiemannZeta_sub_I ht

private lemma logDeriv_completedRiemannZeta_eq_split {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    (hζ1 : riemannZeta₁ s ≠ 0) :
    logDeriv completedRiemannZeta s =
      -(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma (s / 2) -
        (s - 1)⁻¹ + logDeriv riemannZeta₁ s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hγ_arg : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m h
    have hre := congrArg Complex.re h
    simp only [div_ofNat_re, neg_re, natCast_re] at hre
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hU_open : IsOpen ({z : ℂ | 0 < z.re} \ {1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hsU : s ∈ ({z : ℂ | 0 < z.re} \ {1}) := ⟨hs, hs1⟩
  have hev : completedRiemannZeta =ᶠ[𝓝 s]
      fun z : ℂ => ((Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2)) *
        ((z - 1)⁻¹ * riemannZeta₁ z) := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds hsU) fun z hz => ?_
    have hz0 : z ≠ 0 := fun h => by have := hz.1; simp [h] at this
    have hz1 : z ≠ 1 := hz.2
    have hΓℝ_ne : Gammaℝ z ≠ 0 := Gammaℝ_ne_zero_of_re_pos hz.1
    have h1 := riemannZeta_def_of_ne_zero hz0
    have h2 : completedRiemannZeta z = Gammaℝ z * riemannZeta z := by
      rw [h1, mul_div_cancel₀ _ hΓℝ_ne]
    rw [h2, Gammaℝ_def, riemannZeta_eq_inv_sub_mul hz1]
  rw [(logDeriv_congr_nhds hev).eq_of_nhds]
  have hcpow_ne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    simp [cpow_eq_zero_iff, hpi_ne]
  have hΓ_ne : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero hγ_arg
  have hsub_ne : (s - 1)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hs1)
  have hd_arg : HasDerivAt (fun z : ℂ => -z / 2) (-(1 / 2 : ℂ)) s := by
    have h1 : HasDerivAt (fun z : ℂ => -z) (-1 : ℂ) s := (hasDerivAt_id s).neg
    have h2 : HasDerivAt (fun z : ℂ => -z / 2) ((-1 : ℂ) / 2) s := h1.div_const (2 : ℂ)
    rwa [neg_div] at h2
  have hd_cpow : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      ((Real.pi : ℂ) ^ (-s / 2) * Complex.log (Real.pi : ℂ) * (-(1 / 2 : ℂ))) s :=
    hd_arg.const_cpow (Or.inl hpi_ne)
  have hd_half : HasDerivAt (fun z : ℂ => z / 2) (1 / 2 : ℂ) s := by
    simpa using (hasDerivAt_id s).div_const (2 : ℂ)
  have hd_Γ : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s :=
    (Complex.differentiableAt_Gamma (s / 2) hγ_arg).comp s hd_half.differentiableAt
  have hd_inv : DifferentiableAt ℂ (fun z : ℂ => (z - 1)⁻¹) s :=
    (differentiableAt_id.sub (differentiableAt_const (1 : ℂ))).inv (sub_ne_zero.mpr hs1)
  have hd_ζ1 : DifferentiableAt ℂ riemannZeta₁ s := differentiable_riemannZeta₁ s
  rw [logDeriv_fun_mul
      (f := fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2))
      (g := fun z : ℂ => (z - 1)⁻¹ * riemannZeta₁ z) s
      (mul_ne_zero hcpow_ne hΓ_ne) (mul_ne_zero hsub_ne hζ1)
      (hd_cpow.differentiableAt.mul hd_Γ) (hd_inv.mul hd_ζ1),
    logDeriv_fun_mul
      (f := fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      (g := fun z : ℂ => Complex.Gamma (z / 2)) s
      hcpow_ne hΓ_ne hd_cpow.differentiableAt hd_Γ,
    logDeriv_fun_mul
      (f := fun z : ℂ => (z - 1)⁻¹)
      (g := riemannZeta₁) s
      hsub_ne hζ1 hd_inv hd_ζ1]
  have hlog_cpow : logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s =
      -(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) := by
    rw [logDeriv_apply, hd_cpow.deriv, mul_assoc, mul_div_cancel_left₀ _ hcpow_ne,
      ← Complex.ofReal_log Real.pi_pos.le]
    ring
  have hlog_Γ : logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) s =
      (1 / 2 : ℂ) * Complex.digamma (s / 2) :=
    hd_half.logDeriv_Gamma hγ_arg
  have hlog_inv : logDeriv (fun z : ℂ => (z - 1)⁻¹) s = -(s - 1)⁻¹ := by
    have h1 : HasDerivAt (fun z : ℂ => z - (1 : ℂ)) 1 s := by
      simpa using (hasDerivAt_id s).sub_const (1 : ℂ)
    have hd : HasDerivAt (fun z : ℂ => (z - 1)⁻¹) (-1 / (s - 1) ^ 2) s :=
      h1.inv (sub_ne_zero.mpr hs1)
    rw [logDeriv_apply, hd.deriv]
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hne]
  rw [hlog_cpow, hlog_Γ, hlog_inv]
  ring

/-! ### Part 2: Elementary Digamma series and linear bound on `Re s ≥ 1/4` -/

private lemma gamma_sub_gammaSeq_eq_integral {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    Complex.Gamma s - Complex.GammaSeq s n =
      ∫ x in Set.Ioi (0 : ℝ),
        (((Real.exp (-x) - Set.indicator (Set.Ioc (0 : ℝ) (n : ℝ))
          (fun t : ℝ => (1 - t / (n : ℝ)) ^ n) x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral,
    Complex.GammaSeq_eq_approx_Gamma_integral hs hn]
  have h1 : Integrable (fun x : ℝ => (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hdom := Real.GammaIntegral_convergent hs
    refine hdom.mono' ?_ ?_
    · have hcont : ContinuousOn (fun x : ℝ => (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1))
          (Set.Ioi (0 : ℝ)) := by
        refine (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp continuous_neg)).continuousOn.mul ?_
        exact Complex.continuous_ofReal.continuousOn.cpow_const fun x hx => Or.inl (by simpa using hx)
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]
  have h2 : Integrable (Set.indicator (Set.Ioc (0 : ℝ) (n : ℝ))
      (fun x : ℝ => (((1 - x / (n : ℝ)) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    rw [integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
      Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self, ← IntegrableOn,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ n)]
    apply IntervalIntegrable.continuousOn_mul
    · refine intervalIntegral.intervalIntegrable_cpow' ?_
      rw [Complex.sub_re, Complex.one_re]
      linarith
    · fun_prop
  have hseq_eq : (∫ x in (0 : ℝ)..(n : ℝ), (((1 - x / (n : ℝ)) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) =
      ∫ x in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioc (0 : ℝ) (n : ℝ))
        (fun x : ℝ => (((1 - x / (n : ℝ)) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) x := by
    rw [MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ n)]
  rw [hseq_eq, ← MeasureTheory.integral_sub h1 h2]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  by_cases hx : x ∈ Set.Ioc (0 : ℝ) (n : ℝ)
  · simp [hx, sub_mul]
  · simp [hx]

private lemma norm_gamma_sub_gammaSeq_le_real {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {s : ℂ} (hsa : a ≤ s.re) (hsb : s.re ≤ b) {n : ℕ} (hn : n ≠ 0) :
    ‖Complex.Gamma s - Complex.GammaSeq s n‖ ≤
      (Complex.Gamma (a : ℂ) - Complex.GammaSeq (a : ℂ) n).re +
        (Complex.Gamma (b : ℂ) - Complex.GammaSeq (b : ℂ) n).re := by
  have hs : 0 < s.re := lt_of_lt_of_le ha hsa
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let w : ℝ → ℝ := fun x =>
    Real.exp (-x) - Set.indicator (Set.Ioc (0 : ℝ) (n : ℝ)) (fun t : ℝ => (1 - t / (n : ℝ)) ^ n) x
  have hw_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ w x := by
    intro x hx
    dsimp only [w]
    by_cases hxn : x ≤ (n : ℝ)
    · have hmem : x ∈ Set.Ioc (0 : ℝ) (n : ℝ) := ⟨hx, hxn⟩
      rw [Set.indicator_of_mem hmem]
      linarith [Real.one_sub_div_pow_le_exp_neg hxn]
    · have hnot : x ∉ Set.Ioc (0 : ℝ) (n : ℝ) := fun h => hxn h.2
      rw [Set.indicator_of_notMem hnot]
      linarith [Real.exp_pos (-x)]
  have hw_le : ∀ x ∈ Set.Ioi (0 : ℝ), w x ≤ Real.exp (-x) := by
    intro x hx
    dsimp only [w]
    by_cases hxn : x ≤ (n : ℝ)
    · have hmem : x ∈ Set.Ioc (0 : ℝ) (n : ℝ) := ⟨hx, hxn⟩
      rw [Set.indicator_of_mem hmem]
      have h0 : 0 ≤ (1 - x / (n : ℝ)) ^ n :=
        pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hxn (by positivity))) _
      linarith
    · have hnot : x ∉ Set.Ioc (0 : ℝ) (n : ℝ) := fun h => hxn h.2
      rw [Set.indicator_of_notMem hnot]
      linarith
  have hw_meas : Measurable w := by
    refine (Real.continuous_exp.comp continuous_neg).measurable.sub ?_
    exact (by fun_prop : Continuous (fun t : ℝ => (1 - t / (n : ℝ)) ^ n)).measurable.indicator
      measurableSet_Ioc
  have hreal_int : ∀ c : ℝ, 0 < c →
      IntegrableOn (fun x : ℝ => w x * x ^ (c - 1)) (Set.Ioi (0 : ℝ)) := by
    intro c hc
    refine (Real.GammaIntegral_convergent hc).mono' ?_ ?_
    · exact (hw_meas.mul (measurable_id.pow_const (c - 1))).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
      have hwn := hw_nonneg x hx
      have hwl := hw_le x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hwn (Real.rpow_nonneg hx.le _))]
      exact mul_le_mul_of_nonneg_right hwl (Real.rpow_nonneg hx.le _)
  have hreal_eq : ∀ c : ℝ, 0 < c →
      (Complex.Gamma (c : ℂ) - Complex.GammaSeq (c : ℂ) n).re =
        ∫ x in Set.Ioi (0 : ℝ), w x * x ^ (c - 1) := by
    intro c hc
    have hc' : 0 < ((c : ℂ)).re := by simpa using hc
    rw [gamma_sub_gammaSeq_eq_integral hc' hn]
    have hcongr : ∫ x in Set.Ioi (0 : ℝ), (w x : ℂ) * (x : ℂ) ^ ((c : ℂ) - 1) =
        ∫ x in Set.Ioi (0 : ℝ), ((w x * x ^ (c - 1) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [show (c : ℂ) - 1 = ((c - 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hx.le, Complex.ofReal_mul]
    have hofR : (∫ x in Set.Ioi (0 : ℝ), ((w x * x ^ (c - 1) : ℝ) : ℂ)) =
        ((∫ x in Set.Ioi (0 : ℝ), w x * x ^ (c - 1) : ℝ) : ℂ) := integral_ofReal
    rw [hcongr, hofR, Complex.ofReal_re]
  have hnorm_le : ∀ x ∈ Set.Ioi (0 : ℝ),
      ‖(w x : ℂ) * (x : ℂ) ^ (s - 1)‖ ≤ w x * x ^ (a - 1) + w x * x ^ (b - 1) := by
    intro x hx
    have hwn := hw_nonneg x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwn,
      Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hwn
    rcases le_total x 1 with hx1 | hx1
    · have h1 : x ^ (s.re - 1) ≤ x ^ (a - 1) :=
        Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
      linarith [Real.rpow_nonneg hx.le (b - 1)]
    · have h1 : x ^ (s.re - 1) ≤ x ^ (b - 1) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      linarith [Real.rpow_nonneg hx.le (a - 1)]
  have hdom : IntegrableOn (fun x : ℝ => w x * x ^ (a - 1) + w x * x ^ (b - 1))
      (Set.Ioi (0 : ℝ)) := (hreal_int a ha).add (hreal_int b hb)
  have hint_norm : IntegrableOn (fun x : ℝ => ‖(w x : ℂ) * (x : ℂ) ^ (s - 1)‖)
      (Set.Ioi (0 : ℝ)) := by
    refine hdom.mono' ?_ ?_
    · have hc2 : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (s - 1)) (Set.Ioi (0 : ℝ)) :=
        Complex.continuous_ofReal.continuousOn.cpow_const fun x hx => Or.inl (by simpa using hx)
      exact ((Complex.continuous_ofReal.measurable.comp hw_meas).aestronglyMeasurable.mul
        (hc2.aestronglyMeasurable measurableSet_Ioi)).norm
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact hnorm_le x hx
  rw [gamma_sub_gammaSeq_eq_integral hs hn, hreal_eq a ha, hreal_eq b hb,
    ← MeasureTheory.integral_add (hreal_int a ha) (hreal_int b hb)]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on hint_norm hdom measurableSet_Ioi hnorm_le)

private lemma tendstoLocallyUniformlyOn_gammaSeq :
    TendstoLocallyUniformlyOn (fun n : ℕ => fun z : ℂ => Complex.GammaSeq z n)
      Complex.Gamma atTop {z : ℂ | 0 < z.re} := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [TendstoUniformlyOn]
  obtain ⟨za, hzaK, hza_min⟩ := hK.exists_isMinOn hKne Complex.continuous_re.continuousOn
  obtain ⟨zb, hzbK, hzb_max⟩ := hK.exists_isMaxOn hKne Complex.continuous_re.continuousOn
  set a : ℝ := za.re
  set b : ℝ := zb.re
  have ha : 0 < a := hKU hzaK
  have hab : a ≤ b := hza_min hzbK
  have htend_re : Tendsto
      (fun n : ℕ => (Complex.Gamma (a : ℂ) - Complex.GammaSeq (a : ℂ) n).re +
        (Complex.Gamma (b : ℂ) - Complex.GammaSeq (b : ℂ) n).re)
      atTop (𝓝 0) := by
    have ha_t : Tendsto (fun n : ℕ => (Complex.Gamma (a : ℂ) - Complex.GammaSeq (a : ℂ) n).re)
        atTop (𝓝 0) := by
      have h1 := (Complex.GammaSeq_tendsto_Gamma (a : ℂ)).const_sub (Complex.Gamma (a : ℂ))
      rw [sub_self] at h1
      exact (Complex.continuous_re.tendsto (0 : ℂ)).comp h1
    have hb_t : Tendsto (fun n : ℕ => (Complex.Gamma (b : ℂ) - Complex.GammaSeq (b : ℂ) n).re)
        atTop (𝓝 0) := by
      have h1 := (Complex.GammaSeq_tendsto_Gamma (b : ℂ)).const_sub (Complex.Gamma (b : ℂ))
      rw [sub_self] at h1
      exact (Complex.continuous_re.tendsto (0 : ℂ)).comp h1
    simpa using ha_t.add hb_t
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hev := (Metric.tendsto_atTop.mp htend_re) ε hε
  obtain ⟨N, hN⟩ := hev
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn z hz
  have hn1 : n ≠ 0 := by have : 1 ≤ n := le_trans (le_max_right N 1) hn; omega
  have hle := norm_gamma_sub_gammaSeq_le_real ha hab (hza_min hz) (hzb_max hz) hn1
  have hsmall := hN n (le_trans (le_max_left N 1) hn)
  rw [Real.dist_eq, sub_zero] at hsmall
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (hle.trans (le_abs_self _)) hsmall

private lemma analyticAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℂ → ℂ} {w : ℂ} (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) w) :
    AnalyticAt ℂ (fun z => ∏ i ∈ s, f i z) w := by
  induction s using Finset.induction_on with
  | empty => simpa using analyticAt_const
  | insert a t hat ih =>
    have h1 : (fun z => ∏ i ∈ insert a t, f i z) = fun z => f a z * ∏ i ∈ t, f i z := by
      funext z; exact Finset.prod_insert hat
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma logDeriv_gammaSeq_eq {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    logDeriv (fun z : ℂ => Complex.GammaSeq z n) s =
      (Real.log (n : ℝ) : ℂ) - ∑ j ∈ Finset.range (n + 1), (s + (j : ℂ))⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn_ne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
  have hfac_ne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hterm_ne : ∀ j ∈ Finset.range (n + 1), s + (j : ℂ) ≠ 0 := by
    intro j _ h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hprod_ne : (∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hterm_ne
  have hcpow_ne : (n : ℂ) ^ s ≠ 0 := by simp [cpow_eq_zero_iff, hn_ne]
  have hd_cpow : HasDerivAt (fun z : ℂ => (n : ℂ) ^ z) ((n : ℂ) ^ s * Complex.log (n : ℂ)) s := by
    simpa using (hasDerivAt_id s).const_cpow (Or.inl hn_ne)
  have hd_prod : DifferentiableAt ℂ (fun z : ℂ => ∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) s :=
    (analyticAt_finset_prod (Finset.range (n + 1)) fun j _ =>
      analyticAt_id.add analyticAt_const).differentiableAt
  unfold Complex.GammaSeq
  rw [logDeriv_fun_div
      (f := fun z : ℂ => (n : ℂ) ^ z * (Nat.factorial n : ℂ))
      (g := fun z : ℂ => ∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) s
      (mul_ne_zero hcpow_ne hfac_ne) hprod_ne
      (hd_cpow.differentiableAt.mul (differentiableAt_const _)) hd_prod,
    logDeriv_mul_const s (Nat.factorial n : ℂ) hfac_ne]
  have h1 : logDeriv (fun z : ℂ => (n : ℂ) ^ z) s = (Real.log (n : ℝ) : ℂ) := by
    rw [logDeriv_apply, hd_cpow.deriv, mul_div_cancel_left₀ _ hcpow_ne,
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
  have h2 : logDeriv (fun z : ℂ => ∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) s =
      ∑ j ∈ Finset.range (n + 1), (s + (j : ℂ))⁻¹ := by
    rw [logDeriv_fun_prod (s := Finset.range (n + 1)) (f := fun j : ℕ => fun z : ℂ => z + (j : ℂ))
      hterm_ne (fun j _ => differentiableAt_id.add (differentiableAt_const (j : ℂ)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd : HasDerivAt (fun z : ℂ => z + (j : ℂ)) 1 s := by
      simpa using (hasDerivAt_id s).add_const (j : ℂ)
    rw [logDeriv_apply, hd.deriv, one_div]
  rw [h1, h2]

private lemma digamma_eq_series {s : ℂ} (hs : 0 < s.re) :
    Complex.digamma s =
      -(Real.eulerMascheroniConstant : ℂ) - s⁻¹ +
        ∑' k : ℕ, s / (((k + 1 : ℕ) : ℂ) * (s + ((k + 1 : ℕ) : ℂ))) := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : ∀ᶠ n : ℕ in atTop,
      DifferentiableOn ℂ (fun z : ℂ => Complex.GammaSeq z n) {z : ℂ | 0 < z.re} := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn z hz
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hprod_ne : (∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ h => ?_
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
      have hz' : 0 < z.re := hz
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hd1 : DifferentiableAt ℂ (fun w : ℂ => (n : ℂ) ^ w * (Nat.factorial n : ℂ)) z :=
      (differentiableAt_id.const_cpow (Or.inl hn_ne)).mul (differentiableAt_const _)
    have hd2 : DifferentiableAt ℂ (fun w : ℂ => ∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))) z :=
      (analyticAt_finset_prod (Finset.range (n + 1)) fun j _ =>
        analyticAt_id.add analyticAt_const).differentiableAt
    exact (hd1.div hd2 hprod_ne).differentiableWithinAt
  have hΓ_ne : Complex.Gamma s ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m h => ?_
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have htend1 : Tendsto (fun n : ℕ => logDeriv (fun z : ℂ => Complex.GammaSeq z n) s)
      atTop (𝓝 (Complex.digamma s)) :=
    Complex.logDeriv_tendsto hU hs tendstoLocallyUniformlyOn_gammaSeq hdiff hΓ_ne
  -- Summability of the series `∑' k, s / ((k + 1) * (s + k + 1))`.
  have hsum_term : Summable (fun k : ℕ =>
      s / (((k + 1 : ℕ) : ℂ) * (s + ((k + 1 : ℕ) : ℂ)))) := by
    have hdom : Summable (fun k : ℕ => ‖s‖ * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
      (hasSum_zeta_two.summable.comp_injective fun _ _ h => Nat.succ.inj h).mul_left ‖s‖
    refine Summable.of_norm_bounded hdom fun k => ?_
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hsk_ge : ((k + 1 : ℕ) : ℝ) ≤ ‖s + ((k + 1 : ℕ) : ℂ)‖ := by
      have hre : (s + ((k + 1 : ℕ) : ℂ)).re = s.re + ((k + 1 : ℕ) : ℝ) := by simp
      calc
        ((k + 1 : ℕ) : ℝ) ≤ s.re + ((k + 1 : ℕ) : ℝ) := by linarith
        _ = (s + ((k + 1 : ℕ) : ℂ)).re := hre.symm
        _ ≤ |(s + ((k + 1 : ℕ) : ℂ)).re| := le_abs_self _
        _ ≤ ‖s + ((k + 1 : ℕ) : ℂ)‖ := Complex.abs_re_le_norm _
    rw [norm_div, norm_mul, Complex.norm_natCast, mul_one_div]
    have hmul_ge : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * ‖s + ((k + 1 : ℕ) : ℂ)‖ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hsk_ge hk_pos.le
    exact div_le_div_of_nonneg_left (norm_nonneg s) (sq_pos_of_pos hk_pos) hmul_ge
  -- Rewrite the `n`-th logarithmic derivative for `n ≥ 1`.
  have hrew : ∀ n : ℕ, n ≠ 0 →
      logDeriv (fun z : ℂ => Complex.GammaSeq z n) s =
        -((((harmonic n : ℝ) - Real.log (n : ℝ)) : ℝ) : ℂ) - s⁻¹ +
          ∑ k ∈ Finset.range n, s / (((k + 1 : ℕ) : ℂ) * (s + ((k + 1 : ℕ) : ℂ))) := by
    intro n hn
    rw [logDeriv_gammaSeq_eq hs hn, Finset.sum_range_succ', Nat.cast_zero, add_zero]
    have hharm : ((harmonic n : ℝ) : ℂ) = ∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℂ))⁻¹ := by
      rw [harmonic]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hdiff_sum :
        ∑ k ∈ Finset.range n, ((((k + 1 : ℕ) : ℂ))⁻¹ - (s + ((k + 1 : ℕ) : ℂ))⁻¹) =
          ∑ k ∈ Finset.range n, s / (((k + 1 : ℕ) : ℂ) * (s + ((k + 1 : ℕ) : ℂ))) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hsk_ne : s + ((k + 1 : ℕ) : ℂ) ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
      field_simp [hk_ne, hsk_ne]
      ring
    rw [Complex.ofReal_sub, hharm, ← hdiff_sum, Finset.sum_sub_distrib]
    ring
  have htend2 : Tendsto (fun n : ℕ =>
      -((((harmonic n : ℝ) - Real.log (n : ℝ)) : ℝ) : ℂ) - s⁻¹ +
        ∑ k ∈ Finset.range n, s / (((k + 1 : ℕ) : ℂ) * (s + ((k + 1 : ℕ) : ℂ))))
      atTop (𝓝 (-(Real.eulerMascheroniConstant : ℂ) - s⁻¹ +
        ∑' k : ℕ, s / (((k + 1 : ℕ) : ℂ) * (s + ((k + 1 : ℕ) : ℂ))))) := by
    have h1 : Tendsto (fun n : ℕ => -((((harmonic n : ℝ) - Real.log (n : ℝ)) : ℝ) : ℂ))
        atTop (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) :=
      ((Complex.continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log).neg
    have h2 : Tendsto (fun n : ℕ =>
        ∑ k ∈ Finset.range n, s / (((k + 1 : ℕ) : ℂ) * (s + ((k + 1 : ℕ) : ℂ))))
        atTop (𝓝 (∑' k : ℕ, s / (((k + 1 : ℕ) : ℂ) * (s + ((k + 1 : ℕ) : ℂ))))) :=
      hsum_term.hasSum.tendsto_sum_nat
    exact (h1.sub tendsto_const_nhds).add h2
  have htend1' : Tendsto (fun n : ℕ =>
      -((((harmonic n : ℝ) - Real.log (n : ℝ)) : ℝ) : ℂ) - s⁻¹ +
        ∑ k ∈ Finset.range n, s / (((k + 1 : ℕ) : ℂ) * (s + ((k + 1 : ℕ) : ℂ))))
      atTop (𝓝 (Complex.digamma s)) := by
    refine htend1.congr' ?_
    filter_upwards [Filter.eventually_ne_atTop 0] with n hn using hrew n hn
  exact tendsto_nhds_unique htend1' htend2

private lemma norm_digamma_le_of_re_ge {s : ℂ} (hs : (1 / 4 : ℝ) ≤ s.re) :
    ‖Complex.digamma s‖ ≤ |Real.eulerMascheroniConstant| + 4 + (Real.pi ^ 2 / 6) * ‖s‖ := by
  have hs0 : 0 < s.re := lt_of_lt_of_le (by norm_num) hs
  rw [digamma_eq_series hs0]
  have hnorm_s : (1 / 4 : ℝ) ≤ ‖s‖ :=
    hs.trans ((le_abs_self s.re).trans (Complex.abs_re_le_norm s))
  have hinv : ‖s⁻¹‖ ≤ 4 := by
    rw [norm_inv, inv_le_iff_one_le_mul₀ (by linarith : (0 : ℝ) < ‖s‖)]
    linarith
  have hdom : Summable (fun k : ℕ => ‖s‖ * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
    (hasSum_zeta_two.summable.comp_injective fun _ _ h => Nat.succ.inj h).mul_left ‖s‖
  have hterm_le : ∀ k : ℕ,
      ‖s / (((k + 1 : ℕ) : ℂ) * (s + ((k + 1 : ℕ) : ℂ)))‖ ≤
        ‖s‖ * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    intro k
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hsk_ge : ((k + 1 : ℕ) : ℝ) ≤ ‖s + ((k + 1 : ℕ) : ℂ)‖ := by
      have hre : (s + ((k + 1 : ℕ) : ℂ)).re = s.re + ((k + 1 : ℕ) : ℝ) := by simp
      calc
        ((k + 1 : ℕ) : ℝ) ≤ s.re + ((k + 1 : ℕ) : ℝ) := by linarith
        _ = (s + ((k + 1 : ℕ) : ℂ)).re := hre.symm
        _ ≤ |(s + ((k + 1 : ℕ) : ℂ)).re| := le_abs_self _
        _ ≤ ‖s + ((k + 1 : ℕ) : ℂ)‖ := Complex.abs_re_le_norm _
    rw [norm_div, norm_mul, Complex.norm_natCast, mul_one_div]
    have hmul_ge : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * ‖s + ((k + 1 : ℕ) : ℂ)‖ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hsk_ge hk_pos.le
    exact div_le_div_of_nonneg_left (norm_nonneg s) (sq_pos_of_pos hk_pos) hmul_ge
  have hsum_norm : Summable (fun k : ℕ =>
      ‖s / (((k + 1 : ℕ) : ℂ) * (s + ((k + 1 : ℕ) : ℂ)))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hdom
  have hzeta2_val : (∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) = Real.pi ^ 2 / 6 := by
    have h0 := hasSum_zeta_two.summable.tsum_eq_zero_add
    rw [hasSum_zeta_two.tsum_eq] at h0
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
      zero_add] at h0
    exact h0.symm
  have htsum_le :
      ‖∑' k : ℕ, s / (((k + 1 : ℕ) : ℂ) * (s + ((k + 1 : ℕ) : ℂ)))‖ ≤
        (Real.pi ^ 2 / 6) * ‖s‖ := by
    calc
      ‖∑' k : ℕ, s / (((k + 1 : ℕ) : ℂ) * (s + ((k + 1 : ℕ) : ℂ)))‖
        ≤ ∑' k : ℕ, ‖s / (((k + 1 : ℕ) : ℂ) * (s + ((k + 1 : ℕ) : ℂ)))‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k : ℕ, ‖s‖ * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) :=
          hsum_norm.tsum_le_tsum hterm_le hdom
      _ = ‖s‖ * ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := tsum_mul_left
      _ = (Real.pi ^ 2 / 6) * ‖s‖ := by rw [hzeta2_val]; ring
  calc
    ‖-(Real.eulerMascheroniConstant : ℂ) - s⁻¹ +
        ∑' k : ℕ, s / (((k + 1 : ℕ) : ℂ) * (s + ((k + 1 : ℕ) : ℂ)))‖
      ≤ ‖-(Real.eulerMascheroniConstant : ℂ) - s⁻¹‖ +
          ‖∑' k : ℕ, s / (((k + 1 : ℕ) : ℂ) * (s + ((k + 1 : ℕ) : ℂ)))‖ :=
        norm_add_le _ _
    _ ≤ (‖-(Real.eulerMascheroniConstant : ℂ)‖ + ‖s⁻¹‖) + (Real.pi ^ 2 / 6) * ‖s‖ := by
        gcongr
        exact norm_sub_le _ _
    _ = |Real.eulerMascheroniConstant| + ‖s⁻¹‖ + (Real.pi ^ 2 / 6) * ‖s‖ := by
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |Real.eulerMascheroniConstant| + 4 + (Real.pi ^ 2 / 6) * ‖s‖ := by linarith

/-! ### Part 3: Center lower bound and closed-ball upper bound for `riemannZeta₁` -/

private lemma norm_riemannZeta₁_ge_quarter_of_re_eq_two {c : ℂ} (hcre : c.re = 2) :
    (1 / 4 : ℝ) ≤ ‖riemannZeta₁ c‖ := by
  have hc_gt1 : 1 < c.re := by linarith
  have hc_ne1 : c ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hcre] at this
  have hζ1 : riemannZeta₁ c = (c - 1) * riemannZeta c := by
    have h := riemannZeta_eq_inv_sub_mul hc_ne1
    have hsub : c - 1 ≠ 0 := sub_ne_zero.mpr hc_ne1
    rw [h, ← mul_assoc, mul_inv_cancel₀ hsub, one_mul]
  have hc1_ge : (1 : ℝ) ≤ ‖c - 1‖ := by
    calc
      (1 : ℝ) = |(c - 1).re| := by simp [hcre]; norm_num
      _ ≤ ‖c - 1‖ := Complex.abs_re_le_norm _
  have hsum_c : Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ c) := by
    have h0 : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ c) :=
      Complex.summable_one_div_nat_cpow.mpr hc_gt1
    exact (h0.comp_injective fun _ _ h => Nat.succ.inj h).congr fun n => by simp
  have hsplit : riemannZeta c = 1 + ∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) + 1 : ℂ) ^ c := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hc_gt1, hsum_c.tsum_eq_zero_add]
    simp
  have htail_norm :
      ‖∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) + 1 : ℂ) ^ c‖ ≤
        ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
    have hsum_real : Summable (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) :=
      hasSum_zeta_two.summable.comp_injective fun _ _ h => by omega
    have hnorm_eq : ∀ n : ℕ,
        ‖(1 : ℂ) / ((n + 1 : ℕ) + 1 : ℂ) ^ c‖ = (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
      intro n
      have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hcast : (((n + 1 : ℕ) + 1 : ℂ)) = (((n + 2 : ℕ) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos, hcre]
      norm_cast
    calc
      ‖∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) + 1 : ℂ) ^ c‖
        ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n + 1 : ℕ) + 1 : ℂ) ^ c‖ :=
          norm_tsum_le_tsum_norm (hsum_real.congr fun n => (hnorm_eq n).symm)
      _ = ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 := tsum_congr hnorm_eq
  have htail_val : (∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) = Real.pi ^ 2 / 6 - 1 := by
    have h0 := hasSum_zeta_two.summable
    have h1 := h0.tsum_eq_zero_add
    have hsum1 : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      h0.comp_injective fun _ _ h => Nat.succ.inj h
    have h2 := hsum1.tsum_eq_zero_add
    rw [hasSum_zeta_two.tsum_eq] at h1
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
      zero_add] at h1
    simp only [Nat.cast_add, Nat.cast_one, zero_add, one_pow, div_one] at h2
    have hshift : (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1 + 1) ^ 2) =
        ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
      refine tsum_congr fun n => ?_
      push_cast; ring_nf
    push_cast at h1
    linarith
  have hpi_le : Real.pi ^ 2 / 6 - 1 ≤ 3 / 4 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi0 : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hζ_ge : (1 / 4 : ℝ) ≤ ‖riemannZeta c‖ := by
    have htri : ‖(1 : ℂ)‖ ≤
        ‖1 + ∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) + 1 : ℂ) ^ c‖ +
          ‖∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) + 1 : ℂ) ^ c‖ := by
      simpa [add_sub_cancel_right] using
        norm_sub_le (1 + ∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) + 1 : ℂ) ^ c)
          (∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) + 1 : ℂ) ^ c)
    rw [norm_one] at htri
    rw [hsplit]
    linarith
  rw [hζ1, norm_mul]
  calc
    (1 / 4 : ℝ) = 1 * (1 / 4) := by ring
    _ ≤ ‖c - 1‖ * ‖riemannZeta c‖ :=
      mul_le_mul hc1_ge hζ_ge (by positivity) (norm_nonneg _)

private lemma norm_riemannZeta₁_le_on_closedBall (n : ℕ) {w : ℂ}
    (hw : w ∈ Metric.closedBall (0 : ℂ) (19 / 10 : ℝ)) :
    ‖riemannZeta₁ (((2 : ℂ) + (((n : ℝ) + 5 / 2 : ℝ) : ℂ) * Complex.I) + w)‖ ≤
      12 * ((n : ℝ) + 8) ^ 2 := by
  set c : ℂ := (2 : ℂ) + (((n : ℝ) + 5 / 2 : ℝ) : ℂ) * Complex.I
  set z : ℂ := c + w
  have hw_norm : ‖w‖ ≤ 19 / 10 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have hre : (1 / 10 : ℝ) ≤ z.re := by
    have hcre : c.re = 2 := by simp [c]
    have habs : |w.re| ≤ 19 / 10 := (Complex.abs_re_le_norm w).trans hw_norm
    have hzre : z.re = 2 + w.re := by simp [z, hcre]
    linarith [(abs_le.mp habs).1]
  have hc_norm : ‖c‖ ≤ (n : ℝ) + 9 / 2 := by
    calc
      ‖c‖ ≤ ‖(2 : ℂ)‖ + ‖(((n : ℝ) + 5 / 2 : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = 2 + |(n : ℝ) + 5 / 2| := by
        rw [Complex.norm_ofNat, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
      _ = (n : ℝ) + 9 / 2 := by
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 5 / 2)]
        ring
  have hz_norm : ‖z‖ ≤ (n : ℝ) + 7 := by
    calc
      ‖z‖ ≤ ‖c‖ + ‖w‖ := norm_add_le c w
      _ ≤ (n : ℝ) + 9 / 2 + 19 / 10 := by linarith
      _ ≤ (n : ℝ) + 7 := by linarith
  have hz1_norm : ‖z - 1‖ ≤ (n : ℝ) + 8 := by
    have htri : ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le z 1
    rw [norm_one] at htri
    linarith
  have hbound := norm_riemannZeta₁_le_of_re_ge hre
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmul : ‖z - 1‖ * (1 + 10 * ‖z‖) ≤ ((n : ℝ) + 8) * (1 + 10 * ((n : ℝ) + 7)) :=
    mul_le_mul hz1_norm (by linarith) (by positivity) (by positivity)
  nlinarith

/-! ### Part 4: Borel–Carathéodory logarithmic derivative bound on a disk -/

private lemma norm_logDeriv_le_of_nonvanishing_ball {g : ℂ → ℂ} {M : ℝ}
    (hM : 1 ≤ M)
    (hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) (9 / 5 : ℝ)))
    (hg_ne : ∀ z ∈ Metric.ball (0 : ℂ) (9 / 5 : ℝ), g z ≠ 0)
    (hg_le : ∀ z ∈ Metric.ball (0 : ℂ) (9 / 5 : ℝ), ‖g z‖ ≤ M)
    (hg0 : (1 / 4 : ℝ) ≤ ‖g 0‖) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) (8 / 5 : ℝ),
      ‖logDeriv g z‖ ≤ 340 * Real.log (4 * M) := by
  have hR₁_pos : (0 : ℝ) < 9 / 5 := by norm_num
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (9 / 5 : ℝ) := Metric.mem_ball_self hR₁_pos
  have hg0_ne : g 0 ≠ 0 := hg_ne 0 h0_mem
  -- Construct a holomorphic logarithm `h` of `g / g 0` on `ball 0 (9/5)` with `h 0 = 0`.
  have hlog_diff : DifferentiableOn ℂ (logDeriv g) (Metric.ball (0 : ℂ) (9 / 5 : ℝ)) := by
    have hd : DifferentiableOn ℂ (deriv g) (Metric.ball (0 : ℂ) (9 / 5 : ℝ)) :=
      hg_diff.deriv Metric.isOpen_ball
    exact hd.div hg_diff hg_ne
  obtain ⟨h, hh0, hh_deriv⟩ := (hlog_diff.isExactOn_ball).with_val_at 0 0
  have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) (9 / 5 : ℝ)) :=
    fun z hz => (hh_deriv z hz).differentiableAt.differentiableWithinAt
  -- Show `g z * exp (-h z)` is constant on `ball 0 (9/5)`, hence equals `g 0`.
  let q : ℂ → ℂ := fun z => g z * Complex.exp (-h z)
  have hq_deriv : ∀ z ∈ Metric.ball (0 : ℂ) (9 / 5 : ℝ), HasDerivAt q 0 z := by
    intro z hz
    have hgz : HasDerivAt g (deriv g z) z :=
      (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
    have hhz : HasDerivAt h (logDeriv g z) z := hh_deriv z hz
    have hexp : HasDerivAt (fun w : ℂ => Complex.exp (-h w))
        (Complex.exp (-h z) * -(logDeriv g z)) z := by
      simpa using (hhz.neg).cexp
    have hmul := hgz.mul hexp
    convert hmul using 1
    rw [logDeriv_apply]
    have hne : g z ≠ 0 := hg_ne z hz
    field_simp [hne]
    ring
  have hq_diff : DifferentiableOn ℂ q (Metric.ball (0 : ℂ) (9 / 5 : ℝ)) :=
    fun z hz => (hq_deriv z hz).differentiableAt.differentiableWithinAt
  have hq_zero : Set.EqOn (deriv q) 0 (Metric.ball (0 : ℂ) (9 / 5 : ℝ)) :=
    fun z hz => (hq_deriv z hz).deriv
  obtain ⟨c₀, hc₀⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) (9 / 5 : ℝ)).isPreconnected hq_diff hq_zero
  have hq_eq : ∀ z ∈ Metric.ball (0 : ℂ) (9 / 5 : ℝ), Complex.exp (h z) = g z / g 0 := by
    intro z hz
    have h1 : q z = q 0 := by rw [hc₀ z hz, hc₀ 0 h0_mem]
    have hq0 : q 0 = g 0 := by simp [q, hh0]
    rw [hq0] at h1
    dsimp only [q] at h1
    rw [Complex.exp_neg] at h1
    have hexp_ne : Complex.exp (h z) ≠ 0 := Complex.exp_ne_zero _
    rw [eq_div_iff hg0_ne]
    calc
      Complex.exp (h z) * g 0 = Complex.exp (h z) * (g z * (Complex.exp (h z))⁻¹) := by rw [h1]
      _ = g z := by field_simp [hexp_ne]
  -- Bound `(h z).re ≤ log (4 * M)` on `ball 0 (9/5)`.
  have hU_pos : 0 < Real.log (4 * M) := Real.log_pos (by linarith)
  have hre_le : Set.MapsTo h (Metric.ball (0 : ℂ) (9 / 5 : ℝ))
      {w : ℂ | w.re ≤ Real.log (4 * M)} := by
    intro z hz
    show (h z).re ≤ Real.log (4 * M)
    have hexp_le : Real.exp (h z).re ≤ 4 * M := by
      rw [← Complex.norm_exp, hq_eq z hz, norm_div]
      calc
        ‖g z‖ / ‖g 0‖ ≤ M / (1 / 4) :=
          div_le_div₀ (by linarith) (hg_le z hz) (by norm_num) hg0
        _ = 4 * M := by ring
    exact (Real.le_log_iff_exp_le (by linarith)).mpr hexp_le
  -- Apply Mathlib's Borel–Carathéodory theorem to `h` on `ball 0 (9/5)`.
  have hh_bound : ∀ w ∈ Metric.closedBall (0 : ℂ) (17 / 10 : ℝ),
      ‖h w‖ ≤ 34 * Real.log (4 * M) := by
    intro w hw
    have hw_norm : ‖w‖ ≤ 17 / 10 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hw_ball : w ∈ Metric.ball (0 : ℂ) (9 / 5 : ℝ) := by
      rw [mem_ball_zero_iff]; linarith
    have hbc := Complex.borelCaratheodory_zero hU_pos hh_diff hre_le hR₁_pos hw_ball hh0
    have hnum : 2 * Real.log (4 * M) * ‖w‖ ≤ 2 * Real.log (4 * M) * (17 / 10) :=
      mul_le_mul_of_nonneg_left hw_norm (by linarith)
    have hden : (1 / 10 : ℝ) ≤ (9 / 5 : ℝ) - ‖w‖ := by linarith
    calc
      ‖h w‖ ≤ 2 * Real.log (4 * M) * ‖w‖ / (9 / 5 - ‖w‖) := hbc
      _ ≤ 2 * Real.log (4 * M) * (17 / 10) / (1 / 10) :=
        div_le_div₀ (by positivity) hnum (by norm_num) hden
      _ = 34 * Real.log (4 * M) := by ring
  -- Apply Cauchy's derivative bound (`Complex.norm_cderiv_le`) on `closedBall z (1/10)`.
  intro z hz
  have hz_norm : ‖z‖ ≤ 8 / 5 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hz_ball : z ∈ Metric.ball (0 : ℂ) (9 / 5 : ℝ) := by
    rw [mem_ball_zero_iff]; linarith
  have hsub1 : Metric.closedBall z (1 / 10 : ℝ) ⊆ Metric.closedBall (0 : ℂ) (17 / 10 : ℝ) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [mem_closedBall_zero_iff]
    have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa [sub_add_cancel] using norm_add_le (w - z) z
    linarith
  have hsub2 : Metric.closedBall z (1 / 10 : ℝ) ⊆ Metric.ball (0 : ℂ) (9 / 5 : ℝ) := by
    intro w hw
    have hw1 := mem_closedBall_zero_iff.mp (hsub1 hw)
    rw [mem_ball_zero_iff]
    linarith
  have hderiv_eq : logDeriv g z = Complex.cderiv (1 / 10 : ℝ) h z := by
    rw [Complex.cderiv_eq_deriv Metric.isOpen_ball hh_diff (by norm_num) hsub2,
      (hh_deriv z hz_ball).deriv]
  rw [hderiv_eq]
  have hc := Complex.norm_cderiv_le (z := z) (r := 1 / 10) (f := h) (M := 34 * Real.log (4 * M))
    (by norm_num) (fun w hw => hh_bound w (hsub1 (Metric.sphere_subset_closedBall hw)))
  calc
    ‖Complex.cderiv (1 / 10 : ℝ) h z‖ ≤ 34 * Real.log (4 * M) / (1 / 10) := hc
    _ = 340 * Real.log (4 * M) := by ring

/-! ### Part 5: Finite pigeonhole & Blaschke–Borel–Carathéodory bound for `logDeriv riemannZeta₁` -/

private lemma exists_mem_Icc_dist_ge (a : ℝ) (A : Finset ℝ) :
    ∃ t ∈ Set.Icc a (a + 1), ∀ y ∈ A, 1 / (2 * ((A.card : ℝ) + 1)) ≤ |t - y| := by
  classical
  let m : ℕ := A.card + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let J : ℕ → Set ℝ := fun j =>
    Set.Ico (a + (j : ℝ) / (m : ℝ)) (a + ((j + 1 : ℕ) : ℝ) / (m : ℝ))
  let bad : Finset ℕ := (Finset.range m).filter (fun j => ∃ y ∈ A, y ∈ J j)
  have hbad_le : bad.card ≤ A.card := by
    have hchoose : ∀ j ∈ bad, ∃ y ∈ A, y ∈ J j := fun j hj => (Finset.mem_filter.mp hj).2
    choose f hfA hfJ using hchoose
    let g : ℕ → ℝ := fun j => if h : j ∈ bad then f j h else 0
    refine Finset.card_le_card_of_injOn g (fun j hj => ?_) (fun i hi j hj hij => ?_)
    · have hj' : j ∈ bad := Finset.mem_coe.mp hj
      simp only [g, hj', ↓reduceDIte]
      exact hfA j hj'
    · have hi' : i ∈ bad := Finset.mem_coe.mp hi
      have hj' : j ∈ bad := Finset.mem_coe.mp hj
      have hgi : g i ∈ J i := by simp only [g, hi', ↓reduceDIte]; exact hfJ i hi'
      have hgj : g j ∈ J j := by simp only [g, hj', ↓reduceDIte]; exact hfJ j hj'
      rw [hij] at hgi
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlt
        have hdiv : ((i + 1 : ℕ) : ℝ) / (m : ℝ) ≤ (j : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right hle hm_pos.le
        linarith [hgi.2, hgj.1]
      · have hle : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hgt
        have hdiv : ((j + 1 : ℕ) : ℝ) / (m : ℝ) ≤ (i : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right hle hm_pos.le
        linarith [hgj.2, hgi.1]
  have hlt : bad.card < (Finset.range m).card := by
    rw [Finset.card_range]; omega
  obtain ⟨j, hj_range, hj_not_bad⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hlt
  have hj_lt : j < m := Finset.mem_range.mp hj_range
  have hj_free : ∀ y ∈ A, y ∉ J j := by
    intro y hy hyJ
    exact hj_not_bad (Finset.mem_filter.mpr ⟨hj_range, y, hy, hyJ⟩)
  refine ⟨a + ((j : ℝ) + 1 / 2) / (m : ℝ), ?_, ?_⟩
  · constructor
    · have h0 : (0 : ℝ) ≤ ((j : ℝ) + 1 / 2) / (m : ℝ) := by positivity
      linarith
    · have hjm : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hj_lt
      have h1 : ((j : ℝ) + 1 / 2) / (m : ℝ) ≤ 1 := by
        rw [div_le_one hm_pos]
        linarith
      linarith
  · intro y hy
    have hnot : ¬ (a + (j : ℝ) / (m : ℝ) ≤ y ∧ y < a + ((j + 1 : ℕ) : ℝ) / (m : ℝ)) :=
      hj_free y hy
    have hstep : 1 / (2 * ((A.card : ℝ) + 1)) = (1 / 2 : ℝ) / (m : ℝ) := by
      dsimp only [m]
      push_cast
      field_simp
    rw [hstep]
    rcases lt_or_ge y (a + (j : ℝ) / (m : ℝ)) with hleft | hright
    · have hpos : (1 / 2 : ℝ) / (m : ℝ) ≤ a + ((j : ℝ) + 1 / 2) / (m : ℝ) - y := by
        have : ((j : ℝ) + 1 / 2) / (m : ℝ) = (j : ℝ) / (m : ℝ) + (1 / 2 : ℝ) / (m : ℝ) := by
          ring
        linarith
      exact hpos.trans (le_abs_self _)
    · have hy_ge : a + ((j + 1 : ℕ) : ℝ) / (m : ℝ) ≤ y := by
        by_contra hlt2
        exact hnot ⟨hright, not_le.mp hlt2⟩
      have hneg : (1 / 2 : ℝ) / (m : ℝ) ≤ y - (a + ((j : ℝ) + 1 / 2) / (m : ℝ)) := by
        have : (((j + 1 : ℕ) : ℝ)) / (m : ℝ) =
            ((j : ℝ) + 1 / 2) / (m : ℝ) + (1 / 2 : ℝ) / (m : ℝ) := by
          push_cast; ring
        linarith
      rw [abs_sub_comm]
      exact hneg.trans (le_abs_self _)

private lemma logDeriv_canonicalFactor_eq {R : ℝ} (hR : 0 < R) {u w : ℂ}
    (hu : u ∈ Metric.ball (0 : ℂ) R) (hw : w ∈ Metric.ball (0 : ℂ) R) (hwu : w ≠ u) :
    logDeriv (Complex.canonicalFactor R u) w =
      -(conj u) / ((R : ℂ) ^ 2 - conj u * w) - (w - u)⁻¹ := by
  have hu_norm : ‖u‖ < R := mem_ball_zero_iff.mp hu
  have hw_norm : ‖w‖ < R := mem_ball_zero_iff.mp hw
  have hnum_ne : (R : ℂ) ^ 2 - conj u * w ≠ 0 := by
    intro h
    have heq : (R : ℂ) ^ 2 = conj u * w := sub_eq_zero.mp h
    have hnorm := congrArg norm heq
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, norm_mul,
      Complex.norm_conj] at hnorm
    nlinarith [norm_nonneg u, norm_nonneg w]
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hsub_ne : w - u ≠ 0 := sub_ne_zero.mpr hwu
  have hden_ne : (R : ℂ) * (w - u) ≠ 0 := mul_ne_zero hR_ne hsub_ne
  have hd_num : HasDerivAt (fun z : ℂ => (R : ℂ) ^ 2 - conj u * z) (-(conj u)) w := by
    simpa using ((hasDerivAt_id w).const_mul (conj u)).const_sub ((R : ℂ) ^ 2)
  have hd_den : HasDerivAt (fun z : ℂ => (R : ℂ) * (z - u)) (R : ℂ) w := by
    simpa using ((hasDerivAt_id w).sub_const u).const_mul (R : ℂ)
  rw [Complex.canonicalFactor_def,
    logDeriv_fun_div w hnum_ne hden_ne hd_num.differentiableAt hd_den.differentiableAt,
    logDeriv_apply, logDeriv_apply, hd_num.deriv, hd_den.deriv]
  field_simp [hR_ne, hsub_ne, hnum_ne]

private lemma isNontrivialZero_conj {ρ : ℂ} (hρ : IsNontrivialZero ρ) :
    IsNontrivialZero (conj ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [riemannZeta_conj, hρ.1, map_zero]
  · simpa using hρ.2.1
  · simpa using hρ.2.2

private lemma isNontrivialZero_one_sub_conj {ρ : ℂ} (hρ : IsNontrivialZero ρ) :
    IsNontrivialZero (1 - conj ρ) := by
  have hρ0 : ρ ≠ 0 := fun h => by have := hρ.2.1; simp [h] at this
  have h10 : (1 : ℂ) - conj ρ ≠ 0 := fun h => by
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re, Complex.zero_re] at hre
    linarith [hρ.2.2]
  have hΛρ : completedRiemannZeta ρ = 0 := by
    have h := riemannZeta_def_of_ne_zero hρ0
    have hΓ : Gammaℝ ρ ≠ 0 := Gammaℝ_ne_zero_of_re_pos hρ.2.1
    rw [hρ.1, eq_comm, div_eq_zero_iff] at h
    exact h.resolve_right hΓ
  have hΛ1 : completedRiemannZeta (1 - conj ρ) = 0 := by
    have hconj : (1 : ℂ) - conj ρ = conj (1 - ρ) := by simp
    rw [hconj, completedRiemannZeta_conj, completedRiemannZeta_one_sub, hΛρ, map_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [riemannZeta_def_of_ne_zero h10, hΛ1, zero_div]
  · simp; linarith [hρ.2.2]
  · simp; linarith [hρ.2.1]

private lemma exists_good_height_and_zeta₁_bound (n : ℕ) :
    ∃ T : ℝ,
      ((n : ℝ) + 2 ≤ T ∧ T ≤ (n : ℝ) + 3) ∧
      (∀ ρ : ℂ, IsNontrivialZero ρ → |ρ.im| ≠ T) ∧
      ∀ x ∈ Set.Icc (1 / 2 : ℝ) 2,
        ‖logDeriv riemannZeta₁ ((x : ℂ) + (T : ℂ) * Complex.I)‖ ≤
          340 * Real.log (48 * ((n : ℝ) + 8) ^ 2) +
            9 * (Real.log (48 * ((n : ℝ) + 8) ^ 2) / Real.log (19 / 18) + 1) ^ 2 := by
  classical
  set c : ℂ := (2 : ℂ) + (((n : ℝ) + 5 / 2 : ℝ) : ℂ) * Complex.I
  let f : ℂ → ℂ := fun w => riemannZeta₁ (c + w)
  let R₁ : ℝ := 9 / 5
  let R : ℝ := 19 / 10
  let M : ℝ := 12 * ((n : ℝ) + 8) ^ 2
  have hR₁_pos : 0 < R₁ := by norm_num [R₁]
  have hM_ge1 : 1 ≤ M := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp only [M]; nlinarith
  have hf_diff : Differentiable ℂ f :=
    differentiable_riemannZeta₁.comp (differentiable_const c |>.add differentiable_id)
  have hf_an_univ : AnalyticOnNhd ℂ f Set.univ :=
    hf_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hf_an_R : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R) :=
    hf_an_univ.mono (Set.subset_univ _)
  have hf_an_R₁ : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R₁) :=
    hf_an_univ.mono (Set.subset_univ _)
  have hf0_ge : (1 / 4 : ℝ) ≤ ‖f 0‖ := by
    have hcre : c.re = 2 := by simp [c]
    simpa [f] using norm_riemannZeta₁_ge_quarter_of_re_eq_two hcre
  have hf0_ne : f 0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hf0_ge; norm_num at hf0_ge
  have hf_le_R : ∀ w ∈ Metric.closedBall (0 : ℂ) R, ‖f w‖ ≤ M :=
    fun w hw => norm_riemannZeta₁_le_on_closedBall n hw
  -- Step 1: Canonical (Blaschke) decomposition of `f` on `closedBall 0 R₁`.
  have h₁f : MeromorphicOn f (Metric.closedBall (0 : ℂ) R₁) := hf_an_R₁.meromorphicOn
  have h₂f : ∀ u : Metric.closedBall (0 : ℂ) R₁, meromorphicOrderAt f u ≠ ⊤ := by
    rw [← h₁f.exists_meromorphicOrderAt_ne_top_iff_forall (Metric.isConnected_closedBall hR₁_pos.le)]
    refine ⟨⟨0, Metric.mem_closedBall_self hR₁_pos.le⟩, ?_⟩
    rw [(hf_an_R₁ 0 (Metric.mem_closedBall_self hR₁_pos.le)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
      hf0_ne]
    simp
  obtain ⟨g, D⟩ := h₁f.exists_canonicalDecomp h₂f
  -- `g` is analytic on `closedBall 0 R₁` because `f` has nonnegative divisor on `sphere 0 R₁`.
  have hg_an : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) R₁) := by
    rw [← D.meromorphicNFOn.divisor_nonneg_iff_analyticOnNhd]
    intro x
    change 0 ≤ MeromorphicOn.divisor g (Metric.closedBall (0 : ℂ) R₁) x
    rw [D.divisor_eq_divisor hR₁_pos]
    exact MeromorphicOn.AnalyticOnNhd.divisor_nonneg
      (hf_an_univ.mono (Set.subset_univ _)) x
  -- Finite support `S` of zeros of `f` in `ball 0 R₁`.
  let d : ℂ → ℤ := MeromorphicOn.divisor f (Metric.ball (0 : ℂ) R₁)
  have hS_fin : (MeromorphicOn.divisor f (Metric.ball (0 : ℂ) R₁)).support.Finite :=
    h₁f.divisor_ball_support_finite
  let S : Finset ℂ := hS_fin.toFinset
  have hd_nonneg : ∀ u : ℂ, 0 ≤ d u :=
    fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hf_an_univ.mono (Set.subset_univ _)) u
  have hS_sub : ∀ u ∈ S, u ∈ Metric.ball (0 : ℂ) R₁ := by
    intro u hu
    have hne : d u ≠ 0 := (Set.Finite.mem_toFinset hS_fin).mp hu
    exact (MeromorphicOn.divisor f (Metric.ball (0 : ℂ) R₁)).supportWithinDomain hne
  have hS_pos : ∀ u ∈ S, 1 ≤ d u := by
    intro u hu
    have hne : d u ≠ 0 := (Set.Finite.mem_toFinset hS_fin).mp hu
    have h0 : 0 ≤ d u := hd_nonneg u
    omega
  -- Express the Blaschke product over `S`.
  let B : ℂ → ℂ := fun w => ∏ u ∈ S, Complex.canonicalFactor R₁ u w ^ (-d u)
  have hB_eq_finprod : ∀ w : ℂ,
      (∏ᶠ u, Complex.canonicalFactor R₁ u ^ (-d u)) w = B w := by
    intro w
    have hsub : (fun u : ℂ => Complex.canonicalFactor R₁ u ^ (-d u)).mulSupport ⊆ (S : Set ℂ) := by
      intro u hu
      rw [Function.mem_mulSupport] at hu
      rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
      intro h0
      apply hu
      simp [d, h0]
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
    simp [B]
  -- Show `f w = B w * g w` for ALL `w ∈ closedBall 0 R₁ \ S` (including `0` and `sphere 0 R₁`!).
  have hf_eq_Bg : ∀ w ∈ Metric.closedBall (0 : ℂ) R₁, w ∉ S → f w = B w * g w := by
    intro w hw hwS
    have hB_an : AnalyticAt ℂ B w := by
      refine analyticAt_finset_prod S fun u hu => ?_
      have hwu : w ≠ u := fun h => hwS (h ▸ hu)
      have han : AnalyticAt ℂ (Complex.canonicalFactor R₁ u) w :=
        Complex.analyticOnNhd_canonicalFactor R₁ u w hwu
      exact han.zpow (Complex.canonicalFactor_ne_zero (hS_sub u hu) hw hwu)
    have hBg_an : AnalyticAt ℂ (fun z => B z * g z) w := hB_an.mul (hg_an w hw)
    have hev_eq : f =ᶠ[codiscreteWithin (Metric.closedBall (0 : ℂ) R₁)] fun z => B z * g z := by
      filter_upwards [D.eventuallyEq] with z hz
      rw [Pi.smul_apply', smul_eq_mul, hB_eq_finprod z] at hz
      exact hz
    have hperf : Preperfect (Metric.closedBall (0 : ℂ) R₁) := by
      rw [← closure_ball (0 : ℂ) hR₁_pos.ne']
      exact (Metric.isOpen_ball (x := (0 : ℂ)) (ε := R₁)).perfect_closure.2
    have hev_nhdsNE : f =ᶠ[𝓝[≠] w] fun z => B z * g z :=
      MeromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
        (hf_an_R₁ w hw).meromorphicAt hBg_an.meromorphicAt hw hperf hev_eq
    exact tendsto_nhds_unique_of_eventuallyEq
      ((hf_an_R₁ w hw).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hBg_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      hev_nhdsNE
  -- Step 2: Bound `‖g w‖ ≤ M` on `ball 0 R₁` (via Maximum Modulus Principle) and `1/4 ≤ ‖g 0‖`.
  have hg_sphere : ∀ w ∈ Metric.sphere (0 : ℂ) R₁, ‖g w‖ ≤ M := by
    intro w hw
    have hw_cl : w ∈ Metric.closedBall (0 : ℂ) R₁ := Metric.sphere_subset_closedBall hw
    have hw_notS : w ∉ S := by
      intro h
      have h1 := mem_ball_zero_iff.mp (hS_sub w h)
      have h2 := mem_sphere_zero_iff_norm.mp hw
      linarith
    have heq := hf_eq_Bg w hw_cl hw_notS
    have hB_norm : ‖B w‖ = 1 := by
      simp only [B, norm_prod, norm_zpow]
      refine Finset.prod_eq_one fun u hu => ?_
      rw [Complex.norm_canonicalFactor_eval_circle_eq_one (hS_sub u hu) hw, one_zpow]
    have hfn : ‖f w‖ = ‖g w‖ := by rw [heq, norm_mul, hB_norm, one_mul]
    rw [← hfn]
    exact hf_le_R w (Metric.closedBall_subset_closedBall (by norm_num [R₁, R]) hw_cl)
  have hg_le_ball : ∀ w ∈ Metric.ball (0 : ℂ) R₁, ‖g w‖ ≤ M := by
    intro w hw
    have hdiff : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) R₁) := by
      refine ⟨fun z hz => (hg_an z (Metric.ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt,
        ?_⟩
      rw [closure_ball (0 : ℂ) hR₁_pos.ne']
      exact hg_an.continuousOn
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff ?_
      (subset_closure hw)
    intro z hz
    rw [frontier_ball (0 : ℂ) hR₁_pos.ne'] at hz
    exact hg_sphere z hz
  have h0_notS : (0 : ℂ) ∉ S := by
    intro h
    have hne : d 0 ≠ 0 := (Set.Finite.mem_toFinset hS_fin).mp h
    apply hne
    change MeromorphicOn.divisor f (Metric.ball (0 : ℂ) R₁) 0 = 0
    rw [MeromorphicOn.divisor_apply (h₁f.mono_set Metric.ball_subset_closedBall)
      (Metric.mem_ball_self hR₁_pos)]
    rw [(hf_an_R₁ 0 (Metric.mem_closedBall_self hR₁_pos.le)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
      hf0_ne]
    simp
  have hg0_ge : (1 / 4 : ℝ) ≤ ‖g 0‖ := by
    have heq := hf_eq_Bg 0 (Metric.mem_closedBall_self hR₁_pos.le) h0_notS
    have hB0_le : ‖B 0‖ ≤ 1 := by
      simp only [B, norm_prod, norm_zpow]
      refine Finset.prod_le_one₀ (fun u _ => by positivity) fun u hu => ?_
      have hu_ball : u ∈ Metric.ball (0 : ℂ) R₁ := hS_sub u hu
      have hu_ne : u ≠ 0 := fun h => h0_notS (h ▸ hu)
      have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      have hu_norm_lt : ‖u‖ < R₁ := mem_ball_zero_iff.mp hu_ball
      have hcf_ge : (1 : ℝ) ≤ ‖Complex.canonicalFactor R₁ u 0‖ := by
        rw [Complex.canonicalFactor_apply]
        simp only [mul_zero, sub_zero, zero_sub, mul_neg, norm_div, norm_pow, norm_neg, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₁_pos]
        rw [one_le_div (mul_pos hR₁_pos hu_norm_pos), sq]
        exact mul_le_mul_of_nonneg_left hu_norm_lt.le hR₁_pos.le
      have hd_pos : 0 ≤ d u := hd_nonneg u
      rw [zpow_neg]
      exact inv_le_one_of_one_le₀ (one_le_zpow₀ hcf_ge hd_pos)
    calc
      (1 / 4 : ℝ) ≤ ‖f 0‖ := hf0_ge
      _ = ‖B 0‖ * ‖g 0‖ := by rw [heq, norm_mul]
      _ ≤ 1 * ‖g 0‖ := mul_le_mul_of_nonneg_right hB0_le (norm_nonneg _)
      _ = ‖g 0‖ := one_mul _
  -- Step 3: Jensen bound on total zero multiplicity `N := ∑ u ∈ S, d u`.
  have hsum_d_le : (∑ u ∈ S, (d u : ℝ)) ≤
      Real.log (48 * ((n : ℝ) + 8) ^ 2) / Real.log (19 / 18) := by
    have hR₁_abs : |R₁| = R₁ := abs_of_pos hR₁_pos
    have hR_abs : |R| = R := abs_of_pos (by norm_num [R])
    have hjensen := (show AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) |R|) by
      rwa [hR_abs]).sum_divisor_le
      (r := R₁) (R := R) (by norm_num [R₁]) (by norm_num [R₁, R]) hM_ge1 hf0_ne
      (fun w hw => hf_le_R w (by rw [hR_abs] at hw; exact Metric.sphere_subset_closedBall hw))
    have hdiv_cl_fin :
        (MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) |R₁|)).support.Finite :=
      (MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) |R₁|)).finiteSupport
        (isCompact_closedBall 0 |R₁|)
    have hS_sub_cl : S ⊆ hdiv_cl_fin.toFinset := by
      intro u hu
      have hu_ball : u ∈ Metric.ball (0 : ℂ) R₁ := hS_sub u hu
      have hu_cl : u ∈ Metric.closedBall (0 : ℂ) |R₁| := by
        rw [hR₁_abs]; exact Metric.ball_subset_closedBall hu_ball
      have hne : MeromorphicOn.divisor f (Metric.ball (0 : ℂ) R₁) u ≠ 0 :=
        (Set.Finite.mem_toFinset hS_fin).mp hu
      rw [Set.Finite.mem_toFinset, Function.mem_support]
      change MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) |R₁|) u ≠ 0
      rw [MeromorphicOn.divisor_apply (hf_an_univ.meromorphicOn.mono_set (Set.subset_univ _)) hu_cl]
      rwa [MeromorphicOn.divisor_apply (hf_an_univ.meromorphicOn.mono_set (Set.subset_univ _))
        hu_ball] at hne
    have hsum_int : ∑ u ∈ S, d u ≤
        ∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) |R₁|) u := by
      rw [finsum_eq_sum _ hdiv_cl_fin]
      calc
        ∑ u ∈ S, d u = ∑ u ∈ S, MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) |R₁|) u := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hu_ball := hS_sub u hu
          have hu_cl : u ∈ Metric.closedBall (0 : ℂ) |R₁| := by
            rw [hR₁_abs]; exact Metric.ball_subset_closedBall hu_ball
          change MeromorphicOn.divisor f (Metric.ball (0 : ℂ) R₁) u = _
          rw [MeromorphicOn.divisor_apply (hf_an_univ.meromorphicOn.mono_set (Set.subset_univ _))
              hu_ball,
            MeromorphicOn.divisor_apply (hf_an_univ.meromorphicOn.mono_set (Set.subset_univ _))
              hu_cl]
        _ ≤ ∑ u ∈ hdiv_cl_fin.toFinset,
              MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) |R₁|) u :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub_cl fun u _ _ =>
            MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hf_an_univ.mono (Set.subset_univ _)) u
    have hsum_real : (∑ u ∈ S, (d u : ℝ)) ≤
        ((∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) |R₁|) u : ℤ) : ℝ) := by
      have : (∑ u ∈ S, (d u : ℝ)) = ((∑ u ∈ S, d u : ℤ) : ℝ) := by push_cast; rfl
      rw [this]
      exact_mod_cast hsum_int
    have hlog_le : Real.log (M / ‖f 0‖) / Real.log (R / R₁) ≤
        Real.log (48 * ((n : ℝ) + 8) ^ 2) / Real.log (19 / 18) := by
      have hrat : R / R₁ = (19 / 18 : ℝ) := by norm_num [R, R₁]
      rw [hrat]
      refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le
      refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
      calc
        M / ‖f 0‖ ≤ M / (1 / 4) := div_le_div_of_nonneg_left (by linarith) (by norm_num) hf0_ge
        _ = 48 * ((n : ℝ) + 8) ^ 2 := by dsimp only [M]; ring
    exact (hsum_real.trans hjensen).trans hlog_le
  -- Step 4: Pigeonhole choice of `T ∈ [n + 2, n + 3]` avoiding `{ (c + u).im | u ∈ S }`.
  let A : Finset ℝ := S.image (fun u => (c + u).im)
  obtain ⟨T, hT_Icc, hT_dist⟩ := exists_mem_Icc_dist_ge ((n : ℝ) + 2) A
  have hA_card_le : (A.card : ℝ) ≤ ∑ u ∈ S, (d u : ℝ) := by
    calc
      (A.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ = ∑ _u ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ u ∈ S, (d u : ℝ) := Finset.sum_le_sum fun u hu => by exact_mod_cast hS_pos u hu
  refine ⟨T, ⟨hT_Icc.1, by linarith [hT_Icc.2]⟩, ?_, ?_⟩
  · -- Prove `∀ ρ, IsNontrivialZero ρ → |ρ.im| ≠ T`.
    intro ρ hρ habs
    -- Normalize `ρ` to `ρ₂` with `IsNontrivialZero ρ₂`, `1/2 ≤ ρ₂.re < 1`, and `ρ₂.im = T`.
    have hT_pos : 0 < T := by linarith [hT_Icc.1, Nat.cast_nonneg (α := ℝ) n]
    have hexists_ρ₁ : ∃ ρ₁ : ℂ, IsNontrivialZero ρ₁ ∧ ρ₁.im = T := by
      rcases le_or_gt 0 ρ.im with h | h
      · exact ⟨ρ, hρ, by rwa [abs_of_nonneg h] at habs⟩
      · refine ⟨conj ρ, isNontrivialZero_conj hρ, ?_⟩
        rw [abs_of_neg h] at habs
        simpa using habs
    obtain ⟨ρ₁, hρ₁, hρ₁_im⟩ := hexists_ρ₁
    have hexists_ρ₂ : ∃ ρ₂ : ℂ, IsNontrivialZero ρ₂ ∧ (1 / 2 : ℝ) ≤ ρ₂.re ∧ ρ₂.im = T := by
      rcases le_or_gt (1 / 2 : ℝ) ρ₁.re with h | h
      · exact ⟨ρ₁, hρ₁, h, hρ₁_im⟩
      · refine ⟨1 - conj ρ₁, isNontrivialZero_one_sub_conj hρ₁, ?_, ?_⟩
        · simp; linarith
        · simp [hρ₁_im]
    obtain ⟨ρ₂, hρ₂, hρ₂_re, hρ₂_im⟩ := hexists_ρ₂
    let u₀ : ℂ := ρ₂ - c
    have hu₀_ball : u₀ ∈ Metric.ball (0 : ℂ) R₁ := by
      rw [mem_ball_zero_iff]
      have hsq : ‖u₀‖ ^ 2 < R₁ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre : u₀.re = ρ₂.re - 2 := by simp [u₀, c]
        have him : u₀.im = T - ((n : ℝ) + 5 / 2) := by simp [u₀, c, hρ₂_im]
        rw [hre, him]
        have h1 : -3 / 2 ≤ ρ₂.re - 2 ∧ ρ₂.re - 2 ≤ -1 := ⟨by linarith, by linarith [hρ₂.2.2]⟩
        have h2 : -1 / 2 ≤ T - ((n : ℝ) + 5 / 2) ∧ T - ((n : ℝ) + 5 / 2) ≤ 1 / 2 :=
          ⟨by linarith [hT_Icc.1], by linarith [hT_Icc.2]⟩
        dsimp only [R₁]
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 hR₁_pos.le hsq
    have hfu₀ : f u₀ = 0 := by
      have hcu : c + u₀ = ρ₂ := add_sub_cancel c ρ₂
      have hne1 : ρ₂ ≠ 1 := fun h => by have := hρ₂.2.2; simp [h] at this
      dsimp only [f]
      rw [hcu]
      have hζ := riemannZeta_eq_inv_sub_mul hne1
      have hsub : ρ₂ - 1 ≠ 0 := sub_ne_zero.mpr hne1
      have : riemannZeta₁ ρ₂ = (ρ₂ - 1) * riemannZeta ρ₂ := by
        rw [hζ, ← mul_assoc, mul_inv_cancel₀ hsub, one_mul]
      rw [this, hρ₂.1, mul_zero]
    have hu₀_S : u₀ ∈ S := by
      rw [Set.Finite.mem_toFinset, Function.mem_support]
      change MeromorphicOn.divisor f (Metric.ball (0 : ℂ) R₁) u₀ ≠ 0
      rw [MeromorphicOn.divisor_apply (hf_an_univ.meromorphicOn.mono_set (Set.subset_univ _))
        hu₀_ball]
      have hord_ne_top : meromorphicOrderAt f u₀ ≠ ⊤ :=
        h₂f ⟨u₀, Metric.ball_subset_closedBall hu₀_ball⟩
      have hord_ne_zero : meromorphicOrderAt f u₀ ≠ 0 := by
        intro h0
        have := (hf_an_univ u₀ trivial).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp h0
        exact this hfu₀
      cases hord : meromorphicOrderAt f u₀ with
      | top => exact (hord_ne_top hord).elim
      | coe k =>
        simp only [WithTop.untop₀_coe]
        intro hk
        subst hk
        exact hord_ne_zero hord
    have hT_mem_A : T ∈ A := Finset.mem_image.mpr ⟨u₀, hu₀_S, by simp [u₀, hρ₂_im]⟩
    have hdist := hT_dist T hT_mem_A
    rw [sub_self, abs_zero] at hdist
    have hpos : (0 : ℝ) < 1 / (2 * ((A.card : ℝ) + 1)) := by positivity
    linarith
  · -- Step 5: Bound `‖logDeriv riemannZeta₁ (x + T * I)‖` for `x ∈ [1/2, 2]`.
    intro x hx
    set s : ℂ := (x : ℂ) + (T : ℂ) * Complex.I
    set w : ℂ := s - c
    have hw_r₀ : w ∈ Metric.closedBall (0 : ℂ) (8 / 5 : ℝ) := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖w‖ ^ 2 ≤ (8 / 5 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre : w.re = x - 2 := by simp [w, s, c]
        have him : w.im = T - ((n : ℝ) + 5 / 2) := by simp [w, s, c]
        rw [hre, him]
        have h1 : -3 / 2 ≤ x - 2 ∧ x - 2 ≤ 0 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have h2 : -1 / 2 ≤ T - ((n : ℝ) + 5 / 2) ∧ T - ((n : ℝ) + 5 / 2) ≤ 1 / 2 :=
          ⟨by linarith [hT_Icc.1], by linarith [hT_Icc.2]⟩
        nlinarith
      exact le_of_sq_le_sq hsq (by norm_num)
    have hw_ball : w ∈ Metric.ball (0 : ℂ) R₁ := by
      rw [mem_ball_zero_iff]
      have := mem_closedBall_zero_iff.mp hw_r₀
      dsimp only [R₁]; linarith
    have hw_notS : w ∉ S := by
      intro hwS
      have hT_mem_A : T ∈ A := Finset.mem_image.mpr ⟨w, hwS, by simp [w, s]⟩
      have hdist := hT_dist T hT_mem_A
      rw [sub_self, abs_zero] at hdist
      have hpos : (0 : ℝ) < 1 / (2 * ((A.card : ℝ) + 1)) := by positivity
      linarith
    -- Locally around `w`, `f z = B z * g z`, so `logDeriv f w = logDeriv B w + logDeriv g w`.
    have hU_open : IsOpen (Metric.ball (0 : ℂ) R₁ \ (S : Set ℂ)) :=
      Metric.isOpen_ball.sdiff S.finite_toSet.isClosed
    have hev_w : f =ᶠ[𝓝 w] fun z => B z * g z := by
      refine Filter.eventually_of_mem (hU_open.mem_nhds ⟨hw_ball, hw_notS⟩) fun z hz => ?_
      exact hf_eq_Bg z (Metric.ball_subset_closedBall hz.1) hz.2
    have hlog_shift : logDeriv riemannZeta₁ s = logDeriv f w := by
      have hcs : c + w = s := add_sub_cancel c s
      have hcomp : f = riemannZeta₁ ∘ (fun z : ℂ => c + z) := rfl
      rw [hcomp, logDeriv_comp (differentiable_riemannZeta₁ (c + w))
        ((differentiableAt_const c).add differentiableAt_id), hcs]
      have hd : deriv (fun z : ℂ => c + z) w = 1 := by
        simp
      rw [hd, mul_one]
    have hB_factors_ne : ∀ u ∈ S, Complex.canonicalFactor R₁ u w ^ (-d u) ≠ 0 := by
      intro u hu
      have hwu : w ≠ u := fun h => hw_notS (h ▸ hu)
      exact zpow_ne_zero _
        (Complex.canonicalFactor_ne_zero (hS_sub u hu) (Metric.ball_subset_closedBall hw_ball) hwu)
    have hB_factors_an : ∀ u ∈ S,
        AnalyticAt ℂ (fun z => Complex.canonicalFactor R₁ u z ^ (-d u)) w := by
      intro u hu
      have hwu : w ≠ u := fun h => hw_notS (h ▸ hu)
      have hcf_an : AnalyticAt ℂ (Complex.canonicalFactor R₁ u) w :=
        Complex.analyticOnNhd_canonicalFactor R₁ u w hwu
      exact hcf_an.zpow (Complex.canonicalFactor_ne_zero (hS_sub u hu)
        (Metric.ball_subset_closedBall hw_ball) hwu)
    have hB_factors_diff : ∀ u ∈ S,
        DifferentiableAt ℂ (fun z => Complex.canonicalFactor R₁ u z ^ (-d u)) w :=
      fun u hu => (hB_factors_an u hu).differentiableAt
    have hB_ne : B w ≠ 0 := Finset.prod_ne_zero_iff.mpr hB_factors_ne
    have hB_diff : DifferentiableAt ℂ B w := (analyticAt_finset_prod S hB_factors_an).differentiableAt
    have hg_w_ne : g w ≠ 0 := D.ne_zero w hw_ball
    have hg_w_diff : DifferentiableAt ℂ g w :=
      (hg_an w (Metric.ball_subset_closedBall hw_ball)).differentiableAt
    have hlog_split : logDeriv f w =
        (∑ u ∈ S, (-d u : ℂ) * logDeriv (Complex.canonicalFactor R₁ u) w) + logDeriv g w := by
      rw [(logDeriv_congr_nhds hev_w).eq_of_nhds,
        logDeriv_fun_mul (f := B) (g := g) w hB_ne hg_w_ne hB_diff hg_w_diff]
      congr 1
      dsimp only [B]
      rw [logDeriv_fun_prod (f := fun u z => Complex.canonicalFactor R₁ u z ^ (-d u))
        hB_factors_ne hB_factors_diff]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hwu : w ≠ u := fun h => hw_notS (h ▸ hu)
      exact logDeriv_fun_zpow
        (Complex.analyticOnNhd_canonicalFactor R₁ u w hwu).differentiableAt (-d u)
    -- Bound the `logDeriv g w` piece via Borel–Carathéodory (Part 4).
    have hg_bound : ‖logDeriv g w‖ ≤ 340 * Real.log (48 * ((n : ℝ) + 8) ^ 2) := by
      have hg_diff_ball : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) (9 / 5 : ℝ)) :=
        fun z hz => (hg_an z (Metric.ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt
      have hbc := norm_logDeriv_le_of_nonvanishing_ball hM_ge1 hg_diff_ball D.ne_zero hg_le_ball
        hg0_ge w hw_r₀
      have h4M : 4 * M = 48 * ((n : ℝ) + 8) ^ 2 := by dsimp only [M]; ring
      rwa [h4M] at hbc
    -- Bound the Blaschke product logarithmic derivative piece.
    have hB_term_le : ∀ u ∈ S,
        ‖(-d u : ℂ) * logDeriv (Complex.canonicalFactor R₁ u) w‖ ≤
          (d u : ℝ) * (2 * ((A.card : ℝ) + 1) + 5) := by
      intro u hu
      have hu_ball : u ∈ Metric.ball (0 : ℂ) R₁ := hS_sub u hu
      have hwu : w ≠ u := fun h => hw_notS (h ▸ hu)
      rw [logDeriv_canonicalFactor_eq hR₁_pos hu_ball hw_ball hwu]
      have hd_nn : (0 : ℝ) ≤ (d u : ℝ) := by exact_mod_cast hd_nonneg u
      have hnorm_d : ‖(-d u : ℂ)‖ = (d u : ℝ) := by
        rw [norm_neg, Complex.norm_intCast, abs_of_nonneg hd_nn]
      rw [norm_mul, hnorm_d]
      refine mul_le_mul_of_nonneg_left ?_ hd_nn
      -- Bound `‖-(conj u) / (R₁^2 - conj u * w) - (w - u)⁻¹‖ ≤ 5 + 2 * (A.card + 1)`.
      have h1 : ‖-(conj u) / ((R₁ : ℂ) ^ 2 - conj u * w)‖ ≤ 5 := by
        have hu_lt : ‖u‖ < 9 / 5 := mem_ball_zero_iff.mp hu_ball
        have hw_le : ‖w‖ ≤ 8 / 5 := mem_closedBall_zero_iff.mp hw_r₀
        have hden_ge : (9 / 25 : ℝ) ≤ ‖(R₁ : ℂ) ^ 2 - conj u * w‖ := by
          have htri : ‖(R₁ : ℂ) ^ 2‖ - ‖conj u * w‖ ≤ ‖(R₁ : ℂ) ^ 2 - conj u * w‖ :=
            norm_sub_norm_le _ _
          rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₁_pos,
            norm_mul, Complex.norm_conj] at htri
          dsimp only [R₁] at htri
          nlinarith [norm_nonneg u, norm_nonneg w]
        rw [norm_div, norm_neg, Complex.norm_conj]
        calc
          ‖u‖ / ‖(R₁ : ℂ) ^ 2 - conj u * w‖ ≤ (9 / 5 : ℝ) / (9 / 25 : ℝ) :=
            div_le_div₀ (by norm_num) hu_lt.le (by norm_num) hden_ge
          _ = 5 := by norm_num
      have h2 : ‖(w - u)⁻¹‖ ≤ 2 * ((A.card : ℝ) + 1) := by
        have him_eq : (w - u).im = T - (c + u).im := by simp [w, s]; ring
        have hmem_A : (c + u).im ∈ A := Finset.mem_image.mpr ⟨u, hu, rfl⟩
        have hdist_u := hT_dist (c + u).im hmem_A
        have hnorm_wu : 1 / (2 * ((A.card : ℝ) + 1)) ≤ ‖w - u‖ := by
          calc
            1 / (2 * ((A.card : ℝ) + 1)) ≤ |T - (c + u).im| := hdist_u
            _ = |(w - u).im| := by rw [him_eq]
            _ ≤ ‖w - u‖ := Complex.abs_im_le_norm (w - u)
        rw [norm_inv]
        have hpos1 : (0 : ℝ) < 1 / (2 * ((A.card : ℝ) + 1)) := by positivity
        have hpos2 : (0 : ℝ) < 2 * ((A.card : ℝ) + 1) := by positivity
        have := inv_anti₀ hpos1 hnorm_wu
        simpa [one_div] using this
      calc
        ‖-(conj u) / ((R₁ : ℂ) ^ 2 - conj u * w) - (w - u)⁻¹‖
          ≤ ‖-(conj u) / ((R₁ : ℂ) ^ 2 - conj u * w)‖ + ‖(w - u)⁻¹‖ := norm_sub_le _ _
        _ ≤ 5 + 2 * ((A.card : ℝ) + 1) := by linarith
        _ = 2 * ((A.card : ℝ) + 1) + 5 := by ring
    set L : ℝ := Real.log (48 * ((n : ℝ) + 8) ^ 2) / Real.log (19 / 18)
    have hL_nn : 0 ≤ L := by
      have h48 : (1 : ℝ) ≤ 48 * ((n : ℝ) + 8) ^ 2 := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      exact div_nonneg (Real.log_nonneg h48) (Real.log_pos (by norm_num)).le
    have hB_bound :
        ‖∑ u ∈ S, (-d u : ℂ) * logDeriv (Complex.canonicalFactor R₁ u) w‖ ≤
          9 * (L + 1) ^ 2 := by
      have hsum_nn : 0 ≤ ∑ u ∈ S, (d u : ℝ) :=
        Finset.sum_nonneg fun u _ => by exact_mod_cast hd_nonneg u
      calc
        ‖∑ u ∈ S, (-d u : ℂ) * logDeriv (Complex.canonicalFactor R₁ u) w‖
          ≤ ∑ u ∈ S, ‖(-d u : ℂ) * logDeriv (Complex.canonicalFactor R₁ u) w‖ :=
            norm_sum_le _ _
        _ ≤ ∑ u ∈ S, (d u : ℝ) * (2 * ((A.card : ℝ) + 1) + 5) :=
            Finset.sum_le_sum hB_term_le
        _ = (∑ u ∈ S, (d u : ℝ)) * (2 * ((A.card : ℝ) + 1) + 5) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ L * (2 * (L + 1) + 5) := by
            refine mul_le_mul hsum_d_le ?_ (by positivity) hL_nn
            linarith [hA_card_le.trans hsum_d_le]
        _ ≤ 9 * (L + 1) ^ 2 := by nlinarith
    rw [hlog_shift, hlog_split]
    calc
      ‖(∑ u ∈ S, (-d u : ℂ) * logDeriv (Complex.canonicalFactor R₁ u) w) + logDeriv g w‖
        ≤ ‖∑ u ∈ S, (-d u : ℂ) * logDeriv (Complex.canonicalFactor R₁ u) w‖ + ‖logDeriv g w‖ :=
          norm_add_le _ _
      _ ≤ 9 * (L + 1) ^ 2 + 340 * Real.log (48 * ((n : ℝ) + 8) ^ 2) := by linarith
      _ = 340 * Real.log (48 * ((n : ℝ) + 8) ^ 2) + 9 * (L + 1) ^ 2 := by ring

/-! ### Part 6: Assembly of the main good-height horizontal bound theorem -/

private lemma log_48_mul_add_eight_sq_le (n : ℕ) :
    Real.log (48 * ((n : ℝ) + 8) ^ 2) ≤ 16 * ((n : ℝ) + 4) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlog48 : Real.log 48 ≤ 48 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 48)]
  have hlogn : Real.log ((n : ℝ) + 8) ≤ (n : ℝ) + 7 := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (n : ℝ) + 8)]
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast
  linarith

/-- **Good-Height Sequence & Polynomial Horizontal Bound for `logDeriv completedRiemannZeta`:**
There exist heights `T n ∈ [n + 2, n + 3]` avoiding all nontrivial zero ordinates `|ρ.im|` and
a constant `C > 0` such that on both horizontal segments `[-1, 2] ± i * T n`,
`‖logDeriv completedRiemannZeta (x ± i * T n)‖ ≤ C * (n + 4)^2`. -/
theorem exists_good_heights_logDeriv_completedRiemannZeta_bound :
    ∃ (T : ℕ → ℝ) (C : ℝ),
      0 < C ∧
      (∀ n : ℕ, (n : ℝ) + 2 ≤ T n ∧ T n ≤ (n : ℝ) + 3) ∧
      (∀ n : ℕ, ∀ ρ : ℂ, IsNontrivialZero ρ → |ρ.im| ≠ T n) ∧
      (∀ n : ℕ, ∀ x ∈ Set.Icc (-1 : ℝ) 2,
        ‖logDeriv completedRiemannZeta ((x : ℂ) + (T n : ℂ) * Complex.I)‖ ≤
          C * ((n : ℝ) + 4) ^ 2 ∧
        ‖logDeriv completedRiemannZeta ((x : ℂ) - (T n : ℂ) * Complex.I)‖ ≤
          C * ((n : ℝ) + 4) ^ 2) := by
  choose T hT_range hT_zero hT_ζ₁ using exists_good_height_and_zeta₁_bound
  let Klog : ℝ := 16 / Real.log (19 / 18) + 1
  have hlog1918_pos : 0 < Real.log (19 / 18 : ℝ) := Real.log_pos (by norm_num)
  have hKlog_pos : 0 < Klog := by positivity
  let C : ℝ :=
    (1 / 2) * |Real.log Real.pi| + (1 / 2) * (|Real.eulerMascheroniConstant| + 4) +
      (Real.pi ^ 2 / 12) * 2 + 1 + 340 * 16 + 9 * Klog ^ 2
  have hC_pos : 0 < C := by positivity
  refine ⟨T, C, hC_pos, hT_range, hT_zero, ?_⟩
  -- First prove the bound on `x ∈ [1/2, 2]` with `+ i * T n`.
  have hright : ∀ n : ℕ, ∀ x ∈ Set.Icc (1 / 2 : ℝ) 2,
      ‖logDeriv completedRiemannZeta ((x : ℂ) + (T n : ℂ) * Complex.I)‖ ≤
        C * ((n : ℝ) + 4) ^ 2 := by
    intro n x hx
    set s : ℂ := (x : ℂ) + (T n : ℂ) * Complex.I
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hTn_ge2 : (2 : ℝ) ≤ T n := by linarith [(hT_range n).1]
    have hTn_le : T n ≤ (n : ℝ) + 3 := (hT_range n).2
    have hs_re_ge : (1 / 2 : ℝ) ≤ s.re := by simpa [s] using hx.1
    have hs_re_pos : 0 < s.re := by linarith
    have hs_ne1 : s ≠ 1 := fun h => by
      have him := congrArg Complex.im h
      simp [s] at him
      linarith
    have hζ1_ne : riemannZeta₁ s ≠ 0 := by
      intro h0
      have hζ0 : riemannZeta s = 0 := by
        rw [riemannZeta_eq_inv_sub_mul hs_ne1, h0, mul_zero]
      rcases lt_or_ge x 1 with hx1 | hx1
      · have hnt : IsNontrivialZero s := ⟨hζ0, hs_re_pos, by simpa [s] using hx1⟩
        have him : s.im = T n := by simp [s]
        have habs : |s.im| = T n := by rw [him, abs_of_nonneg (by linarith)]
        exact hT_zero n s hnt habs
      · exact riemannZeta_ne_zero_of_one_le_re (by simpa [s] using hx1) hζ0
    rw [logDeriv_completedRiemannZeta_eq_split hs_re_pos hs_ne1 hζ1_ne]
    -- Bound each of the four summands.
    have h1 : ‖-(1 / 2 : ℂ) * (Real.log Real.pi : ℂ)‖ = (1 / 2) * |Real.log Real.pi| := by
      rw [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs]
    have hs_norm : ‖s‖ ≤ 2 * ((n : ℝ) + 4) := by
      calc
        ‖s‖ ≤ ‖(x : ℂ)‖ + ‖(T n : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |x| + |T n| := by simp [Complex.norm_real, Complex.norm_I]
        _ = x + T n := by rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith)]
        _ ≤ 2 + ((n : ℝ) + 3) := by linarith [hx.2]
        _ ≤ 2 * ((n : ℝ) + 4) := by linarith
    have h2 : ‖(1 / 2 : ℂ) * Complex.digamma (s / 2)‖ ≤
        (1 / 2) * (|Real.eulerMascheroniConstant| + 4) + (Real.pi ^ 2 / 12) * 2 * ((n : ℝ) + 4) := by
      have hhalf_re : (1 / 4 : ℝ) ≤ (s / 2).re := by
        rw [Complex.div_ofNat_re]; linarith
      have hd := norm_digamma_le_of_re_ge hhalf_re
      have hhalf_norm : ‖s / 2‖ = ‖s‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
      rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      calc
        (1 / 2 : ℝ) * ‖Complex.digamma (s / 2)‖
          ≤ (1 / 2) * (|Real.eulerMascheroniConstant| + 4 + (Real.pi ^ 2 / 6) * ‖s / 2‖) := by
            gcongr
        _ = (1 / 2) * (|Real.eulerMascheroniConstant| + 4) + (Real.pi ^ 2 / 24) * ‖s‖ := by
            rw [hhalf_norm]; ring
        _ ≤ (1 / 2) * (|Real.eulerMascheroniConstant| + 4) +
            (Real.pi ^ 2 / 12) * (2 * ((n : ℝ) + 4)) := by
            have hpi : 0 ≤ Real.pi ^ 2 := sq_nonneg _
            nlinarith
        _ = (1 / 2) * (|Real.eulerMascheroniConstant| + 4) +
            (Real.pi ^ 2 / 12) * 2 * ((n : ℝ) + 4) := by ring
    have h3 : ‖(s - 1)⁻¹‖ ≤ 1 := by
      have him : (s - 1).im = T n := by simp [s]
      have hnorm_ge : (1 : ℝ) ≤ ‖s - 1‖ := by
        calc
          (1 : ℝ) ≤ T n := by linarith
          _ = |(s - 1).im| := by rw [him, abs_of_nonneg (by linarith)]
          _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hnorm_ge
    have hlog_le := log_48_mul_add_eight_sq_le n
    have hL_le : Real.log (48 * ((n : ℝ) + 8) ^ 2) / Real.log (19 / 18) + 1 ≤
        Klog * ((n : ℝ) + 4) := by
      have h1 : Real.log (48 * ((n : ℝ) + 8) ^ 2) / Real.log (19 / 18) ≤
          (16 / Real.log (19 / 18)) * ((n : ℝ) + 4) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hlog_le hlog1918_pos.le
      dsimp only [Klog]
      nlinarith
    have h4 : ‖logDeriv riemannZeta₁ s‖ ≤
        (340 * 16) * ((n : ℝ) + 4) + (9 * Klog ^ 2) * ((n : ℝ) + 4) ^ 2 := by
      have hζ := hT_ζ₁ n x hx
      have hsq : (Real.log (48 * ((n : ℝ) + 8) ^ 2) / Real.log (19 / 18) + 1) ^ 2 ≤
          (Klog * ((n : ℝ) + 4)) ^ 2 := by
        have hnn : 0 ≤ Real.log (48 * ((n : ℝ) + 8) ^ 2) / Real.log (19 / 18) + 1 := by
          have h48 : (1 : ℝ) ≤ 48 * ((n : ℝ) + 8) ^ 2 := by nlinarith
          exact add_nonneg (div_nonneg (Real.log_nonneg h48) hlog1918_pos.le) zero_le_one
        exact pow_le_pow_left₀ hnn hL_le 2
      have hlin : 340 * Real.log (48 * ((n : ℝ) + 8) ^ 2) ≤ (340 * 16) * ((n : ℝ) + 4) := by
        linarith
      nlinarith
    have htri :
        ‖-(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma (s / 2) -
            (s - 1)⁻¹ + logDeriv riemannZeta₁ s‖ ≤
          ‖-(1 / 2 : ℂ) * (Real.log Real.pi : ℂ)‖ +
            ‖(1 / 2 : ℂ) * Complex.digamma (s / 2)‖ + ‖(s - 1)⁻¹‖ + ‖logDeriv riemannZeta₁ s‖ := by
      calc
        ‖-(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma (s / 2) -
            (s - 1)⁻¹ + logDeriv riemannZeta₁ s‖
          ≤ ‖-(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma (s / 2) -
              (s - 1)⁻¹‖ + ‖logDeriv riemannZeta₁ s‖ := norm_add_le _ _
        _ ≤ (‖-(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma (s / 2)‖ +
              ‖(s - 1)⁻¹‖) + ‖logDeriv riemannZeta₁ s‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ ((‖-(1 / 2 : ℂ) * (Real.log Real.pi : ℂ)‖ +
              ‖(1 / 2 : ℂ) * Complex.digamma (s / 2)‖) + ‖(s - 1)⁻¹‖) +
              ‖logDeriv riemannZeta₁ s‖ := by
            gcongr; exact norm_add_le _ _
        _ = _ := by ring
    have hn4_ge1 : (1 : ℝ) ≤ (n : ℝ) + 4 := by linarith
    have hn4_le_sq : (n : ℝ) + 4 ≤ ((n : ℝ) + 4) ^ 2 := by nlinarith
    have h1_le_sq : (1 : ℝ) ≤ ((n : ℝ) + 4) ^ 2 := by nlinarith
    have hconst_nn : 0 ≤ (1 / 2) * |Real.log Real.pi| +
        (1 / 2) * (|Real.eulerMascheroniConstant| + 4) + 1 := by positivity
    have hlin_nn : 0 ≤ (Real.pi ^ 2 / 12) * 2 + 340 * 16 := by positivity
    calc
      ‖-(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma (s / 2) -
          (s - 1)⁻¹ + logDeriv riemannZeta₁ s‖
        ≤ ((1 / 2) * |Real.log Real.pi| + (1 / 2) * (|Real.eulerMascheroniConstant| + 4) + 1) * 1 +
          ((Real.pi ^ 2 / 12) * 2 + 340 * 16) * ((n : ℝ) + 4) +
          (9 * Klog ^ 2) * ((n : ℝ) + 4) ^ 2 := by
            linarith [htri, h1, h2, h3, h4]
      _ ≤ ((1 / 2) * |Real.log Real.pi| + (1 / 2) * (|Real.eulerMascheroniConstant| + 4) + 1) *
            ((n : ℝ) + 4) ^ 2 +
          ((Real.pi ^ 2 / 12) * 2 + 340 * 16) * ((n : ℝ) + 4) ^ 2 +
          (9 * Klog ^ 2) * ((n : ℝ) + 4) ^ 2 := by
            gcongr
      _ = C * ((n : ℝ) + 4) ^ 2 := by dsimp only [C]; ring
  -- Extend from `x ∈ [1/2, 2]` with `+ i * T n` to all `x ∈ [-1, 2]` and both `± i * T n`.
  intro n x hx
  have hTn_ne : T n ≠ 0 := by
    have : (2 : ℝ) ≤ T n := by linarith [(hT_range n).1, Nat.cast_nonneg (α := ℝ) n]
    linarith
  have hplus : ‖logDeriv completedRiemannZeta ((x : ℂ) + (T n : ℂ) * Complex.I)‖ ≤
      C * ((n : ℝ) + 4) ^ 2 := by
    rcases le_or_gt (1 / 2 : ℝ) x with hx_ge | hx_lt
    · exact hright n x ⟨hx_ge, hx.2⟩
    · rw [norm_logDeriv_completedRiemannZeta_reflect_re hTn_ne]
      exact hright n (1 - x) ⟨by linarith, by linarith [hx.1]⟩
  exact ⟨hplus, by rwa [norm_logDeriv_completedRiemannZeta_sub_I hTn_ne]⟩

end HilbertPolya
