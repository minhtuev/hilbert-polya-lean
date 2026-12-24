import HilbertPolya.Analytic.RectResidue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# `HilbertPolya.PrimeEstimate.ElemRect`

Elementary rectangular contour bounds for vertical strips in the explicit formula.
-/

open Complex Filter Topology MeasureTheory Set
open scoped Real

namespace HilbertPolya

/-! ### Part 1: Elementary Numerical Bounds for `π` and `exp π` -/

private lemma exp_pi_gt_22_92 : (22.92 : ℝ) < Real.exp Real.pi := by
  have h1 : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h3 : (20.085 : ℝ) < Real.exp 3 := by
    have hpow : (2.71828 : ℝ) ^ (3 : ℕ) < (Real.exp 1) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have hexp3 : (Real.exp 1) ^ (3 : ℕ) = Real.exp 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hexp3] at hpow
    linarith [show (20.085 : ℝ) < (2.71828 : ℝ) ^ (3 : ℕ) by norm_num]
  have hfrac : (1.1415 : ℝ) ≤ Real.exp (0.1415 : ℝ) := by
    linarith [Real.add_one_le_exp (0.1415 : ℝ)]
  have h314 : Real.exp (3.1415 : ℝ) = Real.exp 3 * Real.exp (0.1415 : ℝ) := by
    rw [← Real.exp_add]
    norm_num
  have hpi : Real.exp (3.1415 : ℝ) < Real.exp Real.pi :=
    Real.exp_lt_exp.mpr Real.pi_gt_d4
  nlinarith

private lemma two_div_pi_exp_pi_lt :
    2 * Real.exp (-Real.pi) / (Real.pi * (1 - Real.exp (-3 * Real.pi))) < 1 / 35 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hexp : (22.92 : ℝ) < Real.exp Real.pi := exp_pi_gt_22_92
  have hexp_pos : 0 < Real.exp Real.pi := Real.exp_pos Real.pi
  have hexp3 : (12000 : ℝ) < Real.exp (3 * Real.pi) := by
    have hpow : (22.92 : ℝ) ^ (3 : ℕ) < (Real.exp Real.pi) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ hexp (by norm_num) (by norm_num)
    have heq : (Real.exp Real.pi) ^ (3 : ℕ) = Real.exp (3 * Real.pi) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [heq] at hpow
    linarith [show (12000 : ℝ) < (22.92 : ℝ) ^ (3 : ℕ) by norm_num]
  have hneg3 : Real.exp (-3 * Real.pi) < 1 / 12000 := by
    have heq : Real.exp (-3 * Real.pi) = (Real.exp (3 * Real.pi))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [heq, one_div]
    exact inv_strictAnti₀ (by norm_num) hexp3
  have hden1 : (11999 / 12000 : ℝ) < 1 - Real.exp (-3 * Real.pi) := by linarith
  have hden_pos : 0 < Real.pi * (1 - Real.exp (-3 * Real.pi)) :=
    mul_pos Real.pi_pos (by linarith)
  have h12 : (3.1415 * (11999 / 12000) : ℝ) < Real.pi * (1 - Real.exp (-3 * Real.pi)) := by
    nlinarith
  have h123 : (70 : ℝ) < Real.pi * (1 - Real.exp (-3 * Real.pi)) * Real.exp Real.pi := by
    nlinarith
  rw [div_lt_iff₀ hden_pos, Real.exp_neg, ← mul_lt_mul_iff_of_pos_right hexp_pos]
  have hcancel : 2 * (Real.exp Real.pi)⁻¹ * Real.exp Real.pi = 2 := by
    rw [mul_assoc, inv_mul_cancel₀ hexp_pos.ne', mul_one]
  rw [hcancel]
  linarith

/-! ### Part 2: Pointwise Geometric Bound on `evenKernel 0 t - 1` -/

private lemma hasSum_evenKernel_zero_sub_one {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t))
      (HurwitzZeta.evenKernel 0 t - 1) := by
  have h := HurwitzZeta.hasSum_nat_cosKernel₀ (0 : ℝ) ht
  have h0 : ((0 : ℝ) : UnitAddCircle) = 0 := by norm_cast
  rw [h0, ← HurwitzZeta.evenKernel_eq_cosKernel_of_zero] at h
  refine h.congr_fun fun n => ?_
  simp

private lemma evenKernel_zero_sub_one_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ HurwitzZeta.evenKernel 0 t - 1 := by
  rw [← (hasSum_evenKernel_zero_sub_one ht).tsum_eq]
  exact tsum_nonneg fun n => mul_nonneg (by norm_num) (Real.exp_pos _).le

private lemma evenKernel_zero_sub_one_le {t : ℝ} (ht : 1 ≤ t) :
    HurwitzZeta.evenKernel 0 t - 1 ≤
      (2 / (1 - Real.exp (-3 * Real.pi))) * Real.exp (-Real.pi * t) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hsum1 := hasSum_evenKernel_zero_sub_one ht0
  have hq_nonneg : 0 ≤ Real.exp (-3 * Real.pi) := (Real.exp_pos _).le
  have hq_lt1 : Real.exp (-3 * Real.pi) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hsum2 : HasSum
      (fun n : ℕ => (2 * Real.exp (-Real.pi * t)) * (Real.exp (-3 * Real.pi)) ^ n)
      ((2 * Real.exp (-Real.pi * t)) * (1 - Real.exp (-3 * Real.pi))⁻¹) :=
    (hasSum_geometric_of_lt_one hq_nonneg hq_lt1).mul_left _
  have hle : HurwitzZeta.evenKernel 0 t - 1 ≤
      (2 * Real.exp (-Real.pi * t)) * (1 - Real.exp (-3 * Real.pi))⁻¹ := by
    refine hasSum_le (fun n => ?_) hsum1 hsum2
    have hsq : (1 : ℝ) + 3 * (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
      rcases n with _ | m
      · norm_num
      · push_cast; nlinarith
    have hexp_le : -Real.pi * ((n : ℝ) + 1) ^ 2 * t ≤
        -Real.pi * t + (n : ℝ) * (-3 * Real.pi) := by
      have hpt : 0 ≤ Real.pi * t := mul_nonneg Real.pi_pos.le ht0.le
      have h3pn : 0 ≤ 3 * Real.pi * (n : ℝ) := by positivity
      have h1 : -Real.pi * ((n : ℝ) + 1) ^ 2 * t ≤ -Real.pi * (1 + 3 * (n : ℝ)) * t := by
        nlinarith
      have h2 : -Real.pi * (1 + 3 * (n : ℝ)) * t ≤ -Real.pi * t + (n : ℝ) * (-3 * Real.pi) := by
        nlinarith
      linarith
    calc 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)
        ≤ 2 * Real.exp (-Real.pi * t + (n : ℝ) * (-3 * Real.pi)) := by
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
      _ = (2 * Real.exp (-Real.pi * t)) * (Real.exp (-3 * Real.pi)) ^ n := by
          rw [Real.exp_add, Real.exp_nat_mul, mul_assoc]
  linarith [show (2 * Real.exp (-Real.pi * t)) * (1 - Real.exp (-3 * Real.pi))⁻¹ =
      (2 / (1 - Real.exp (-3 * Real.pi))) * Real.exp (-Real.pi * t) by ring]

/-! ### Part 3: Exact Integral Formula for `completedRiemannZeta₀` on `(1, ∞)` -/

private lemma mellinConvergent_hurwitzZero_f_modif (z : ℂ) :
    MellinConvergent (HurwitzZeta.hurwitzEvenFEPair 0).f_modif z := by
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  obtain ⟨_, ht⟩ := exists_gt z.re
  obtain ⟨_, hu⟩ := exists_lt z.re
  exact mellinConvergent_of_isBigO_rpow P.hf_modif_int
    (P.isStrongFEPair_toStrongFEPair.hf_top _) ht
    (P.isStrongFEPair_toStrongFEPair.hf_zero _) hu

private lemma hurwitzZero_f_modif_eq_on_Ioi_one {t : ℝ} (ht : 1 < t) :
    (HurwitzZeta.hurwitzEvenFEPair 0).f_modif t =
      ((HurwitzZeta.evenKernel 0 t - 1 : ℝ) : ℂ) := by
  simp only [WeakFEPair.f_modif, Pi.add_apply,
    indicator_of_mem (mem_Ioi.mpr ht),
    indicator_of_notMem (notMem_Ioo_of_ge ht.le), add_zero,
    HurwitzZeta.hurwitzEvenFEPair, Function.comp_apply, ite_true, ofReal_sub, ofReal_one]

/-- Exact Riemann theta-integral representation of `completedRiemannZeta₀ s` on `(1, ∞)`. -/
theorem completedRiemannZeta₀_eq_integral_Ioi_one (s : ℂ) :
    completedRiemannZeta₀ s =
      (1 / 2 : ℂ) * ∫ t in Ioi (1 : ℝ),
        ((t : ℂ) ^ (s / 2 - 1) + (t : ℂ) ^ ((1 - s) / 2 - 1)) *
          ((HurwitzZeta.evenKernel 0 t - 1 : ℝ) : ℂ) := by
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  have hdef : completedRiemannZeta₀ s = (1 / 2 : ℂ) * mellin P.f_modif (s / 2) := by
    change (P.Λ₀ (s / 2)) / 2 = _
    rw [WeakFEPair.Λ₀, div_eq_mul_inv, mul_comm, one_div]
  rw [hdef]
  congr 1
  -- Split `mellin P.f_modif (s / 2)` over `Ioo 0 1` and `Ioi 1`.
  have hint_all : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s / 2 - 1) • P.f_modif t) (Ioi 0) :=
    mellinConvergent_hurwitzZero_f_modif (s / 2)
  have hint_Ioo : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s / 2 - 1) • P.f_modif t) (Ioo 0 1) :=
    hint_all.mono_set Ioo_subset_Ioi_self
  have hint_Ioi1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s / 2 - 1) • P.f_modif t) (Ioi 1) :=
    hint_all.mono_set (Ioi_subset_Ioi zero_le_one)
  have hae_set : (Ioi (0 : ℝ)) =ᵐ[volume] (Ioo (0 : ℝ) 1 ∪ Ioi (1 : ℝ)) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with x hx
    have hne : x ≠ 1 := by simpa using hx
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo]
    constructor
    · intro hpos
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hpos, hlt⟩
      · exact Or.inr hgt
    · rintro (⟨hpos, _⟩ | hgt)
      · exact hpos
      · linarith
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ioi (1 : ℝ)) :=
    Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, show (1 : ℝ) < x from h2]
  have hsplit : mellin P.f_modif (s / 2) =
      (∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (s / 2 - 1) • P.f_modif t) +
      (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s / 2 - 1) • P.f_modif t) := by
    unfold mellin
    rw [setIntegral_congr_set hae_set,
      setIntegral_union hdisj measurableSet_Ioi hint_Ioo hint_Ioi1]
  -- Transform the `Ioo 0 1` piece to `Ioi 1` via `t ↦ t⁻¹` and the functional equation `hf_modif_FE`.
  have hflip : (∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (s / 2 - 1) • P.f_modif t) =
      ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ ((1 - s) / 2 - 1) • P.f_modif t := by
    let g : ℝ → ℂ := (Ioo (0 : ℝ) 1).indicator P.f_modif
    have hg_eq : (∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (s / 2 - 1) • P.f_modif t) =
        mellin g (s / 2) := by
      unfold mellin
      symm
      calc ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s / 2 - 1) • g t
          = ∫ t in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator
              (fun t : ℝ => (t : ℂ) ^ (s / 2 - 1) • P.f_modif t) t := by
            refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
            simp only [g, indicator_smul]
        _ = ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (s / 2 - 1) • P.f_modif t := by
            rw [setIntegral_indicator measurableSet_Ioo,
              inter_eq_right.mpr Ioo_subset_Ioi_self]
    have hcomp := mellin_comp_rpow g (-(s / 2)) (-1)
    simp only [abs_neg, abs_one, inv_one, one_smul, ofReal_neg, ofReal_one,
      div_neg, div_one, neg_neg] at hcomp
    rw [hg_eq, ← hcomp]
    unfold mellin
    have hcongr : EqOn (fun t : ℝ => (t : ℂ) ^ (-(s / 2) - 1) • g (t ^ (-1 : ℝ)))
        ((Ioi (1 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ ((1 - s) / 2 - 1) • P.f_modif t))
        (Ioi (0 : ℝ)) := by
      intro t ht
      have ht_pos : 0 < t := ht
      dsimp only
      rw [Real.rpow_neg_one, ← one_div]
      by_cases h1 : 1 < t
      · have hinv : 1 / t ∈ Ioo (0 : ℝ) 1 :=
          ⟨one_div_pos.mpr ht_pos, (one_div_lt ht_pos zero_lt_one).mpr (by simpa using h1)⟩
        simp only [g, indicator_of_mem hinv, indicator_of_mem (mem_Ioi.mpr h1)]
        have hfe := P.hf_modif_FE t ht_pos
        have hgm : P.g_modif t = P.f_modif t := by
          simp only [WeakFEPair.g_modif, WeakFEPair.f_modif, P, HurwitzZeta.hurwitzEvenFEPair,
            HurwitzZeta.evenKernel_eq_cosKernel_of_zero, inv_one, ite_true]
        rw [hfe, hgm]
        change (t : ℂ) ^ (-(s / 2) - 1) •
            ((1 * ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ)) • P.f_modif t) =
            (t : ℂ) ^ ((1 - s) / 2 - 1) • P.f_modif t
        rw [one_mul, smul_smul, ofReal_cpow ht_pos.le, ← Complex.cpow_add _ _
          (ofReal_ne_zero.mpr ht_pos.ne')]
        congr 2
        push_cast
        ring
      · have hnot : 1 / t ∉ Ioo (0 : ℝ) 1 := by
          intro hmem
          have := (one_div_lt ht_pos zero_lt_one).mp hmem.2
          linarith
        simp only [g, indicator_of_notMem hnot, smul_zero,
          indicator_of_notMem (notMem_Ioi.mpr (not_lt.mp h1))]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]
  have hint_Ioi1_flip :
      IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((1 - s) / 2 - 1) • P.f_modif t) (Ioi 1) :=
    (mellinConvergent_hurwitzZero_f_modif ((1 - s) / 2)).mono_set (Ioi_subset_Ioi zero_le_one)
  rw [hsplit, hflip, ← integral_add hint_Ioi1_flip hint_Ioi1]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [hurwitzZero_f_modif_eq_on_Ioi_one ht]
  simp only [smul_eq_mul]
  ring

/-! ### Part 4: Elementary Bound `‖completedRiemannZeta₀ s‖ < 1 / 35` -/

private lemma integral_exp_neg_pi_Ioi_one :
    ∫ t in Ioi (1 : ℝ), Real.exp (-Real.pi * t) = Real.exp (-Real.pi) / Real.pi := by
  let F : ℝ → ℝ := fun t => -(Real.exp (-Real.pi * t) / Real.pi)
  have hderiv : ∀ x ∈ Ici (1 : ℝ), HasDerivAt F (Real.exp (-Real.pi * x)) x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => -Real.pi * t) (-Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (-Real.pi)
    have h2 := (h1.exp.div_const Real.pi).neg
    convert h2 using 1
    field_simp [Real.pi_ne_zero]
  have htend : Tendsto F atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ => -Real.pi * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos)
    have hexp : Tendsto (fun t : ℝ => Real.exp (-Real.pi * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlin
    simpa [F] using (hexp.div_const Real.pi).neg
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun x _ => (Real.exp_pos _).le) htend
  simp only [F, zero_sub, neg_neg, mul_one] at hval
  exact hval

private lemma integrableOn_exp_neg_pi_Ioi_one :
    IntegrableOn (fun t : ℝ => Real.exp (-Real.pi * t)) (Ioi (1 : ℝ)) := by
  let F : ℝ → ℝ := fun t => -(Real.exp (-Real.pi * t) / Real.pi)
  have hderiv : ∀ x ∈ Ici (1 : ℝ), HasDerivAt F (Real.exp (-Real.pi * x)) x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => -Real.pi * t) (-Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (-Real.pi)
    have h2 := (h1.exp.div_const Real.pi).neg
    convert h2 using 1
    field_simp [Real.pi_ne_zero]
  have htend : Tendsto F atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ => -Real.pi * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos)
    have hexp : Tendsto (fun t : ℝ => Real.exp (-Real.pi * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlin
    simpa [F] using (hexp.div_const Real.pi).neg
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x _ => (Real.exp_pos _).le) htend

/-- **PrimeJacobi §3.1 Strip Bound:** For `2/5 ≤ s.re ≤ 11/10`, `‖completedRiemannZeta₀ s‖ < 1 / 35`. -/
theorem norm_completedRiemannZeta₀_lt_one_div_35 {s : ℂ}
    (hlo : (2 / 5 : ℝ) ≤ s.re) (hhi : s.re ≤ 11 / 10) :
    ‖completedRiemannZeta₀ s‖ < 1 / 35 := by
  rw [completedRiemannZeta₀_eq_integral_Ioi_one s, norm_mul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hhalf]
  set C : ℝ := 4 / (1 - Real.exp (-3 * Real.pi))
  have hden_pos : 0 < 1 - Real.exp (-3 * Real.pi) := by
    have : Real.exp (-3 * Real.pi) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    linarith
  have hbound_ae : ∀ t ∈ Ioi (1 : ℝ),
      ‖((t : ℂ) ^ (s / 2 - 1) + (t : ℂ) ^ ((1 - s) / 2 - 1)) *
        ((HurwitzZeta.evenKernel 0 t - 1 : ℝ) : ℂ)‖ ≤ C * Real.exp (-Real.pi * t) := by
    intro t ht
    have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht1
    have hnorm1 : ‖(t : ℂ) ^ (s / 2 - 1)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have hexp : (s / 2 - 1).re ≤ 0 := by simp; linarith
      exact Real.rpow_le_one_of_one_le_of_nonpos ht1 hexp
    have hnorm2 : ‖(t : ℂ) ^ ((1 - s) / 2 - 1)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have hexp : ((1 - s) / 2 - 1).re ≤ 0 := by simp; linarith
      exact Real.rpow_le_one_of_one_le_of_nonpos ht1 hexp
    have hsum_norm : ‖(t : ℂ) ^ (s / 2 - 1) + (t : ℂ) ^ ((1 - s) / 2 - 1)‖ ≤ 2 :=
      (norm_add_le _ _).trans (by linarith)
    have hker_nn : 0 ≤ HurwitzZeta.evenKernel 0 t - 1 := evenKernel_zero_sub_one_nonneg ht0
    have hker_le := evenKernel_zero_sub_one_le ht1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hker_nn]
    calc ‖(t : ℂ) ^ (s / 2 - 1) + (t : ℂ) ^ ((1 - s) / 2 - 1)‖ * (HurwitzZeta.evenKernel 0 t - 1)
        ≤ 2 * ((2 / (1 - Real.exp (-3 * Real.pi))) * Real.exp (-Real.pi * t)) :=
          mul_le_mul hsum_norm hker_le hker_nn (by norm_num)
      _ = C * Real.exp (-Real.pi * t) := by simp only [C]; ring
  have hint_dom : IntegrableOn (fun t : ℝ => C * Real.exp (-Real.pi * t)) (Ioi (1 : ℝ)) :=
    integrableOn_exp_neg_pi_Ioi_one.const_mul C
  have hint_le : ‖∫ t in Ioi (1 : ℝ),
        ((t : ℂ) ^ (s / 2 - 1) + (t : ℂ) ^ ((1 - s) / 2 - 1)) *
          ((HurwitzZeta.evenKernel 0 t - 1 : ℝ) : ℂ)‖ ≤
      ∫ t in Ioi (1 : ℝ), C * Real.exp (-Real.pi * t) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on ?_ hint_dom measurableSet_Ioi hbound_ae
    -- Integrability of the norm follows from integrability of the integrand on `Ioi 1`.
    have h1 := (mellinConvergent_hurwitzZero_f_modif (s / 2)).mono_set (Ioi_subset_Ioi zero_le_one)
    have h2 := (mellinConvergent_hurwitzZero_f_modif ((1 - s) / 2)).mono_set
      (Ioi_subset_Ioi zero_le_one)
    have hadd : IntegrableOn
        (fun t : ℝ => ‖(t : ℂ) ^ (s / 2 - 1) • (HurwitzZeta.hurwitzEvenFEPair 0).f_modif t +
          (t : ℂ) ^ ((1 - s) / 2 - 1) • (HurwitzZeta.hurwitzEvenFEPair 0).f_modif t‖) (Ioi 1) :=
      (h1.add h2).norm
    exact IntegrableOn.congr_fun hadd (fun t ht => by
      rw [hurwitzZero_f_modif_eq_on_Ioi_one ht]
      simp only [smul_eq_mul]
      congr 1
      ring) measurableSet_Ioi
  have hval : (1 / 2 : ℝ) * ∫ t in Ioi (1 : ℝ), C * Real.exp (-Real.pi * t) =
      2 * Real.exp (-Real.pi) / (Real.pi * (1 - Real.exp (-3 * Real.pi))) := by
    rw [integral_const_mul, integral_exp_neg_pi_Ioi_one]
    simp only [C]
    field_simp [Real.pi_ne_zero, hden_pos.ne']
    ring
  calc (1 / 2 : ℝ) * ‖∫ t in Ioi (1 : ℝ),
          ((t : ℂ) ^ (s / 2 - 1) + (t : ℂ) ^ ((1 - s) / 2 - 1)) *
            ((HurwitzZeta.evenKernel 0 t - 1 : ℝ) : ℂ)‖
      ≤ (1 / 2 : ℝ) * ∫ t in Ioi (1 : ℝ), C * Real.exp (-Real.pi * t) :=
        mul_le_mul_of_nonneg_left hint_le (by norm_num)
    _ = 2 * Real.exp (-Real.pi) / (Real.pi * (1 - Real.exp (-3 * Real.pi))) := hval
    _ < 1 / 35 := two_div_pi_exp_pi_lt

/-! ### Part 5: Elementary Zero-Free Rectangle `[2/5, 11/10] × [-23/4, 23/4]` -/

/-- Upper bound `‖s * (s - 1)‖ < 34` on `[2/5, 11/10] × [-23/4, 23/4]`. -/
theorem norm_mul_sub_one_lt_34 {s : ℂ}
    (hlo : (2 / 5 : ℝ) ≤ s.re) (hhi : s.re ≤ 11 / 10) (him : |s.im| ≤ 23 / 4) :
    ‖s * (s - 1)‖ < 34 := by
  have hre_sq : s.re ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := by nlinarith
  have hre1_sq : (s.re - 1) ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := by nlinarith
  have him_sq : s.im ^ 2 ≤ (23 / 4 : ℝ) ^ 2 := by
    have := abs_le.mp him
    nlinarith
  have hs_sq : ‖s‖ ^ 2 ≤ (11 / 10 : ℝ) ^ 2 + (23 / 4 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  have hs1_sq : ‖s - 1‖ ^ 2 ≤ (3 / 5 : ℝ) ^ 2 + (23 / 4 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im, sub_zero]
    nlinarith
  have hprod_sq : ‖s * (s - 1)‖ ^ 2 < (34 : ℝ) ^ 2 := by
    rw [norm_mul, mul_pow]
    have h1 : 0 ≤ ‖s‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖s - 1‖ ^ 2 := sq_nonneg _
    have hnum : ((11 / 10 : ℝ) ^ 2 + (23 / 4 : ℝ) ^ 2) *
        ((3 / 5 : ℝ) ^ 2 + (23 / 4 : ℝ) ^ 2) < (34 : ℝ) ^ 2 := by norm_num
    nlinarith
  nlinarith [norm_nonneg (s * (s - 1))]

/-- Strong quantitative lower bound `1 / 35 < ‖xiEntire s‖` on `[2/5, 11/10] × [-23/4, 23/4]`. -/
theorem one_div_35_lt_norm_xiEntire_on_rect {s : ℂ}
    (hlo : (2 / 5 : ℝ) ≤ s.re) (hhi : s.re ≤ 11 / 10) (him : |s.im| ≤ 23 / 4) :
    (1 / 35 : ℝ) < ‖xiEntire s‖ := by
  have h1 : ‖s * (s - 1)‖ < 34 := norm_mul_sub_one_lt_34 hlo hhi him
  have h2 : ‖completedRiemannZeta₀ s‖ < 1 / 35 :=
    norm_completedRiemannZeta₀_lt_one_div_35 hlo hhi
  have hprod : ‖s * (s - 1) * completedRiemannZeta₀ s‖ < 34 / 35 := by
    rw [norm_mul]
    have hnn1 : 0 ≤ ‖s * (s - 1)‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖completedRiemannZeta₀ s‖ := norm_nonneg _
    nlinarith
  have htri : 1 - ‖s * (s - 1) * completedRiemannZeta₀ s‖ ≤ ‖xiEntire s‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) (-(s * (s - 1) * completedRiemannZeta₀ s))
    rw [sub_neg_eq_add, add_comm, norm_one, norm_neg] at hrev
    simpa [xiEntire] using hrev
  linarith

/-- **PrimeJacobi §3.1 Exact Lower Bound:** `1 / 50 ≤ ‖xiEntire s‖` on `[2/5, 11/10] × [-23/4, 23/4]`. -/
theorem norm_xiEntire_ge_one_div_50_on_rect {s : ℂ}
    (hlo : (2 / 5 : ℝ) ≤ s.re) (hhi : s.re ≤ 11 / 10) (him : |s.im| ≤ 23 / 4) :
    (1 / 50 : ℝ) ≤ ‖xiEntire s‖ := by
  linarith [one_div_35_lt_norm_xiEntire_on_rect hlo hhi him]

/-- **PrimeJacobi §3.1 Zero-Free Box for `xiEntire`:** `xiEntire s ≠ 0` on `[2/5, 11/10] × [-23/4, 23/4]`. -/
theorem xiEntire_ne_zero_on_rect {s : ℂ}
    (hlo : (2 / 5 : ℝ) ≤ s.re) (hhi : s.re ≤ 11 / 10) (him : |s.im| ≤ 23 / 4) :
    xiEntire s ≠ 0 := by
  intro h0
  have hpos := one_div_35_lt_norm_xiEntire_on_rect hlo hhi him
  rw [h0, norm_zero] at hpos
  linarith

/-- **PrimeJacobi §3.1 Zero-Free Box for `riemannZeta`:** `riemannZeta s ≠ 0` on
`[2/5, 11/10] × [-23/4, 23/4]`. -/
theorem riemannZeta_ne_zero_on_rect {s : ℂ}
    (hlo : (2 / 5 : ℝ) ≤ s.re) (hhi : s.re ≤ 11 / 10) (him : |s.im| ≤ 23 / 4) :
    riemannZeta s ≠ 0 := by
  by_cases hre : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re hre
  · intro hζ
    have hnt : IsNontrivialZero s := ⟨hζ, by linarith, not_le.mp hre⟩
    exact xiEntire_ne_zero_on_rect hlo hhi him (xiEntire_eq_zero_iff.mpr hnt)

end HilbertPolya
