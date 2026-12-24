import HilbertPolya.Analytic.RectResidue
import HilbertPolya.PrimeEstimate.PrimeRamp
import HilbertPolya.PrimeEstimate.ThetaKernel
import HilbertPolya.PrimeEstimate.Commutator
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# `HilbertPolya.PrimeEstimate.ThetaTransform`

Bilateral Laplace transform identification of the theta kernel with the completed zeta function.
-/

open Complex Filter Topology MeasureTheory Set
open scoped Real

namespace HilbertPolya.PrimeEstimateTransform

/-! ### Shared Definitions Matching `Commutator` and `LaplaceIdentity` -/

/-- Auxiliary meromorphic multiplier `a(s)` (`PrimeJacobi §3.1`, identical to `primeAuxA`). -/
noncomputable def primeAuxA (s : ℂ) : ℂ :=
  s⁻¹ - 1 + (1 + (Real.eulerMascheroniConstant : ℂ)) * s +
    (1 / 2 : ℂ) * (Complex.digamma (s / 2) - (Real.log Real.pi : ℂ))

/-- Truncated prime-ramp Laplace integral `I_u(s) = ∫_{0 < r ≤ u} g(r) e^{-sr} dr`. -/
noncomputable def truncatedRampLaplace (u : ℝ) (s : ℂ) : ℂ :=
  ∫ r in Ioc (0 : ℝ) u, (primeRampLog r : ℂ) * Complex.exp (-s * (r : ℂ))

/-- Holomorphic approximant `P_u(s) = a(s) - s(s - 1) I_u(s)` on `{s : ℂ | 1 / 2 < s.re}`. -/
noncomputable def approxP (u : ℝ) (s : ℂ) : ℂ :=
  primeAuxA s - s * (s - 1) * truncatedRampLaplace u s

/-! ### Part 1: Continuity, Gaussian Domination, and Global Integrability of `thetaKtilde` -/

theorem continuous_thetaKtilde : Continuous thetaKtilde := by
  unfold thetaKtilde
  refine (Real.continuous_exp.comp (continuous_abs.div_const 2)).mul ?_
  have hcont_term : ∀ n : ℕ, Continuous (fun t : ℝ => thetaTerm t n) := fun n => by
    unfold thetaTerm
    have hw : Continuous (fun t : ℝ => Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * |t|)) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs)))
    exact ((continuous_const.mul (hw.pow 2)).sub (continuous_const.mul hw)).mul
      (Real.continuous_exp.comp hw.neg)
  have hsum_u : Summable (fun n : ℕ => (64 : ℝ) * (Real.exp (-(3 / 2 : ℝ))) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left 64
  refine continuous_tsum hcont_term hsum_u fun n t => ?_
  rw [Real.norm_of_nonneg (thetaTerm_pos t n).le]
  have hle := thetaTerm_le_geom t n
  have hexp_le1 : Real.exp (-(Real.pi / 2) * Real.exp (2 * |t|)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h1 : 0 ≤ Real.pi / 2 := by positivity
    have h2 : 0 ≤ Real.exp (2 * |t|) := (Real.exp_pos _).le
    nlinarith
  have hpow_nn : 0 ≤ (Real.exp (-(3 / 2 : ℝ))) ^ n := pow_nonneg (Real.exp_pos _).le n
  calc thetaTerm t n
      ≤ (64 * Real.exp (-(Real.pi / 2) * Real.exp (2 * |t|))) * (Real.exp (-(3 / 2 : ℝ))) ^ n :=
        hle
    _ ≤ (64 * 1) * (Real.exp (-(3 / 2 : ℝ))) ^ n := by
        exact mul_le_mul_of_nonneg_right (by linarith) hpow_nn
    _ = 64 * (Real.exp (-(3 / 2 : ℝ))) ^ n := by ring

theorem thetaKtilde_le_gauss (t : ℝ) :
    thetaKtilde t ≤ 128 * Real.exp (-3 * t ^ 2) := by
  have hdec := thetaKtilde_double_exp_decay t
  have hseries : 1 + 2 * |t| + 2 * t ^ 2 ≤ Real.exp (2 * |t|) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * |t|) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
    have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
    linarith [show (2 * |t|) ^ 2 / 2 = 2 * t ^ 2 by rw [mul_pow, hsq]; ring]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hexp_le : |t| / 2 - (Real.pi / 2) * Real.exp (2 * |t|) ≤ -3 * t ^ 2 := by
    have habs : 0 ≤ |t| := abs_nonneg t
    have hsq : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith
  exact hdec.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num))

private lemma exp_neg_three_sq_add_mul_le (a t : ℝ) :
    Real.exp (-3 * t ^ 2 + a * t) ≤ Real.exp (a ^ 2 / 8) * Real.exp (-t ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ (t - a / 4) ^ 2 := sq_nonneg _
  nlinarith

theorem integrable_thetaKtilde_mul_exp (s : ℂ) :
    Integrable (fun t : ℝ => (thetaKtilde t : ℂ) * Complex.exp (((1 / 2 : ℂ) - s) * (t : ℂ))) := by
  have hcont : Continuous
      (fun t : ℝ => (thetaKtilde t : ℂ) * Complex.exp (((1 / 2 : ℂ) - s) * (t : ℂ))) :=
    (Complex.continuous_ofReal.comp continuous_thetaKtilde).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  set a : ℝ := ((1 / 2 : ℂ) - s).re
  have hdom : Integrable (fun t : ℝ => (128 * Real.exp (a ^ 2 / 8)) * Real.exp (-(1 : ℝ) * t ^ 2)) :=
    (integrable_exp_neg_mul_sq zero_lt_one).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (thetaKtilde_pos t).le, Complex.norm_exp]
  have hre : (((1 / 2 : ℂ) - s) * (t : ℂ)).re = a * t := by
    simp [a, Complex.mul_re]
  rw [hre]
  calc thetaKtilde t * Real.exp (a * t)
      ≤ (128 * Real.exp (-3 * t ^ 2)) * Real.exp (a * t) :=
        mul_le_mul_of_nonneg_right (thetaKtilde_le_gauss t) (Real.exp_pos _).le
    _ = 128 * Real.exp (-3 * t ^ 2 + a * t) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ 128 * (Real.exp (a ^ 2 / 8) * Real.exp (-t ^ 2)) :=
        mul_le_mul_of_nonneg_left (exp_neg_three_sq_add_mul_le a t) (by norm_num)
    _ = (128 * Real.exp (a ^ 2 / 8)) * Real.exp (-(1 : ℝ) * t ^ 2) := by
        rw [neg_one_mul]; ring

/-! ### Part 2: Exact Two-Sided Laplace Transform of `thetaKtilde` (`= (1/2) * xiEntire`) -/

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

private lemma completedRiemannZeta₀_eq_integral_Ioi_one_aux (s : ℂ) :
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

private lemma hasSum_psi {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t))
      ((HurwitzZeta.evenKernel 0 t - 1) / 2) := by
  have h := HurwitzZeta.hasSum_nat_cosKernel₀ (0 : ℝ) ht
  have h0 : ((0 : ℝ) : UnitAddCircle) = 0 := by norm_cast
  rw [h0, ← HurwitzZeta.evenKernel_eq_cosKernel_of_zero] at h
  have h2 := h.div_const 2
  refine h2.congr_fun fun n => ?_
  simp [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]

/-- Boundary identity at `x = 1` from differentiating Jacobi theta modularity
`evenKernel 0 x = x^(-1/2) * evenKernel 0 (1 / x)` at `x = 1`. -/
private lemma tsum_eight_pi_sq_sub_two_exp_eq_one :
    ∑' n : ℕ, (8 * Real.pi * ((n : ℝ) + 1) ^ 2 - 2) * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2) =
      1 := by
  let g : ℕ → ℝ → ℝ := fun n y => Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * y)
  let g' : ℕ → ℝ → ℝ := fun n y =>
    (-Real.pi * ((n : ℝ) + 1) ^ 2) * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * y)
  let u : ℕ → ℝ := fun n => 4 * (Real.exp (-(Real.pi / 4))) ^ n
  have hu : Summable u :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))).mul_left 4
  have hg : ∀ n y, y ∈ Ioi (1 / 2 : ℝ) → HasDerivAt (g n) (g' n y) y := fun n y _ => by
    have h1 : HasDerivAt (fun x : ℝ => -Real.pi * ((n : ℝ) + 1) ^ 2 * x)
        (-Real.pi * ((n : ℝ) + 1) ^ 2) y := by
      simpa only [mul_one, id_eq] using (hasDerivAt_id y).const_mul (-Real.pi * ((n : ℝ) + 1) ^ 2)
    have h2 := h1.exp
    convert h2 using 1
    simp only [g', mul_comm]
  have hg' : ∀ n y, y ∈ Ioi (1 / 2 : ℝ) → ‖g' n y‖ ≤ u n := fun n y hy => by
    have hy_gt : (1 / 2 : ℝ) < y := hy
    have ha_pos : 0 < Real.pi * ((n : ℝ) + 1) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (by linarith : -Real.pi * ((n : ℝ) + 1) ^ 2 ≤ 0),
      show -(-Real.pi * ((n : ℝ) + 1) ^ 2) = Real.pi * ((n : ℝ) + 1) ^ 2 by ring,
      abs_of_pos (Real.exp_pos _)]
    set w : ℝ := Real.pi / 2 * ((n : ℝ) + 1) ^ 2
    have hw_pos : 0 < w := by positivity
    have h1 : Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * y) ≤ Real.exp (-w) := by
      apply Real.exp_le_exp.mpr
      dsimp [w]; nlinarith
    have h2 : w * Real.exp (-w) ≤ 2 * Real.exp (-w / 2) := by
      have hlin : w / 2 ≤ Real.exp (w / 2) := by linarith [Real.add_one_le_exp (w / 2)]
      calc w * Real.exp (-w)
          = 2 * ((w / 2) * Real.exp (-w)) := by ring
        _ ≤ 2 * (Real.exp (w / 2) * Real.exp (-w)) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le) (by norm_num)
        _ = 2 * Real.exp (-w / 2) := by rw [← Real.exp_add]; congr 2; ring
    have h3 : Real.exp (-w / 2) ≤ (Real.exp (-(Real.pi / 4))) ^ n := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hn : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      dsimp [w]; nlinarith [Real.pi_pos]
    calc Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * y)
        ≤ (2 * w) * Real.exp (-w) := by
          have : Real.pi * ((n : ℝ) + 1) ^ 2 = 2 * w := by dsimp [w]; ring
          rw [this]
          exact mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 2 * (w * Real.exp (-w)) := by ring
      _ ≤ 2 * (2 * Real.exp (-w / 2)) := by linarith
      _ ≤ 4 * (Real.exp (-(Real.pi / 4))) ^ n := by linarith
  have h1_mem : (1 : ℝ) ∈ Ioi (1 / 2 : ℝ) := by norm_num
  have hg0 : Summable (fun n : ℕ => g n 1) := (hasSum_psi zero_lt_one).summable
  have hderiv_psi : HasDerivAt (fun x : ℝ => ∑' n : ℕ, g n x) (∑' n : ℕ, g' n 1) 1 :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi hg hg' h1_mem hg0 h1_mem
  have heq_ev : HurwitzZeta.evenKernel 0 =ᶠ[𝓝 (1 : ℝ)] fun x : ℝ => 1 + 2 * ∑' n : ℕ, g n x := by
    filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr zero_lt_one)] with x hx
    have hts := (hasSum_psi hx).tsum_eq
    change HurwitzZeta.evenKernel 0 x = 1 + 2 * ∑' n : ℕ, Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * x)
    rw [hts]; ring
  set L : ℝ := ∑' n : ℕ, g' n 1
  have hderiv_even : HasDerivAt (HurwitzZeta.evenKernel 0) (2 * L) 1 := by
    have h1 : HasDerivAt (fun x : ℝ => 1 + 2 * ∑' n : ℕ, g n x) (2 * L) 1 := by
      simpa using (hderiv_psi.const_mul 2).const_add 1
    exact h1.congr_of_eventuallyEq heq_ev
  -- Differentiate the functional equation `evenKernel 0 x = x^(-1/2) * evenKernel 0 (1 / x)` at `x = 1`.
  have hfe_ev : HurwitzZeta.evenKernel 0 =ᶠ[𝓝 (1 : ℝ)]
      fun x : ℝ => x ^ (-(1 / 2 : ℝ)) * HurwitzZeta.evenKernel 0 (x⁻¹) := by
    filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr zero_lt_one)] with x hx
    have hfe := HurwitzZeta.evenKernel_functional_equation 0 x
    rw [← HurwitzZeta.evenKernel_eq_cosKernel_of_zero, one_div, one_div,
      ← Real.rpow_neg (le_of_lt hx)] at hfe
    simpa only [one_div] using hfe
  have hderiv_pow : HasDerivAt (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ)) 1 := by
    simpa using Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))
  have hderiv_inv : HasDerivAt (fun x : ℝ => HurwitzZeta.evenKernel 0 (x⁻¹)) (-(2 * L)) 1 := by
    have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-1 : ℝ) 1 := by
      convert hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0) using 1
      norm_num
    have hderiv_even' : HasDerivAt (HurwitzZeta.evenKernel 0) (2 * L) (1 : ℝ)⁻¹ := by
      simpa only [inv_one] using hderiv_even
    have hcomp := hderiv_even'.comp (1 : ℝ) hinv
    simpa only [Function.comp_def, mul_neg_one] using hcomp
  have hderiv_rhs : HasDerivAt
      (fun x : ℝ => x ^ (-(1 / 2 : ℝ)) * HurwitzZeta.evenKernel 0 (x⁻¹))
      (-(1 / 2 : ℝ) * HurwitzZeta.evenKernel 0 1 + 1 * (-(2 * L))) 1 := by
    have hm : HasDerivAt (fun x : ℝ => x ^ (-(1 / 2 : ℝ)) * HurwitzZeta.evenKernel 0 (x⁻¹))
        ((-(1 / 2 : ℝ)) * HurwitzZeta.evenKernel 0 (1 : ℝ)⁻¹ +
          (1 : ℝ) ^ (-(1 / 2 : ℝ)) * (-(2 * L))) 1 := hderiv_pow.mul hderiv_inv
    simpa only [inv_one, Real.one_rpow] using hm
  have hderiv_rhs' : HasDerivAt (HurwitzZeta.evenKernel 0)
      (-(1 / 2 : ℝ) * HurwitzZeta.evenKernel 0 1 + 1 * (-(2 * L))) 1 :=
    hderiv_rhs.congr_of_eventuallyEq hfe_ev
  have hL_eq : 2 * L = -(1 / 2 : ℝ) * HurwitzZeta.evenKernel 0 1 + 1 * (-(2 * L)) :=
    hderiv_even.unique hderiv_rhs'
  have heven1 : HurwitzZeta.evenKernel 0 1 = 1 + 2 * ∑' n : ℕ, g n 1 := by
    have hts := (hasSum_psi zero_lt_one).tsum_eq
    change HurwitzZeta.evenKernel 0 1 = 1 + 2 * ∑' n : ℕ, Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * 1)
    rw [hts]; ring
  rw [heven1] at hL_eq
  have hcomb : -8 * L - 2 * ∑' n : ℕ, g n 1 = 1 := by linarith
  have hsum_g' : Summable (fun n : ℕ => g' n 1) :=
    hu.of_norm_bounded fun n => hg' n 1 h1_mem
  have htsum_eq : ∑' n : ℕ, (8 * Real.pi * ((n : ℝ) + 1) ^ 2 - 2) *
      Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2) = -8 * L - 2 * ∑' n : ℕ, g n 1 := by
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← (hsum_g'.mul_left (-8)).tsum_sub (hg0.mul_left 2)]
    congr 1; ext n
    simp only [g, g', mul_one]
    ring
  rw [htsum_eq, hcomb]

/-- Elementary polynomial-times-exponential bound on `[1, ∞)`:
for any `k : ℕ`, `x^k * exp(-c * x) ≤ (k! / c^k) * exp(-(c / 2) * x)`?
Even simpler: for any `c > 0` and `x ≥ 0`, `x^k ≤ (k! / c^k) * exp(c * x)`. -/
private lemma rpow_le_const_mul_exp {r c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → x ^ r ≤ C * Real.exp (c * x) := by
  let k : ℕ := Nat.ceil (max r 0)
  refine ⟨((k.factorial : ℝ) / c ^ k), by positivity, fun x hx => ?_⟩
  have hxk : x ^ r ≤ x ^ (k : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx ((le_max_left r 0).trans (Nat.le_ceil _))
  rw [Real.rpow_natCast] at hxk
  have hexp := Real.pow_div_factorial_le_exp (c * x) (by positivity) k
  rw [mul_pow] at hexp
  have hck : 0 < c ^ k := pow_pos hc k
  have hkfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h1 : x ^ k ≤ ((k.factorial : ℝ) / c ^ k) * Real.exp (c * x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hck]
    rw [div_le_iff₀ hkfac] at hexp
    linarith
  exact hxk.trans h1

private lemma continuousOn_ofReal_cpow_Ioi_one (β : ℂ) :
    ContinuousOn (fun x : ℝ => (x : ℂ) ^ β) (Ioi (1 : ℝ)) := by
  refine continuousOn_of_forall_continuousAt fun x hx => ?_
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  exact (continuousAt_cpow_const (Or.inl (by simpa using hx0))).comp
    Complex.continuous_ofReal.continuousAt

private lemma continuous_poly_exp_real (a : ℝ) :
    Continuous (fun x : ℝ => (4 * (a * x) ^ 2 - 6 * (a * x)) * Real.exp (-a * x)) :=
  (((continuous_const.mul ((continuous_const.mul continuous_id).pow 2)).sub
    (continuous_const.mul (continuous_const.mul continuous_id))).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)))

/-- Termwise integration by parts on `(1, ∞)` for `a = π (n + 1)^2` and exponent `α : ℂ`. -/
private lemma termwise_ibp_Ioi_one (n : ℕ) (α : ℂ) :
    let a : ℝ := Real.pi * ((n : ℝ) + 1) ^ 2
    (∫ x in Ioi (1 : ℝ),
        (x : ℂ) ^ (α - 1) * (((4 * (a * x) ^ 2 - 6 * (a * x)) * Real.exp (-a * x) : ℝ) : ℂ)) -
      (4 * α ^ 2 - 2 * α) *
        (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (α - 1) * ((Real.exp (-a * x) : ℝ) : ℂ)) =
      (4 * (a : ℂ) + 4 * α - 2) * ((Real.exp (-a) : ℝ) : ℂ) := by
  intro a
  have ha_pos : 0 < a := by positivity
  let f1 : ℝ → ℂ := fun x =>
    (x : ℂ) ^ (α - 1) * (((4 * (a * x) ^ 2 - 6 * (a * x)) * Real.exp (-a * x) : ℝ) : ℂ)
  let f2 : ℝ → ℂ := fun x => (x : ℂ) ^ (α - 1) * ((Real.exp (-a * x) : ℝ) : ℂ)
  let F : ℝ → ℂ := fun x =>
    (-(4 * (a : ℂ)) * (x : ℂ) ^ (α + 1) - (4 * α - 2) * (x : ℂ) ^ α) *
      Complex.exp (-(a : ℂ) * (x : ℂ))
  -- Antiderivative identity on `Ici 1`.
  have hderiv : ∀ x ∈ Ici (1 : ℝ),
      HasDerivAt F (f1 x - (4 * α ^ 2 - 2 * α) * f2 x) x := fun x hx => by
    have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
    have hxc_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    have hpow : ∀ β : ℂ, HasDerivAt (fun t : ℝ => (t : ℂ) ^ β) (β * (x : ℂ) ^ (β - 1)) x :=
      fun β => by
        have hev : (fun t : ℝ => (t : ℂ) ^ β) =ᶠ[𝓝 x]
            fun t : ℝ => Complex.exp (β * (Real.log t : ℂ)) := by
          filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hx_pos)] with t ht
          have ht0 : (0 : ℝ) < t := ht
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
            ← Complex.ofReal_log ht0.le, mul_comm]
        have hlog : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
          (Real.hasDerivAt_log hx_pos.ne').ofReal_comp
        have hexp_d : HasDerivAt (fun t : ℝ => Complex.exp (β * (Real.log t : ℂ)))
            (Complex.exp (β * (Real.log x : ℂ)) * (β * ((x⁻¹ : ℝ) : ℂ))) x :=
          (hlog.const_mul β).cexp
        have hval : Complex.exp (β * (Real.log x : ℂ)) * (β * ((x⁻¹ : ℝ) : ℂ)) =
            β * (x : ℂ) ^ (β - 1) := by
          have hcp : Complex.exp (β * (Real.log x : ℂ)) = (x : ℂ) ^ β := by
            rw [Complex.cpow_def_of_ne_zero hxc_ne, ← Complex.ofReal_log hx_pos.le, mul_comm]
          rw [hcp, Complex.ofReal_inv, Complex.cpow_sub _ _ hxc_ne, Complex.cpow_one, div_eq_mul_inv]
          ring
        rw [hval] at hexp_d
        exact hexp_d.congr_of_eventuallyEq hev
    have hpoly : HasDerivAt
        (fun t : ℝ => -(4 * (a : ℂ)) * (t : ℂ) ^ (α + 1) - (4 * α - 2) * (t : ℂ) ^ α)
        (-(4 * (a : ℂ)) * ((α + 1) * (x : ℂ) ^ ((α + 1) - 1)) -
          (4 * α - 2) * (α * (x : ℂ) ^ (α - 1))) x :=
      ((hpow (α + 1)).const_mul _).sub ((hpow α).const_mul _)
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-(a : ℂ) * (t : ℂ)))
        (-(a : ℂ) * Complex.exp (-(a : ℂ) * (x : ℂ))) x := by
      have hlin : HasDerivAt (fun t : ℝ => -(a : ℂ) * (t : ℂ)) (-(a : ℂ)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-(a : ℂ))
      have hd := hlin.cexp
      convert hd using 1
      ring
    have hprod : HasDerivAt F
        ((-(4 * (a : ℂ)) * ((α + 1) * (x : ℂ) ^ ((α + 1) - 1)) -
            (4 * α - 2) * (α * (x : ℂ) ^ (α - 1))) * Complex.exp (-(a : ℂ) * (x : ℂ)) +
          (-(4 * (a : ℂ)) * (x : ℂ) ^ (α + 1) - (4 * α - 2) * (x : ℂ) ^ α) *
            (-(a : ℂ) * Complex.exp (-(a : ℂ) * (x : ℂ)))) x :=
      hpoly.mul hexp
    convert hprod using 1
    have hx1 : (x : ℂ) ^ α = (x : ℂ) ^ (α - 1) * (x : ℂ) := by
      have h := Complex.cpow_add (x := (x : ℂ)) (α - 1) 1 hxc_ne
      rw [sub_add_cancel, Complex.cpow_one] at h
      exact h
    have hx2 : (x : ℂ) ^ (α + 1) = (x : ℂ) ^ (α - 1) * (x : ℂ) ^ (2 : ℕ) := by
      have h := Complex.cpow_add (x := (x : ℂ)) (α - 1) (2 : ℕ) hxc_ne
      rw [Complex.cpow_natCast, show (α - 1) + ((2 : ℕ) : ℂ) = α + 1 by push_cast; ring] at h
      exact h
    have hsub1 : (α + 1) - 1 = α := by ring
    have hexp_eq : ((Real.exp (-a * x) : ℝ) : ℂ) = Complex.exp (-(a : ℂ) * (x : ℂ)) := by
      rw [Complex.ofReal_exp]; push_cast; rfl
    simp only [f1, f2, hsub1, hx2, hx1, hexp_eq]
    push_cast
    ring
  -- Decay of `F x → 0` as `x → +∞`.
  have htend : Tendsto F atTop (𝓝 0) := by
    obtain ⟨C1, _, hC1⟩ := rpow_le_const_mul_exp (r := (α + 1).re) (c := a / 2) (half_pos ha_pos)
    obtain ⟨C2, _, hC2⟩ := rpow_le_const_mul_exp (r := α.re) (c := a / 2) (half_pos ha_pos)
    have hzero : Tendsto (fun x : ℝ =>
        (4 * a * C1 + ‖4 * α - 2‖ * C2) * Real.exp (-(a / 2) * x)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun x : ℝ => -(a / 2) * x) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos ha_pos))
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (4 * a * C1 + ‖4 * α - 2‖ * C2)
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    dsimp [F]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(a : ℂ) * (x : ℂ)).re = -a * x := by simp
    rw [hre]
    have h1 : ‖-(4 * (a : ℂ)) * (x : ℂ) ^ (α + 1) - (4 * α - 2) * (x : ℂ) ^ α‖ ≤
        (4 * a * C1 + ‖4 * α - 2‖ * C2) * Real.exp ((a / 2) * x) := by
      calc ‖-(4 * (a : ℂ)) * (x : ℂ) ^ (α + 1) - (4 * α - 2) * (x : ℂ) ^ α‖
          ≤ ‖-(4 * (a : ℂ)) * (x : ℂ) ^ (α + 1)‖ + ‖(4 * α - 2) * (x : ℂ) ^ α‖ := norm_sub_le _ _
        _ = 4 * a * x ^ (α + 1).re + ‖4 * α - 2‖ * x ^ α.re := by
            rw [norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg ha_pos.le, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
              Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        _ ≤ 4 * a * (C1 * Real.exp ((a / 2) * x)) +
              ‖4 * α - 2‖ * (C2 * Real.exp ((a / 2) * x)) := by
            gcongr
            · exact hC1 x hx
            · exact hC2 x hx
        _ = (4 * a * C1 + ‖4 * α - 2‖ * C2) * Real.exp ((a / 2) * x) := by ring
    calc ‖-(4 * (a : ℂ)) * (x : ℂ) ^ (α + 1) - (4 * α - 2) * (x : ℂ) ^ α‖ * Real.exp (-a * x)
        ≤ ((4 * a * C1 + ‖4 * α - 2‖ * C2) * Real.exp ((a / 2) * x)) * Real.exp (-a * x) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (4 * a * C1 + ‖4 * α - 2‖ * C2) * Real.exp (-(a / 2) * x) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  -- Integrability of `f1` and `f2` on `Ioi 1`.
  have hdom_exp : IntegrableOn (fun x : ℝ => Real.exp (-(a / 2) * x)) (Ioi (1 : ℝ)) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos ha_pos)) 1
  have hf1_int : IntegrableOn f1 (Ioi (1 : ℝ)) := by
    obtain ⟨C, _, hC⟩ := rpow_le_const_mul_exp (r := (α - 1).re + 2) (c := a / 2) (half_pos ha_pos)
    have hcont : ContinuousOn f1 (Ioi (1 : ℝ)) :=
      (continuousOn_ofReal_cpow_Ioi_one (α - 1)).mul
        (Complex.continuous_ofReal.comp (continuous_poly_exp_real a)).continuousOn
    refine (hdom_exp.const_mul ((4 * a ^ 2 + 6 * a) * C)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) ≤ x := le_of_lt hx
    have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx
    dsimp [f1]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    have hpoly : |4 * (a * x) ^ 2 - 6 * (a * x)| ≤ (4 * a ^ 2 + 6 * a) * x ^ (2 : ℝ) := by
      have hx_le : x ≤ x ^ 2 := by nlinarith
      rw [Real.rpow_two]
      calc |4 * (a * x) ^ 2 - 6 * (a * x)|
          ≤ |4 * (a * x) ^ 2| + |6 * (a * x)| := abs_sub _ _
        _ = 4 * a ^ 2 * x ^ 2 + 6 * a * x := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; ring
        _ ≤ 4 * a ^ 2 * x ^ 2 + 6 * a * x ^ 2 := by nlinarith
        _ = (4 * a ^ 2 + 6 * a) * x ^ 2 := by ring
    calc x ^ (α - 1).re * (|4 * (a * x) ^ 2 - 6 * (a * x)| * Real.exp (-a * x))
        ≤ x ^ (α - 1).re * (((4 * a ^ 2 + 6 * a) * x ^ (2 : ℝ)) * Real.exp (-a * x)) := by
          gcongr
      _ = (4 * a ^ 2 + 6 * a) * (x ^ ((α - 1).re + 2) * Real.exp (-a * x)) := by
          rw [Real.rpow_add hx0]; ring
      _ ≤ (4 * a ^ 2 + 6 * a) * ((C * Real.exp ((a / 2) * x)) * Real.exp (-a * x)) := by
          gcongr; exact hC x hx1
      _ = (4 * a ^ 2 + 6 * a) * C * Real.exp (-(a / 2) * x) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hf2_int : IntegrableOn f2 (Ioi (1 : ℝ)) := by
    obtain ⟨C, _, hC⟩ := rpow_le_const_mul_exp (r := (α - 1).re) (c := a / 2) (half_pos ha_pos)
    have hcont : ContinuousOn f2 (Ioi (1 : ℝ)) :=
      (continuousOn_ofReal_cpow_Ioi_one (α - 1)).mul
        (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    refine (hdom_exp.const_mul C).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) ≤ x := le_of_lt hx
    have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx
    dsimp [f2]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc x ^ (α - 1).re * Real.exp (-a * x)
        ≤ (C * Real.exp ((a / 2) * x)) * Real.exp (-a * x) :=
          mul_le_mul_of_nonneg_right (hC x hx1) (Real.exp_pos _).le
      _ = C * Real.exp (-(a / 2) * x) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (hf1_int.sub (hf2_int.const_mul (4 * α ^ 2 - 2 * α))) htend
  rw [integral_sub hf1_int (hf2_int.const_mul (4 * α ^ 2 - 2 * α)),
    integral_const_mul] at hval
  rw [hval]
  simp only [F, zero_sub, Complex.ofReal_one, Complex.one_cpow, mul_one, Complex.ofReal_exp]
  push_cast
  ring

private noncomputable def thetaSeriesVal (x : ℝ) : ℝ :=
  ∑' n : ℕ,
    (4 * (Real.pi * ((n : ℝ) + 1) ^ 2 * x) ^ 2 -
      6 * (Real.pi * ((n : ℝ) + 1) ^ 2 * x)) *
      Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * x)

private lemma integral_Ioi_one_thetaSeries_eq_xiEntire (s : ℂ) :
    ∫ x in Ioi (1 : ℝ),
      ((x : ℂ) ^ (s / 2 - 1) + (x : ℂ) ^ ((1 - s) / 2 - 1)) * (thetaSeriesVal x : ℂ) =
      xiEntire s := by
  let a : ℕ → ℝ := fun n => Real.pi * ((n : ℝ) + 1) ^ 2
  let W : ℝ → ℂ := fun x => (x : ℂ) ^ (s / 2 - 1) + (x : ℂ) ^ ((1 - s) / 2 - 1)
  let G1 : ℕ → ℝ → ℂ := fun n x =>
    W x * (((4 * (a n * x) ^ 2 - 6 * (a n * x)) * Real.exp (-a n * x) : ℝ) : ℂ)
  let G2 : ℕ → ℝ → ℂ := fun n x => W x * ((Real.exp (-a n * x) : ℝ) : ℂ)
  -- Common polynomial bound for `‖W x‖` on `x ≥ 1`.
  set R : ℝ := max (s / 2 - 1).re ((1 - s) / 2 - 1).re
  obtain ⟨CR, hCR_nn, hCR⟩ := rpow_le_const_mul_exp (r := R) (c := Real.pi / 4) (by positivity)
  have hW_bound : ∀ x : ℝ, 1 ≤ x → ‖W x‖ ≤ (2 * CR) * Real.exp ((Real.pi / 4) * x) := fun x hx => by
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    calc ‖W x‖
        ≤ ‖(x : ℂ) ^ (s / 2 - 1)‖ + ‖(x : ℂ) ^ ((1 - s) / 2 - 1)‖ := norm_add_le _ _
      _ = x ^ (s / 2 - 1).re + x ^ ((1 - s) / 2 - 1).re := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      _ ≤ x ^ R + x ^ R := add_le_add
          (Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _))
          (Real.rpow_le_rpow_of_exponent_le hx (le_max_right _ _))
      _ = 2 * x ^ R := by ring
      _ ≤ 2 * (CR * Real.exp ((Real.pi / 4) * x)) := by linarith [hCR x hx]
      _ = (2 * CR) * Real.exp ((Real.pi / 4) * x) := by ring
  have hW_cont : ContinuousOn W (Ioi (1 : ℝ)) :=
    (continuousOn_ofReal_cpow_Ioi_one (s / 2 - 1)).add
      (continuousOn_ofReal_cpow_Ioi_one ((1 - s) / 2 - 1))
  -- Exponential integral domination for both `G1` and `G2`.
  have hint_exp_pi : IntegrableOn (fun x : ℝ => Real.exp (-(Real.pi / 4) * x)) (Ioi (1 : ℝ)) :=
    integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 1
  have hq_nn : 0 ≤ Real.exp (-(Real.pi / 2)) := (Real.exp_pos _).le
  have hq_lt1 : Real.exp (-(Real.pi / 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  -- Pointwise bound `|4 w^2 - 6 w| exp(-w) ≤ 76 exp(-w / 2)` for all `w ≥ 0`.
  have hquad_exp : ∀ w : ℝ, 0 ≤ w →
      |4 * w ^ 2 - 6 * w| * Real.exp (-w) ≤ 76 * Real.exp (-w / 2) := by
    intro w hw
    have h1 : w / 4 ≤ Real.exp (w / 4) := by linarith [Real.add_one_le_exp (w / 4)]
    have hsq : w ^ 2 ≤ 16 * Real.exp (w / 2) := by
      have h2 : (w / 4) ^ 2 ≤ Real.exp (w / 4) ^ 2 := by nlinarith
      have hexp2 : Real.exp (w / 4) ^ 2 = Real.exp (w / 2) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hexp2] at h2; linarith
    have hlin : w ≤ 2 * Real.exp (w / 2) := by linarith [Real.add_one_le_exp (w / 2)]
    have habs : |4 * w ^ 2 - 6 * w| ≤ 4 * w ^ 2 + 6 * w := by
      calc |4 * w ^ 2 - 6 * w| ≤ |4 * w ^ 2| + |6 * w| := abs_sub _ _
        _ = 4 * w ^ 2 + 6 * w := by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have h76 : |4 * w ^ 2 - 6 * w| ≤ 76 * Real.exp (w / 2) := by linarith
    calc |4 * w ^ 2 - 6 * w| * Real.exp (-w)
        ≤ (76 * Real.exp (w / 2)) * Real.exp (-w) :=
          mul_le_mul_of_nonneg_right h76 (Real.exp_pos _).le
      _ = 76 * Real.exp (-w / 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have ha_ge : ∀ n : ℕ, ∀ x : ℝ, 1 ≤ x →
      -(a n * x) / 2 ≤ -(Real.pi / 2) * x + (n : ℝ) * (-(Real.pi / 2)) := fun n x hx => by
    have hnsq : (1 : ℝ) + (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hpx : 0 ≤ (Real.pi / 2) * x := by positivity
    have hpn : 0 ≤ (Real.pi / 2) * (n : ℝ) := by positivity
    dsimp [a]
    nlinarith [Real.pi_pos]
  -- Integrability and summable norm-integral bounds for `G1` and `G2`.
  have hG1_bound : ∀ n : ℕ, ∀ x ∈ Ioi (1 : ℝ),
      ‖G1 n x‖ ≤ (152 * CR * (Real.exp (-(Real.pi / 2))) ^ n) *
        Real.exp (-(Real.pi / 4) * x) := fun n x hx => by
    have hx1 : (1 : ℝ) ≤ x := le_of_lt hx
    have hw_nn : 0 ≤ a n * x := by positivity
    dsimp [G1]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := hW_bound x hx1
    have h2 := hquad_exp (a n * x) hw_nn
    have h3 : Real.exp (-(a n * x) / 2) ≤
        Real.exp (-(Real.pi / 2) * x) * (Real.exp (-(Real.pi / 2))) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (ha_ge n x hx1)
    calc ‖W x‖ * (|4 * (a n * x) ^ 2 - 6 * (a n * x)| * Real.exp (-a n * x))
        ≤ ((2 * CR) * Real.exp ((Real.pi / 4) * x)) * (76 * Real.exp (-(a n * x) / 2)) := by
          have : Real.exp (-a n * x) = Real.exp (-(a n * x)) := by ring_nf
          rw [this]
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ ((2 * CR) * Real.exp ((Real.pi / 4) * x)) *
            (76 * (Real.exp (-(Real.pi / 2) * x) * (Real.exp (-(Real.pi / 2))) ^ n)) := by
          gcongr
      _ = (152 * CR * (Real.exp (-(Real.pi / 2))) ^ n) * Real.exp (-(Real.pi / 4) * x) := by
          have hexp : Real.exp ((Real.pi / 4) * x) * Real.exp (-(Real.pi / 2) * x) =
              Real.exp (-(Real.pi / 4) * x) := by rw [← Real.exp_add]; congr 1; ring
          rw [← hexp]; ring
  have hG2_bound : ∀ n : ℕ, ∀ x ∈ Ioi (1 : ℝ),
      ‖G2 n x‖ ≤ (2 * CR * (Real.exp (-(Real.pi / 2))) ^ n) *
        Real.exp (-(Real.pi / 4) * x) := fun n x hx => by
    have hx1 : (1 : ℝ) ≤ x := le_of_lt hx
    have hw_nn : 0 ≤ a n * x := by positivity
    dsimp [G2]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 := hW_bound x hx1
    have h2 : Real.exp (-a n * x) ≤ Real.exp (-(a n * x) / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (-(a n * x) / 2) ≤
        Real.exp (-(Real.pi / 2) * x) * (Real.exp (-(Real.pi / 2))) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (ha_ge n x hx1)
    calc ‖W x‖ * Real.exp (-a n * x)
        ≤ ((2 * CR) * Real.exp ((Real.pi / 4) * x)) *
            (Real.exp (-(Real.pi / 2) * x) * (Real.exp (-(Real.pi / 2))) ^ n) :=
          mul_le_mul h1 (h2.trans h3) (Real.exp_pos _).le (by positivity)
      _ = (2 * CR * (Real.exp (-(Real.pi / 2))) ^ n) * Real.exp (-(Real.pi / 4) * x) := by
          have hexp : Real.exp ((Real.pi / 4) * x) * Real.exp (-(Real.pi / 2) * x) =
              Real.exp (-(Real.pi / 4) * x) := by rw [← Real.exp_add]; congr 1; ring
          rw [← hexp]; ring
  have hG1_int : ∀ n : ℕ, IntegrableOn (G1 n) (Ioi (1 : ℝ)) := fun n => by
    have hcont : ContinuousOn (G1 n) (Ioi (1 : ℝ)) :=
      hW_cont.mul (Complex.continuous_ofReal.comp (continuous_poly_exp_real (a n))).continuousOn
    exact (hint_exp_pi.const_mul _).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hG1_bound n x hx)
  have hG2_int : ∀ n : ℕ, IntegrableOn (G2 n) (Ioi (1 : ℝ)) := fun n => by
    have hcont : ContinuousOn (G2 n) (Ioi (1 : ℝ)) :=
      hW_cont.mul (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    exact (hint_exp_pi.const_mul _).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hG2_bound n x hx)
  have hG1_sum : Summable (fun n : ℕ => ∫ x in Ioi (1 : ℝ), ‖G1 n x‖) := by
    have hmaj : Summable (fun n : ℕ =>
        (152 * CR * (Real.exp (-(Real.pi / 2))) ^ n) *
          ∫ x in Ioi (1 : ℝ), Real.exp (-(Real.pi / 4) * x)) :=
      ((summable_geometric_of_lt_one hq_nn hq_lt1).mul_left (152 * CR)).mul_right _
    refine Summable.of_nonneg_of_le
      (fun n => integral_nonneg fun x => norm_nonneg _) (fun n => ?_) hmaj
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hG1_int n).norm (hint_exp_pi.const_mul _) measurableSet_Ioi
      (hG1_bound n)
  have hG2_sum : Summable (fun n : ℕ => ∫ x in Ioi (1 : ℝ), ‖G2 n x‖) := by
    have hmaj : Summable (fun n : ℕ =>
        (2 * CR * (Real.exp (-(Real.pi / 2))) ^ n) *
          ∫ x in Ioi (1 : ℝ), Real.exp (-(Real.pi / 4) * x)) :=
      ((summable_geometric_of_lt_one hq_nn hq_lt1).mul_left (2 * CR)).mul_right _
    refine Summable.of_nonneg_of_le
      (fun n => integral_nonneg fun x => norm_nonneg _) (fun n => ?_) hmaj
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hG2_int n).norm (hint_exp_pi.const_mul _) measurableSet_Ioi
      (hG2_bound n)
  -- Swap `∫` and `∑'` for both `G1` and `G2`.
  have hswap1 := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (1 : ℝ)))
    hG1_int hG1_sum
  have hswap2 := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (1 : ℝ)))
    hG2_int hG2_sum
  -- Termwise identity: `∫ G1 n - s*(s-1) * ∫ G2 n = (8 a_n - 2) * exp(-a_n)`.
  have hterm_eq : ∀ n : ℕ,
      (∫ x in Ioi (1 : ℝ), G1 n x) - s * (s - 1) * (∫ x in Ioi (1 : ℝ), G2 n x) =
        (((8 * a n - 2) * Real.exp (-a n) : ℝ) : ℂ) := fun n => by
    have hA := termwise_ibp_Ioi_one n (s / 2)
    have hB := termwise_ibp_Ioi_one n ((1 - s) / 2)
    dsimp only at hA hB
    have hcoefA : 4 * (s / 2) ^ 2 - 2 * (s / 2) = s * (s - 1) := by ring
    have hcoefB : 4 * ((1 - s) / 2) ^ 2 - 2 * ((1 - s) / 2) = s * (s - 1) := by ring
    rw [hcoefA] at hA
    rw [hcoefB] at hB
    -- Split `G1 n` and `G2 n` into the `s/2` and `(1-s)/2` pieces.
    have hG1_add : (∫ x in Ioi (1 : ℝ), G1 n x) =
        (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (s / 2 - 1) *
          (((4 * (a n * x) ^ 2 - 6 * (a n * x)) * Real.exp (-a n * x) : ℝ) : ℂ)) +
        (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ ((1 - s) / 2 - 1) *
          (((4 * (a n * x) ^ 2 - 6 * (a n * x)) * Real.exp (-a n * x) : ℝ) : ℂ)) := by
      have hi : ∀ α : ℂ, IntegrableOn (fun x : ℝ => (x : ℂ) ^ (α - 1) *
          (((4 * (a n * x) ^ 2 - 6 * (a n * x)) * Real.exp (-a n * x) : ℝ) : ℂ)) (Ioi 1) := by
        intro α
        obtain ⟨Cα, _, hCα⟩ := rpow_le_const_mul_exp (r := (α - 1).re) (c := Real.pi / 4)
          (by positivity)
        have hcont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (α - 1) *
            (((4 * (a n * x) ^ 2 - 6 * (a n * x)) * Real.exp (-a n * x) : ℝ) : ℂ)) (Ioi 1) :=
          (continuousOn_ofReal_cpow_Ioi_one (α - 1)).mul
            (Complex.continuous_ofReal.comp (continuous_poly_exp_real (a n))).continuousOn
        refine (hint_exp_pi.const_mul (76 * Cα * (Real.exp (-(Real.pi / 2))) ^ n)).mono'
          (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx1 : (1 : ℝ) ≤ x := le_of_lt hx
        have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_pos (Real.exp_pos _)]
        have h2 := hquad_exp (a n * x) (by positivity)
        have h3 : Real.exp (-(a n * x) / 2) ≤
            Real.exp (-(Real.pi / 2) * x) * (Real.exp (-(Real.pi / 2))) ^ n := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (ha_ge n x hx1)
        calc x ^ (α - 1).re * (|4 * (a n * x) ^ 2 - 6 * (a n * x)| * Real.exp (-a n * x))
            ≤ (Cα * Real.exp ((Real.pi / 4) * x)) *
                (76 * (Real.exp (-(Real.pi / 2) * x) * (Real.exp (-(Real.pi / 2))) ^ n)) := by
              have : Real.exp (-a n * x) = Real.exp (-(a n * x)) := by ring_nf
              rw [this]
              exact mul_le_mul (hCα x hx1) (h2.trans (by gcongr)) (by positivity) (by positivity)
          _ = (76 * Cα * (Real.exp (-(Real.pi / 2))) ^ n) * Real.exp (-(Real.pi / 4) * x) := by
              have hexp : Real.exp ((Real.pi / 4) * x) * Real.exp (-(Real.pi / 2) * x) =
                  Real.exp (-(Real.pi / 4) * x) := by rw [← Real.exp_add]; congr 1; ring
              rw [← hexp]; ring
      rw [← integral_add (hi (s / 2)) (hi ((1 - s) / 2))]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp only [G1, W]; ring
    have hG2_add : (∫ x in Ioi (1 : ℝ), G2 n x) =
        (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (s / 2 - 1) * ((Real.exp (-a n * x) : ℝ) : ℂ)) +
        (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ ((1 - s) / 2 - 1) * ((Real.exp (-a n * x) : ℝ) : ℂ)) := by
      have hi : ∀ α : ℂ, IntegrableOn (fun x : ℝ => (x : ℂ) ^ (α - 1) *
          ((Real.exp (-a n * x) : ℝ) : ℂ)) (Ioi 1) := by
        intro α
        obtain ⟨Cα, _, hCα⟩ := rpow_le_const_mul_exp (r := (α - 1).re) (c := Real.pi / 4)
          (by positivity)
        have hcont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (α - 1) *
            ((Real.exp (-a n * x) : ℝ) : ℂ)) (Ioi 1) :=
          (continuousOn_ofReal_cpow_Ioi_one (α - 1)).mul
            (Complex.continuous_ofReal.comp
              (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
        refine (hint_exp_pi.const_mul (Cα * (Real.exp (-(Real.pi / 2))) ^ n)).mono'
          (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx1 : (1 : ℝ) ≤ x := le_of_lt hx
        have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        have h2 : Real.exp (-a n * x) ≤ Real.exp (-(a n * x) / 2) :=
          Real.exp_le_exp.mpr (by linarith [show 0 ≤ a n * x by positivity])
        have h3 : Real.exp (-(a n * x) / 2) ≤
            Real.exp (-(Real.pi / 2) * x) * (Real.exp (-(Real.pi / 2))) ^ n := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (ha_ge n x hx1)
        calc x ^ (α - 1).re * Real.exp (-a n * x)
            ≤ (Cα * Real.exp ((Real.pi / 4) * x)) *
                (Real.exp (-(Real.pi / 2) * x) * (Real.exp (-(Real.pi / 2))) ^ n) :=
              mul_le_mul (hCα x hx1) (h2.trans h3) (Real.exp_pos _).le (by positivity)
          _ = (Cα * (Real.exp (-(Real.pi / 2))) ^ n) * Real.exp (-(Real.pi / 4) * x) := by
              have hexp : Real.exp ((Real.pi / 4) * x) * Real.exp (-(Real.pi / 2) * x) =
                  Real.exp (-(Real.pi / 4) * x) := by rw [← Real.exp_add]; congr 1; ring
              rw [← hexp]; ring
      rw [← integral_add (hi (s / 2)) (hi ((1 - s) / 2))]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp only [G2, W]; ring
    have hsum := congrArg₂ (· + ·) hA hB
    have hrhs : (4 * ((a n : ℝ) : ℂ) + 4 * (s / 2) - 2) * ((Real.exp (-a n) : ℝ) : ℂ) +
        (4 * ((a n : ℝ) : ℂ) + 4 * ((1 - s) / 2) - 2) * ((Real.exp (-a n) : ℝ) : ℂ) =
        (((8 * a n - 2) * Real.exp (-a n) : ℝ) : ℂ) := by
      push_cast; ring
    dsimp only [a] at hG1_add hG2_add hrhs ⊢
    rw [hG1_add, hG2_add]
    linear_combination hsum + hrhs
  -- Combine `hswap1`, `hswap2`, and `tsum_eight_pi_sq_sub_two_exp_eq_one`.
  have hdiff_sum : HasSum (fun n : ℕ => (((8 * a n - 2) * Real.exp (-a n) : ℝ) : ℂ))
      ((∫ x in Ioi (1 : ℝ), ∑' n : ℕ, G1 n x) -
        s * (s - 1) * (∫ x in Ioi (1 : ℝ), ∑' n : ℕ, G2 n x)) := by
    have h := hswap1.sub (hswap2.mul_left (s * (s - 1)))
    exact h.congr_fun fun n => (hterm_eq n).symm
  have hbd_val : (∑' n : ℕ, (((8 * a n - 2) * Real.exp (-a n) : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_tsum]
    have hreal : (∑' n : ℕ, (8 * a n - 2) * Real.exp (-a n)) = 1 := by
      rw [← tsum_eight_pi_sq_sub_two_exp_eq_one]
      refine tsum_congr fun n => ?_
      dsimp only [a]
      rw [← mul_assoc, ← neg_mul]
    rw [hreal, Complex.ofReal_one]
  have hmain : (∫ x in Ioi (1 : ℝ), ∑' n : ℕ, G1 n x) -
      s * (s - 1) * (∫ x in Ioi (1 : ℝ), ∑' n : ℕ, G2 n x) = 1 := by
    rw [← hdiff_sum.tsum_eq, hbd_val]
  -- Identify `∫ ∑' G1 n` with the LHS and `∫ ∑' G2 n` with `completedRiemannZeta₀ s`.
  have hLHS_eq : (∫ x in Ioi (1 : ℝ), ∑' n : ℕ, G1 n x) =
      ∫ x in Ioi (1 : ℝ),
        ((x : ℂ) ^ (s / 2 - 1) + (x : ℂ) ^ ((1 - s) / 2 - 1)) * (thetaSeriesVal x : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [G1, tsum_mul_left]
    rw [← Complex.ofReal_tsum]
    have hts : (∑' n : ℕ, (4 * (a n * x) ^ 2 - 6 * (a n * x)) * Real.exp (-a n * x)) =
        thetaSeriesVal x := by
      unfold thetaSeriesVal
      refine tsum_congr fun n => ?_
      dsimp only [a]
      rw [← neg_mul]
    rw [hts]
  have hG2_eq : (∫ x in Ioi (1 : ℝ), ∑' n : ℕ, G2 n x) = completedRiemannZeta₀ s := by
    rw [completedRiemannZeta₀_eq_integral_Ioi_one_aux s, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hts := (hasSum_psi hx0).tsum_eq
    simp only [G2, tsum_mul_left]
    have hts' : (∑' n : ℕ, Real.exp (-a n * x)) = (HurwitzZeta.evenKernel 0 x - 1) / 2 := by
      simpa [a, neg_mul] using hts
    rw [← Complex.ofReal_tsum, hts']
    dsimp only [W]
    push_cast
    ring
  rw [hLHS_eq, hG2_eq] at hmain
  unfold xiEntire
  linear_combination hmain

private lemma exp_combine_aux (s : ℂ) (u : ℝ) (S : ℂ) :
    ((Real.exp (u / 4) : ℝ) : ℂ) * S *
        (Complex.exp (((1 / 2 : ℂ) - s) * ((u / 2 : ℝ) : ℂ)) +
          Complex.exp (-(((1 / 2 : ℂ) - s) * ((u / 2 : ℝ) : ℂ)))) =
      (Real.exp u : ℝ) •
        ((((Real.exp u : ℝ) : ℂ) ^ (s / 2 - 1) +
          ((Real.exp u : ℝ) : ℂ) ^ ((1 - s) / 2 - 1)) * S) := by
  rw [Complex.real_smul, Complex.ofReal_exp]
  have hcp1 : ((Real.exp u : ℝ) : ℂ) ^ (s / 2 - 1) = Complex.exp ((s / 2 - 1) * (u : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
      ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, mul_comm]
  have hcp2 : ((Real.exp u : ℝ) : ℂ) ^ ((1 - s) / 2 - 1) =
      Complex.exp (((1 - s) / 2 - 1) * (u : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
      ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, mul_comm]
  rw [hcp1, hcp2, Complex.ofReal_exp]
  have hu4 : ((u / 4 : ℝ) : ℂ) = (u : ℂ) / 4 := by push_cast; rfl
  have hu2 : ((u / 2 : ℝ) : ℂ) = (u : ℂ) / 2 := by push_cast; rfl
  rw [hu4, hu2]
  have he1 : Complex.exp ((u : ℂ) / 4) * Complex.exp (((1 / 2 : ℂ) - s) * ((u : ℂ) / 2)) =
      Complex.exp (u : ℂ) * Complex.exp (((1 - s) / 2 - 1) * (u : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have he2 : Complex.exp ((u : ℂ) / 4) * Complex.exp (-(((1 / 2 : ℂ) - s) * ((u : ℂ) / 2))) =
      Complex.exp (u : ℂ) * Complex.exp ((s / 2 - 1) * (u : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  linear_combination S * (he1 + he2)

private lemma thetaKtilde_eq_exp_mul_thetaSeriesVal {t : ℝ} (ht : 0 ≤ t) :
    thetaKtilde t = Real.exp (t / 2) * thetaSeriesVal (Real.exp (2 * t)) := by
  unfold thetaKtilde thetaSeriesVal
  rw [abs_of_nonneg ht]
  refine congrArg (Real.exp (t / 2) * ·) ?_
  refine tsum_congr fun n => ?_
  dsimp only [thetaTerm]
  rw [abs_of_nonneg ht]
  push_cast
  rw [← neg_mul, ← neg_mul]

private lemma thetaKtilde_laplace_fold (s : ℂ) :
    ∫ t : ℝ, (thetaKtilde t : ℂ) * Complex.exp (((1 / 2 : ℂ) - s) * (t : ℂ)) =
      ∫ t in Ioi (0 : ℝ), (thetaKtilde t : ℂ) *
        (Complex.exp (((1 / 2 : ℂ) - s) * (t : ℂ)) +
          Complex.exp (-(((1 / 2 : ℂ) - s) * (t : ℂ)))) := by
  let f : ℝ → ℂ := fun t => (thetaKtilde t : ℂ) * Complex.exp (((1 / 2 : ℂ) - s) * (t : ℂ))
  have hf_int : Integrable f := integrable_thetaKtilde_mul_exp s
  have hsplit : ∫ t : ℝ, f t = (∫ t in Iic (0 : ℝ), f t) + (∫ t in Ioi (0 : ℝ), f t) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hf_int.integrableOn hf_int.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hrefl : ∫ t in Iic (0 : ℝ), f t =
      ∫ t in Ioi (0 : ℝ), (thetaKtilde t : ℂ) * Complex.exp (-(((1 / 2 : ℂ) - s) * (t : ℂ))) := by
    have hcomp := integral_comp_neg_Ioi (c := (0 : ℝ)) f
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [f, thetaKtilde_even, Complex.ofReal_neg, mul_neg]
  have hf_refl_int : IntegrableOn
      (fun t : ℝ => (thetaKtilde t : ℂ) * Complex.exp (-(((1 / 2 : ℂ) - s) * (t : ℂ))))
      (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn
        (fun t : ℝ => (thetaKtilde t : ℂ) * Complex.exp (((1 / 2 : ℂ) - (1 - s)) * (t : ℂ)))
        (Ioi (0 : ℝ)) :=
      (integrable_thetaKtilde_mul_exp (1 - s)).integrableOn
    exact IntegrableOn.congr_fun h1
      (fun t _ => by
        have he : ((1 / 2 : ℂ) - (1 - s)) * (t : ℂ) = -(((1 / 2 : ℂ) - s) * (t : ℂ)) := by ring
        rw [he])
      measurableSet_Ioi
  rw [hsplit, hrefl, ← integral_add hf_refl_int hf_int.integrableOn]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  dsimp only [f]
  rw [← mul_add, add_comm]

/-- **Exact Two-Sided Laplace Transform of `HilbertPolya.thetaKtilde`:**
For every `s : ℂ`,
`∫ t : ℝ, (thetaKtilde t : ℂ) * cexp (((1 / 2 : ℂ) - s) * t) = (1 / 2 : ℂ) * xiEntire s`. -/
theorem thetaKtilde_laplace_eq_half_xiEntire (s : ℂ) :
    ∫ t : ℝ, (thetaKtilde t : ℂ) * Complex.exp (((1 / 2 : ℂ) - s) * (t : ℂ)) =
      (1 / 2 : ℂ) * xiEntire s := by
  rw [thetaKtilde_laplace_fold s]
  let h : ℝ → ℂ := fun u =>
    ((Real.exp (u / 4) : ℝ) : ℂ) * (thetaSeriesVal (Real.exp u) : ℂ) *
      (Complex.exp (((1 / 2 : ℂ) - s) * ((u / 2 : ℝ) : ℂ)) +
        Complex.exp (-(((1 / 2 : ℂ) - s) * ((u / 2 : ℝ) : ℂ))))
  have h2t : ∫ t in Ioi (0 : ℝ), (thetaKtilde t : ℂ) *
        (Complex.exp (((1 / 2 : ℂ) - s) * (t : ℂ)) +
          Complex.exp (-(((1 / 2 : ℂ) - s) * (t : ℂ)))) =
      (1 / 2 : ℂ) * ∫ u in Ioi (0 : ℝ), h u := by
    have hmul := integral_comp_mul_left_Ioi h (0 : ℝ) (by norm_num : (0 : ℝ) < 2)
    simp only [mul_zero, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat] at hmul
    conv_rhs => rw [one_div]
    rw [← hmul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have hdiv1 : (2 * t) / 4 = t / 2 := by ring
    have hdiv2 : (2 * t) / 2 = t := by ring
    dsimp only [h]
    rw [hdiv1, hdiv2, thetaKtilde_eq_exp_mul_thetaSeriesVal (le_of_lt ht), Complex.ofReal_mul]
  rw [h2t]
  refine congrArg ((1 / 2 : ℂ) * ·) ?_
  let G : ℝ → ℂ := fun x =>
    ((x : ℂ) ^ (s / 2 - 1) + (x : ℂ) ^ ((1 - s) / 2 - 1)) * (thetaSeriesVal x : ℂ)
  have hexp_sub := integral_comp_exp_Ioi G (0 : ℝ)
  simp only [Real.exp_zero] at hexp_sub
  rw [← integral_Ioi_one_thetaSeries_eq_xiEntire s, ← hexp_sub]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  exact exp_combine_aux s u (thetaSeriesVal (Real.exp u) : ℂ)

/-! ### Part 3: Holomorphicity of `primeAuxA`, `truncatedRampLaplace`, and `approxP` -/

theorem differentiableOn_primeAuxA :
    DifferentiableOn ℂ primeAuxA {z : ℂ | (1 / 2 : ℝ) < z.re} := by
  have hopen_pos : IsOpen {w : ℂ | (0 : ℝ) < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hΓ_diff : DifferentiableOn ℂ Complex.Gamma {w : ℂ | (0 : ℝ) < w.re} := fun w hw => by
    refine (Complex.differentiableAt_Gamma w fun m hm => ?_).differentiableWithinAt
    have := congrArg Complex.re hm
    simp only [neg_re, natCast_re] at this
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hw0 : (0 : ℝ) < w.re := hw
    linarith
  have hΓ_an : AnalyticOnNhd ℂ Complex.Gamma {w : ℂ | (0 : ℝ) < w.re} :=
    hΓ_diff.analyticOnNhd hopen_pos
  have hdigamma_diff : DifferentiableOn ℂ Complex.digamma {w : ℂ | (0 : ℝ) < w.re} := by
    have heq : Complex.digamma = fun w => deriv Complex.Gamma w / Complex.Gamma w := by
      ext w; simp [Complex.digamma_def, logDeriv_apply]
    rw [heq]
    exact hΓ_an.deriv.differentiableOn.div hΓ_diff fun w hw =>
      Complex.Gamma_ne_zero_of_re_pos hw
  intro z hz
  have hz_pos : (0 : ℝ) < z.re := by linarith [show (1 / 2 : ℝ) < z.re from hz]
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hz_pos; linarith
  have hhalf_mem : z / 2 ∈ {w : ℂ | (0 : ℝ) < w.re} := by
    change (0 : ℝ) < (z / 2).re; simp; linarith
  have hdg_at : DifferentiableAt ℂ (fun s : ℂ => Complex.digamma (s / 2)) z :=
    (hdigamma_diff.differentiableAt (hopen_pos.mem_nhds hhalf_mem)).comp z
      (differentiableAt_id.div_const 2)
  have hAt : DifferentiableAt ℂ primeAuxA z := by
    unfold primeAuxA
    exact (((differentiableAt_id.inv hz_ne).sub (differentiableAt_const _)).add
      ((differentiableAt_const _).mul differentiableAt_id)).add
      ((differentiableAt_const _).mul (hdg_at.sub (differentiableAt_const _)))
  exact hAt.differentiableWithinAt

theorem differentiable_truncatedRampLaplace (u : ℝ) :
    Differentiable ℂ (truncatedRampLaplace u) := by
  intro z₀
  let F : ℂ → ℝ → ℂ := fun z r => (primeRampLog r : ℂ) * Complex.exp (-z * (r : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z r => -(r : ℂ) * (primeRampLog r : ℂ) * Complex.exp (-z * (r : ℂ))
  have hIoc_sub : Ioc (0 : ℝ) u ⊆ Ici (0 : ℝ) := fun r hr => le_of_lt hr.1
  have hmeas_g : AEStronglyMeasurable primeRampLog (volume.restrict (Ioc (0 : ℝ) u)) :=
    (continuousOn_primeRampLog.mono hIoc_sub).aestronglyMeasurable measurableSet_Ioc
  have hint_g : IntegrableOn primeRampLog (Ioc (0 : ℝ) u) := by
    rcases le_or_gt u 0 with hu | hu
    · simp [Ioc_eq_empty_of_le hu]
    · exact (continuousOn_primeRampLog.mono (fun (r : ℝ) (hr : r ∈ Icc (0 : ℝ) u) => hr.1)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (Ioc (0 : ℝ) u)) :=
    fun z => (Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas_g).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioc (0 : ℝ) u)) := by
    refine ((Complex.continuous_ofReal.neg.aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas_g)).mul ?_
    exact (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  set M_exp : ℝ := Real.exp ((|z₀.re| + 1) * max u 0)
  have hF_int : IntegrableOn (F z₀) (Ioc (0 : ℝ) u) := by
    refine (hint_g.norm.const_mul M_exp).mono' (hF_meas z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    dsimp [F]
    rw [norm_mul, Complex.norm_real, Complex.norm_exp]
    have hre : (-z₀ * (r : ℂ)).re = -z₀.re * r := by simp
    rw [hre, mul_comm M_exp]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have h1 : -z₀.re ≤ |z₀.re| + 1 := by linarith [neg_le_abs z₀.re]
    have h1_nn : 0 ≤ |z₀.re| + 1 := by positivity
    have h2 : r ≤ max u 0 := hr.2.trans (le_max_left u 0)
    have hr0 : 0 ≤ r := le_of_lt hr.1
    nlinarith
  let bound : ℝ → ℝ := fun r => (max u 0 * M_exp) * ‖primeRampLog r‖
  have hbound_int : IntegrableOn bound (Ioc (0 : ℝ) u) := hint_g.norm.const_mul _
  have hbound : ∀ᵐ r ∂(volume.restrict (Ioc (0 : ℝ) u)),
      ∀ z ∈ Metric.ball z₀ 1, ‖F' z r‖ ≤ bound r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr z hz
    have hdist : |z.re - z₀.re| < 1 := by
      have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
      exact lt_of_le_of_lt h1 (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz)
    have hzre : -z.re ≤ |z₀.re| + 1 := by
      have := abs_lt.mp hdist
      linarith [neg_le_abs z₀.re]
    have hr_le : r ≤ max u 0 := hr.2.trans (le_max_left u 0)
    dsimp [F', bound]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
      Complex.norm_real, Complex.norm_exp]
    have hre : (-z * (r : ℂ)).re = -z.re * r := by simp
    rw [hre]
    have hexp_le : Real.exp (-z.re * r) ≤ M_exp := by
      apply Real.exp_le_exp.mpr
      have h1_nn : 0 ≤ |z₀.re| + 1 := by positivity
      have hr0 : 0 ≤ r := le_of_lt hr.1
      nlinarith
    calc r * ‖primeRampLog r‖ * Real.exp (-z.re * r)
        ≤ (max u 0) * ‖primeRampLog r‖ * M_exp := by
          have := mul_le_mul_of_nonneg_right hr_le (norm_nonneg (primeRampLog r))
          exact mul_le_mul this hexp_le (Real.exp_pos _).le (by positivity)
      _ = max u 0 * M_exp * ‖primeRampLog r‖ := by ring
  have hdiff : ∀ᵐ r ∂(volume.restrict (Ioc (0 : ℝ) u)),
      ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (F · r) (F' z r) z := by
    filter_upwards with r z _
    have hlin : HasDerivAt (fun w : ℂ => -w * (r : ℂ)) (-(r : ℂ)) z := by
      simpa using (hasDerivAt_id z).neg.mul_const (r : ℂ)
    have h1 := hlin.cexp.const_mul (primeRampLog r : ℂ)
    convert h1 using 1
    dsimp [F']; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hbound hbound_int hdiff).2.differentiableAt

theorem differentiableOn_approxP (u : ℝ) :
    DifferentiableOn ℂ (approxP u) {z : ℂ | (1 / 2 : ℝ) < z.re} := by
  unfold approxP
  exact differentiableOn_primeAuxA.sub
    ((differentiableOn_id.mul (differentiableOn_id.sub (differentiableOn_const 1))).mul
      (differentiable_truncatedRampLaplace u).differentiableOn)

/-! ### Part 4: Analytic Continuation of `PrimeEstimate.signedValue thetaKtilde` -/

private lemma abs_exp_neg_half_primeRampLog_le {r : ℝ} (hr : 0 ≤ r) :
    |Real.exp (-r / 2) * primeRampLog r| ≤
      (8 * (2 + |Real.eulerMascheroniConstant|)) * Real.exp r := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hg := abs_primeRampLog_le hr
  have h1r : 1 + r ^ 2 ≤ 8 * Real.exp (r / 2) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ r / 2) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
    nlinarith
  have hcoeff : 0 ≤ 2 + |Real.eulerMascheroniConstant| := by positivity
  calc Real.exp (-r / 2) * |primeRampLog r|
      ≤ Real.exp (-r / 2) * ((2 + |Real.eulerMascheroniConstant|) * (1 + r ^ 2) * Real.exp r) :=
        mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le
    _ ≤ Real.exp (-r / 2) *
          ((2 + |Real.eulerMascheroniConstant|) * (8 * Real.exp (r / 2)) * Real.exp r) := by
        gcongr
    _ = (8 * (2 + |Real.eulerMascheroniConstant|)) *
          (Real.exp (-r / 2) * Real.exp (r / 2)) * Real.exp r := by ring
    _ = (8 * (2 + |Real.eulerMascheroniConstant|)) * Real.exp r := by
        rw [← Real.exp_add, show -r / 2 + r / 2 = 0 by ring, Real.exp_zero, mul_one]

private lemma continuous_signedValue_thetaKtilde :
    Continuous (PrimeEstimate.signedValue thetaKtilde) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  set R : ℝ := |t₀| + 1
  set C0 : ℝ := 8 * (2 + |Real.eulerMascheroniConstant|)
  have hC0 : 0 ≤ C0 := by positivity
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable
      (fun r : ℝ => thetaKtilde (t - r) * (Real.exp (-r / 2) * primeRampLog r))
      (volume.restrict (Ioi (0 : ℝ))) := fun t => by
    refine (continuous_thetaKtilde.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul ?_
    exact (Real.continuous_exp.comp (continuous_id.neg.div_const 2)).aestronglyMeasurable.mul
      ((continuousOn_primeRampLog.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
  let bound : ℝ → ℝ := fun r =>
    (128 * C0 * Real.exp (3 * R ^ 2 + (6 * R + 1) ^ 2 / 4)) * Real.exp (-(1 : ℝ) * r ^ 2)
  have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) :=
    ((integrable_exp_neg_mul_sq zero_lt_one).const_mul _).integrableOn
  have hbound : ∀ᶠ t in 𝓝 t₀, ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖thetaKtilde (t - r) * (Real.exp (-r / 2) * primeRampLog r)‖ ≤ bound r := by
    filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
    have ht_abs : |t| ≤ R := by
      have h1 : |t - t₀| < 1 := Metric.mem_ball.mp ht
      have := abs_sub_abs_le_abs_sub t t₀
      dsimp [R]; linarith
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 ≤ r := le_of_lt hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (thetaKtilde_pos _)]
    have h1 := thetaKtilde_le_gauss (t - r)
    have h2 := abs_exp_neg_half_primeRampLog_le hr0
    have hexp_le : -3 * (t - r) ^ 2 + r ≤ (3 * R ^ 2 + (6 * R + 1) ^ 2 / 4) + (-(1 : ℝ) * r ^ 2) := by
      have htsq : t ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs t]; nlinarith [abs_nonneg t]
      have htr : t * r ≤ R * r := by
        have : t ≤ R := (le_abs_self t).trans ht_abs
        nlinarith
      have hcomp : 0 ≤ (r - (6 * R + 1) / 2) ^ 2 := sq_nonneg _
      nlinarith
    calc thetaKtilde (t - r) * |Real.exp (-r / 2) * primeRampLog r|
        ≤ (128 * Real.exp (-3 * (t - r) ^ 2)) * (C0 * Real.exp r) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (128 * C0) * Real.exp (-3 * (t - r) ^ 2 + r) := by rw [Real.exp_add]; ring
      _ ≤ (128 * C0) * Real.exp ((3 * R ^ 2 + (6 * R + 1) ^ 2 / 4) + (-(1 : ℝ) * r ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
      _ = bound r := by rw [Real.exp_add]; dsimp [bound]; ring
  have hcont_pt : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      ContinuousAt (fun t : ℝ => thetaKtilde (t - r) * (Real.exp (-r / 2) * primeRampLog r)) t₀ := by
    filter_upwards with r
    exact ((continuous_thetaKtilde.comp (continuous_id.sub continuous_const)).mul
      continuous_const).continuousAt
  exact continuousAt_of_dominated (Filter.Eventually.of_forall hF_meas) hbound hbound_int hcont_pt

private lemma abs_signedValue_thetaKtilde_neg_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≤ 0 → |PrimeEstimate.signedValue thetaKtilde t| ≤ C * Real.exp (-3 * t ^ 2) := by
  set C0 : ℝ := 8 * (2 + |Real.eulerMascheroniConstant|)
  have hdom_int : IntegrableOn (fun r : ℝ => (128 * C0) * Real.exp (-3 * r ^ 2 + r)) (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun r : ℝ => (128 * C0 * Real.exp (1 / 8)) * Real.exp (-(1 : ℝ) * r ^ 2))
        (Ioi (0 : ℝ)) := ((integrable_exp_neg_mul_sq zero_lt_one).const_mul _).integrableOn
    have hcont_dom : Continuous (fun r : ℝ => (128 * C0) * Real.exp (-3 * r ^ 2 + r)) :=
      continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_id.pow 2)).add continuous_id))
    refine h1.mono' hcont_dom.aestronglyMeasurable (Filter.Eventually.of_forall fun r => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hle := exp_neg_three_sq_add_mul_le 1 r
    simp only [one_mul, one_pow, neg_one_mul] at hle ⊢
    calc (128 * C0) * Real.exp (-3 * r ^ 2 + r)
        ≤ (128 * C0) * (Real.exp (1 / 8) * Real.exp (-r ^ 2)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 128 * C0 * Real.exp (1 / 8) * Real.exp (-r ^ 2) := by ring
  refine ⟨∫ r in Ioi (0 : ℝ), (128 * C0) * Real.exp (-3 * r ^ 2 + r),
    integral_nonneg fun _ => by positivity, fun t ht => ?_⟩
  have hmeas : AEStronglyMeasurable
      (fun r : ℝ => thetaKtilde (t - r) * (Real.exp (-r / 2) * primeRampLog r))
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine (continuous_thetaKtilde.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul ?_
    exact (Real.continuous_exp.comp (continuous_id.neg.div_const 2)).aestronglyMeasurable.mul
      ((continuousOn_primeRampLog.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
  have hpt : ∀ r ∈ Ioi (0 : ℝ),
      ‖thetaKtilde (t - r) * (Real.exp (-r / 2) * primeRampLog r)‖ ≤
        Real.exp (-3 * t ^ 2) * ((128 * C0) * Real.exp (-3 * r ^ 2 + r)) := fun r hr => by
    have hr0 : 0 ≤ r := le_of_lt hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (thetaKtilde_pos _)]
    have h1 := thetaKtilde_le_gauss (t - r)
    have h2 := abs_exp_neg_half_primeRampLog_le hr0
    have hsq : -3 * (t - r) ^ 2 ≤ -3 * t ^ 2 + (-3 * r ^ 2) := by nlinarith
    calc thetaKtilde (t - r) * |Real.exp (-r / 2) * primeRampLog r|
        ≤ (128 * Real.exp (-3 * (t - r) ^ 2)) * (C0 * Real.exp r) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ ≤ (128 * Real.exp (-3 * t ^ 2 + -3 * r ^ 2)) * (C0 * Real.exp r) := by
          gcongr
      _ = Real.exp (-3 * t ^ 2) * ((128 * C0) * Real.exp (-3 * r ^ 2 + r)) := by
          rw [Real.exp_add, Real.exp_add]; ring
  have hint : IntegrableOn
      (fun r : ℝ => thetaKtilde (t - r) * (Real.exp (-r / 2) * primeRampLog r)) (Ioi (0 : ℝ)) :=
    (hdom_int.const_mul (Real.exp (-3 * t ^ 2))).mono' hmeas
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using hpt r hr)
  calc |PrimeEstimate.signedValue thetaKtilde t|
      = ‖∫ r in Ioi (0 : ℝ), thetaKtilde (t - r) * (Real.exp (-r / 2) * primeRampLog r)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ r in Ioi (0 : ℝ), ‖thetaKtilde (t - r) * (Real.exp (-r / 2) * primeRampLog r)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ r in Ioi (0 : ℝ), Real.exp (-3 * t ^ 2) * ((128 * C0) * Real.exp (-3 * r ^ 2 + r)) :=
        setIntegral_mono_on hint.norm (hdom_int.const_mul _) measurableSet_Ioi hpt
    _ = (∫ r in Ioi (0 : ℝ), (128 * C0) * Real.exp (-3 * r ^ 2 + r)) * Real.exp (-3 * t ^ 2) := by
        rw [integral_const_mul, mul_comm]

/-- Fubini convolution identity on `Re s > 1`:
`∫ t, signedValue thetaKtilde t * exp((1/2 - s) * t) = ((1/2) * xiEntire s) * ∫_{r>0} g(r) e^{-sr} dr`. -/
private lemma signedLaplace_eq_on_re_gt_one {s : ℂ} (hs : 1 < s.re) :
    ∫ t : ℝ, (PrimeEstimate.signedValue thetaKtilde t : ℂ) * Complex.exp (((1 / 2 : ℂ) - s) * (t : ℂ)) =
      ((1 / 2 : ℂ) * xiEntire s) *
        (∫ r in Ioi (0 : ℝ), (primeRampLog r : ℂ) * Complex.exp (-s * (r : ℂ))) := by
  let F : ℝ → ℝ → ℂ := fun t r =>
    ((thetaKtilde (t - r) * (Real.exp (-r / 2) * primeRampLog r) : ℝ) : ℂ) *
      Complex.exp (((1 / 2 : ℂ) - s) * (t : ℂ))
  -- Prove product integrability on `ℝ × Ioi 0` via Tonelli (`integrable_prod_iff'`).
  have hmeas_F : AEStronglyMeasurable (Function.uncurry F)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have h1 : Continuous (fun p : ℝ × ℝ => (thetaKtilde (p.1 - p.2) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (continuous_thetaKtilde.comp (continuous_fst.sub continuous_snd))
    have h2 : AEStronglyMeasurable
        (fun p : ℝ × ℝ => ((Real.exp (-p.2 / 2) * primeRampLog p.2 : ℝ) : ℂ))
        (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hg : AEStronglyMeasurable (fun r : ℝ => ((Real.exp (-r / 2) * primeRampLog r : ℝ) : ℂ))
          (volume.restrict (Ioi (0 : ℝ))) :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((Real.continuous_exp.comp (continuous_id.neg.div_const 2)).aestronglyMeasurable.mul
            ((continuousOn_primeRampLog.mono Ioi_subset_Ici_self).aestronglyMeasurable
              measurableSet_Ioi))
      exact hg.comp_snd
    have h3 : Continuous (fun p : ℝ × ℝ => Complex.exp (((1 / 2 : ℂ) - s) * (p.1 : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))
    have heq : Function.uncurry F = fun p : ℝ × ℝ =>
        ((thetaKtilde (p.1 - p.2) : ℂ) * ((Real.exp (-p.2 / 2) * primeRampLog p.2 : ℝ) : ℂ)) *
          Complex.exp (((1 / 2 : ℂ) - s) * (p.1 : ℂ)) := by
      ext ⟨t, r⟩; simp [F, Function.uncurry]
    rw [heq]
    exact (h1.aestronglyMeasurable.mul h2).mul h3.aestronglyMeasurable
  -- Check iterated integral `∫ r in Ioi 0, ∫ t : ℝ, ‖F t r‖ < ∞`.
  have hinner_eq : ∀ r : ℝ, ∫ t : ℝ, ‖F t r‖ =
      |primeRampLog r| * Real.exp (-s.re * r) *
        ∫ v : ℝ, thetaKtilde v * Real.exp (((1 / 2 : ℝ) - s.re) * v) := fun r => by
    have hshift := integral_sub_right_eq_self (μ := volume)
      (fun v : ℝ => thetaKtilde v * Real.exp (((1 / 2 : ℝ) - s.re) * v)) r
    rw [← hshift, ← integral_const_mul]
    congr 1; ext t
    dsimp [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (thetaKtilde_pos _),
      abs_mul, abs_of_pos (Real.exp_pos _), Complex.norm_exp]
    have hre : (((1 / 2 : ℂ) - s) * (t : ℂ)).re = ((1 / 2 : ℝ) - s.re) * t := by
      simp [Complex.mul_re]
    rw [hre]
    have hexp_split : Real.exp (-r / 2) * Real.exp (((1 / 2 : ℝ) - s.re) * t) =
        Real.exp (-s.re * r) * Real.exp (((1 / 2 : ℝ) - s.re) * (t - r)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc thetaKtilde (t - r) * (Real.exp (-r / 2) * |primeRampLog r|) *
            Real.exp (((1 / 2 : ℝ) - s.re) * t)
        = |primeRampLog r| * (Real.exp (-r / 2) * Real.exp (((1 / 2 : ℝ) - s.re) * t)) *
            thetaKtilde (t - r) := by ring
      _ = |primeRampLog r| * Real.exp (-s.re * r) *
            (thetaKtilde (t - r) * Real.exp (((1 / 2 : ℝ) - s.re) * (t - r))) := by
          rw [hexp_split]; ring
  have hinner_int : ∀ r : ℝ, Integrable (fun t : ℝ => F t r) := fun r => by
    have h0 := (integrable_thetaKtilde_mul_exp s).comp_sub_right r
    have h1 := h0.const_mul (((Real.exp (-r / 2) * primeRampLog r : ℝ) : ℂ) *
      Complex.exp (((1 / 2 : ℂ) - s) * (r : ℂ)))
    refine h1.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp [F]
    simp only [Complex.ofReal_mul]
    have hexp : Complex.exp (((1 / 2 : ℂ) - s) * (r : ℂ)) *
        Complex.exp (((1 / 2 : ℂ) - s) * ((t - r : ℝ) : ℂ)) =
        Complex.exp (((1 / 2 : ℂ) - s) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination ((thetaKtilde (t - r) : ℂ) *
      ((Real.exp (-r / 2) : ℝ) : ℂ) * (primeRampLog r : ℂ)) * hexp
  have houter_int : IntegrableOn (fun r : ℝ => |primeRampLog r| * Real.exp (-s.re * r))
      (Ioi (0 : ℝ)) := by
    set δ : ℝ := (s.re - 1) / 2
    have hδ : 0 < δ := half_pos (by linarith)
    have h1 : IntegrableOn (fun r : ℝ =>
        (2 + |Real.eulerMascheroniConstant|) * ((2 / δ ^ 2 + 1) * Real.exp (-δ * r)))
        (Ioi (0 : ℝ)) :=
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).const_mul (2 / δ ^ 2 + 1)).const_mul _
    refine h1.mono'
      ((continuous_abs.comp_aestronglyMeasurable
        ((continuousOn_primeRampLog.mono Ioi_subset_Ici_self).aestronglyMeasurable
          measurableSet_Ioi)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 ≤ r := le_of_lt hr
    rw [Real.norm_of_nonneg (by positivity)]
    have hg := abs_primeRampLog_le hr0
    have hr2 : 1 + r ^ 2 ≤ (2 / δ ^ 2 + 1) * Real.exp (δ * r) := by
      have h3 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ δ * r) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h3
      have hsq : r ^ 2 ≤ (2 / δ ^ 2) * Real.exp (δ * r) := by
        have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ2]
        have : (δ * r) ^ 2 / 2 ≤ Real.exp (δ * r) := by nlinarith [mul_nonneg hδ.le hr0]
        nlinarith [show (δ * r) ^ 2 = δ ^ 2 * r ^ 2 by ring]
      have h1e : (1 : ℝ) ≤ Real.exp (δ * r) := Real.one_le_exp (by positivity)
      nlinarith
    have hcoeff : 0 ≤ 2 + |Real.eulerMascheroniConstant| := by positivity
    calc |primeRampLog r| * Real.exp (-s.re * r)
        ≤ ((2 + |Real.eulerMascheroniConstant|) * (1 + r ^ 2) * Real.exp r) *
            Real.exp (-s.re * r) := mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le
      _ ≤ ((2 + |Real.eulerMascheroniConstant|) * ((2 / δ ^ 2 + 1) * Real.exp (δ * r)) *
            Real.exp r) * Real.exp (-s.re * r) := by gcongr
      _ = (2 + |Real.eulerMascheroniConstant|) * ((2 / δ ^ 2 + 1) * Real.exp (-δ * r)) := by
          have hexp : Real.exp (δ * r) * Real.exp r * Real.exp (-s.re * r) = Real.exp (-δ * r) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [δ]; ring
          calc (2 + |Real.eulerMascheroniConstant|) * ((2 / δ ^ 2 + 1) * Real.exp (δ * r)) *
                  Real.exp r * Real.exp (-s.re * r)
              = (2 + |Real.eulerMascheroniConstant|) * (2 / δ ^ 2 + 1) *
                  (Real.exp (δ * r) * Real.exp r * Real.exp (-s.re * r)) := by ring
            _ = (2 + |Real.eulerMascheroniConstant|) * ((2 / δ ^ 2 + 1) * Real.exp (-δ * r)) := by
                  rw [hexp]; ring
  have hprod_int : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hmeas_F]
    refine ⟨Filter.Eventually.of_forall hinner_int, ?_⟩
    have h2 := houter_int.mul_const (∫ v : ℝ, thetaKtilde v * Real.exp (((1 / 2 : ℝ) - s.re) * v))
    exact h2.congr (Filter.Eventually.of_forall fun r => (hinner_eq r).symm)
  -- Apply Fubini (`integral_integral_swap`).
  have hswap := integral_integral_swap hprod_int
  have hLHS : (∫ t : ℝ, ∫ r in Ioi (0 : ℝ), F t r) =
      ∫ t : ℝ, (PrimeEstimate.signedValue thetaKtilde t : ℂ) * Complex.exp (((1 / 2 : ℂ) - s) * (t : ℂ)) := by
    congr 1; ext t
    rw [integral_mul_const]
    congr 1
    exact Complex.ofRealLI.integral_comp_comm
      (fun r : ℝ => thetaKtilde (t - r) * (Real.exp (-r / 2) * primeRampLog r))
  have hRHS : (∫ r in Ioi (0 : ℝ), ∫ t : ℝ, F t r) =
      ((1 / 2 : ℂ) * xiEntire s) *
        (∫ r in Ioi (0 : ℝ), (primeRampLog r : ℂ) * Complex.exp (-s * (r : ℂ))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    have hshift := integral_sub_right_eq_self (μ := volume)
      (fun v : ℝ => (thetaKtilde v : ℂ) * Complex.exp (((1 / 2 : ℂ) - s) * (v : ℂ))) r
    rw [← thetaKtilde_laplace_eq_half_xiEntire s, ← hshift, ← integral_mul_const]
    congr 1; ext t
    dsimp [F]
    have hexp : Complex.exp (((1 / 2 : ℂ) - s) * ((t - r : ℝ) : ℂ)) *
        Complex.exp (-s * (r : ℂ)) =
        ((Real.exp (-r / 2) : ℝ) : ℂ) * Complex.exp (((1 / 2 : ℂ) - s) * (t : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    linear_combination (thetaKtilde (t - r) : ℂ) * (primeRampLog r : ℂ) * hexp.symm
  rw [← hLHS, hswap, hRHS]

/-- Holomorphicity of the Laplace transform of `PrimeEstimate.signedValue thetaKtilde` on `{z | 1/2 < z.re}`
assuming eventual boundedness at `+∞`. -/
private lemma differentiableOn_signedLaplace
    (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, |PrimeEstimate.signedValue thetaKtilde t| ≤ B) :
    DifferentiableOn ℂ
      (fun z : ℂ => ∫ t : ℝ, (PrimeEstimate.signedValue thetaKtilde t : ℂ) *
        Complex.exp (((1 / 2 : ℂ) - z) * (t : ℂ)))
      {z : ℂ | (1 / 2 : ℝ) < z.re} := by
  obtain ⟨B0, hB0_nn, hB0_ev⟩ := hb
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp hB0_ev
  set T : ℝ := max T0 0
  -- Global bound `B` on `[0, ∞)` by compactness on `[0, T]` + eventual bound `B0` on `[T, ∞)`.
  obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_signedValue_thetaKtilde.continuousOn :
      ContinuousOn (PrimeEstimate.signedValue thetaKtilde) (Icc (0 : ℝ) T))
  set B : ℝ := max B0 (max B1 0)
  have hB_nn : 0 ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  have hB_pos : ∀ t : ℝ, 0 ≤ t → |PrimeEstimate.signedValue thetaKtilde t| ≤ B := fun t ht => by
    by_cases hle : t ≤ T
    · have h1 := hB1 t ⟨ht, hle⟩
      rw [Real.norm_eq_abs] at h1
      exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hge : T0 ≤ t := (le_max_left T0 0).trans (le_of_not_ge hle)
      exact (hT0 t hge).trans (le_max_left _ _)
  obtain ⟨Cneg, hCneg_nn, hCneg⟩ := abs_signedValue_thetaKtilde_neg_le
  intro z₀ hz₀
  set δ : ℝ := (z₀.re - 1 / 2) / 2
  have hδ : 0 < δ := half_pos (by linarith [show (1 / 2 : ℝ) < z₀.re from hz₀])
  let F : ℂ → ℝ → ℂ := fun z t =>
    (PrimeEstimate.signedValue thetaKtilde t : ℂ) * Complex.exp (((1 / 2 : ℂ) - z) * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z t =>
    -(t : ℂ) * (PrimeEstimate.signedValue thetaKtilde t : ℂ) * Complex.exp (((1 / 2 : ℂ) - z) * (t : ℂ))
  have hF_cont : ∀ z : ℂ, Continuous (F z) := fun z =>
    (Complex.continuous_ofReal.comp continuous_signedValue_thetaKtilde).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hF'_cont : Continuous (F' z₀) :=
    ((Complex.continuous_ofReal.neg).mul
      (Complex.continuous_ofReal.comp continuous_signedValue_thetaKtilde)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  -- Domination on `ball z₀ δ`: on `t ≥ 0` by `B * (1 + t) * exp(-δ * t)`, on `t < 0` by Gaussian.
  set M_neg : ℝ := |1 / 2 - z₀.re| + δ + 1
  let bound : ℝ → ℝ := fun t =>
    if 0 ≤ t then B * (1 + t) * Real.exp (-δ * t)
    else (Cneg * Real.exp (M_neg ^ 2 / 8)) * Real.exp (-(1 : ℝ) * t ^ 2)
  have hbound_int : Integrable bound := by
    have hpos_int : IntegrableOn (fun t : ℝ => B * (1 + t) * Real.exp (-δ * t)) (Ici (0 : ℝ)) := by
      have h1 : IntegrableOn (fun t : ℝ => B * (2 / δ + 1) * Real.exp (-(δ / 2) * t))
          (Ioi (0 : ℝ)) := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hδ)) 0).const_mul _
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      have hcont_pos : Continuous (fun t : ℝ => B * (1 + t) * Real.exp (-δ * t)) :=
        (continuous_const.mul (continuous_const.add continuous_id)).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      refine h1.mono' hcont_pos.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t := le_of_lt ht
      rw [Real.norm_of_nonneg (by positivity)]
      have ht_le : 1 + t ≤ (2 / δ + 1) * Real.exp ((δ / 2) * t) := by
        have hlin : (δ / 2) * t + 1 ≤ Real.exp ((δ / 2) * t) := by
          linarith [Real.add_one_le_exp ((δ / 2) * t)]
        have ht1 : t ≤ (2 / δ) * Real.exp ((δ / 2) * t) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
        have h1e : (1 : ℝ) ≤ Real.exp ((δ / 2) * t) := Real.one_le_exp (by positivity)
        nlinarith
      calc B * (1 + t) * Real.exp (-δ * t)
          ≤ B * ((2 / δ + 1) * Real.exp ((δ / 2) * t)) * Real.exp (-δ * t) := by gcongr
        _ = B * (2 / δ + 1) * Real.exp (-(δ / 2) * t) := by
            rw [mul_assoc, mul_assoc, ← Real.exp_add]; ring_nf
    have hneg_int : IntegrableOn
        (fun t : ℝ => (Cneg * Real.exp (M_neg ^ 2 / 8)) * Real.exp (-(1 : ℝ) * t ^ 2))
        (Iio (0 : ℝ)) :=
      ((integrable_exp_neg_mul_sq zero_lt_one).const_mul _).integrableOn
    rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union]
    refine ⟨IntegrableOn.congr_fun hneg_int
        (fun t ht => by simp [bound, not_le.mpr (show t < 0 from ht)]) measurableSet_Iio,
      IntegrableOn.congr_fun hpos_int
        (fun t ht => by simp [bound, show (0 : ℝ) ≤ t from ht]) measurableSet_Ici⟩
  have hF_dom : ∀ z ∈ Metric.ball z₀ δ, ∀ t : ℝ, ‖F z t‖ ≤ bound t := fun z hz t => by
    have hdist : |z.re - z₀.re| < δ := by
      have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
      exact lt_of_le_of_lt h1 (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz)
    have hzd := abs_lt.mp hdist
    dsimp [F, bound]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (((1 / 2 : ℂ) - z) * (t : ℂ)).re = (1 / 2 - z.re) * t := by
      simp [Complex.mul_re]
    rw [hre]
    split_ifs with ht
    · have h1 : |PrimeEstimate.signedValue thetaKtilde t| ≤ B := hB_pos t ht
      have h2 : (1 / 2 - z.re) * t ≤ -δ * t := by
        have : 1 / 2 - z.re ≤ -δ := by dsimp [δ] at hzd ⊢; linarith
        nlinarith
      calc |PrimeEstimate.signedValue thetaKtilde t| * Real.exp ((1 / 2 - z.re) * t)
          ≤ B * Real.exp (-δ * t) :=
            mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le hB_nn
        _ ≤ B * (1 + t) * Real.exp (-δ * t) := by
            have : B ≤ B * (1 + t) := by nlinarith
            exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    · have htle : t ≤ 0 := le_of_not_ge ht
      have h1 : |PrimeEstimate.signedValue thetaKtilde t| ≤ Cneg * Real.exp (-3 * t ^ 2) := hCneg t htle
      have h2 : (1 / 2 - z.re) * t ≤ (-M_neg) * t := by
        have hcoef : -M_neg ≤ 1 / 2 - z.re := by
          have := neg_le_abs (1 / 2 - z₀.re)
          dsimp [M_neg]; linarith
        nlinarith
      calc |PrimeEstimate.signedValue thetaKtilde t| * Real.exp ((1 / 2 - z.re) * t)
          ≤ (Cneg * Real.exp (-3 * t ^ 2)) * Real.exp ((-M_neg) * t) :=
            mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (by positivity)
        _ = Cneg * Real.exp (-3 * t ^ 2 + (-M_neg) * t) := by rw [mul_assoc, ← Real.exp_add]
        _ ≤ Cneg * (Real.exp ((-M_neg) ^ 2 / 8) * Real.exp (-t ^ 2)) :=
            mul_le_mul_of_nonneg_left (exp_neg_three_sq_add_mul_le (-M_neg) t) hCneg_nn
        _ = (Cneg * Real.exp (M_neg ^ 2 / 8)) * Real.exp (-(1 : ℝ) * t ^ 2) := by
            rw [neg_sq, neg_one_mul]; ring
  have hF'_dom : ∀ z ∈ Metric.ball z₀ δ, ∀ t : ℝ, ‖F' z t‖ ≤ bound t := fun z hz t => by
    have hdist : |z.re - z₀.re| < δ := by
      have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
      exact lt_of_le_of_lt h1 (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz)
    have hzd := abs_lt.mp hdist
    dsimp [F', bound]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (((1 / 2 : ℂ) - z) * (t : ℂ)).re = (1 / 2 - z.re) * t := by
      simp [Complex.mul_re]
    rw [hre]
    split_ifs with ht
    · rw [abs_of_nonneg ht]
      have h1 : |PrimeEstimate.signedValue thetaKtilde t| ≤ B := hB_pos t ht
      have h2 : (1 / 2 - z.re) * t ≤ -δ * t := by
        have : 1 / 2 - z.re ≤ -δ := by dsimp [δ] at hzd ⊢; linarith
        nlinarith
      calc t * |PrimeEstimate.signedValue thetaKtilde t| * Real.exp ((1 / 2 - z.re) * t)
          ≤ t * B * Real.exp (-δ * t) := by
            have := mul_le_mul_of_nonneg_left h1 ht
            exact mul_le_mul this (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (by positivity)
        _ ≤ B * (1 + t) * Real.exp (-δ * t) := by
            have : t * B ≤ B * (1 + t) := by nlinarith
            exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    · have htle : t ≤ 0 := le_of_not_ge ht
      rw [abs_of_nonpos htle]
      have h1 : |PrimeEstimate.signedValue thetaKtilde t| ≤ Cneg * Real.exp (-3 * t ^ 2) := hCneg t htle
      have ht_exp : -t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
      have h2 : (1 / 2 - z.re) * t + (-t) ≤ (-M_neg) * t := by
        have hcoef : -M_neg + 1 ≤ 1 / 2 - z.re := by
          have := neg_le_abs (1 / 2 - z₀.re)
          dsimp [M_neg]; linarith
        nlinarith
      calc (-t) * |PrimeEstimate.signedValue thetaKtilde t| * Real.exp ((1 / 2 - z.re) * t)
          ≤ Real.exp (-t) * (Cneg * Real.exp (-3 * t ^ 2)) * Real.exp ((1 / 2 - z.re) * t) := by
            have := mul_le_mul ht_exp h1 (abs_nonneg _) (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
        _ = Cneg * Real.exp (-3 * t ^ 2 + ((1 / 2 - z.re) * t + (-t))) := by
            rw [Real.exp_add, Real.exp_add]; ring
        _ ≤ Cneg * Real.exp (-3 * t ^ 2 + (-M_neg) * t) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hCneg_nn
        _ ≤ Cneg * (Real.exp ((-M_neg) ^ 2 / 8) * Real.exp (-t ^ 2)) :=
            mul_le_mul_of_nonneg_left (exp_neg_three_sq_add_mul_le (-M_neg) t) hCneg_nn
        _ = (Cneg * Real.exp (M_neg ^ 2 / 8)) * Real.exp (-(1 : ℝ) * t ^ 2) := by
            rw [neg_sq, neg_one_mul]; ring
  have hF_int : Integrable (F z₀) :=
    hbound_int.mono' (hF_cont z₀).aestronglyMeasurable
      (Filter.Eventually.of_forall (hF_dom z₀ (Metric.mem_ball_self hδ)))
  have hdiff : ∀ᵐ t : ℝ, ∀ z ∈ Metric.ball z₀ δ, HasDerivAt (F · t) (F' z t) z := by
    filter_upwards with t z _
    have hlin : HasDerivAt (fun w : ℂ => ((1 / 2 : ℂ) - w) * (t : ℂ)) (-(t : ℂ)) z := by
      simpa using ((hasDerivAt_const z (1 / 2 : ℂ)).sub (hasDerivAt_id z)).mul_const (t : ℂ)
    have h1 := hlin.cexp.const_mul (PrimeEstimate.signedValue thetaKtilde t : ℂ)
    convert h1 using 1
    dsimp [F']; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hδ)
    (Filter.Eventually.of_forall fun z => (hF_cont z).aestronglyMeasurable) hF_int
    hF'_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun t z hz => hF'_dom z hz t)
    hbound_int hdiff).2.differentiableAt.differentiableWithinAt

/-- **Signed Laplace Analytic Continuation to `Re z > 1 / 2`:**
Given eventual boundedness of `PrimeEstimate.signedValue thetaKtilde` at `+∞` and the `Re s > 1`
Euler–Laplace identity (`LaplaceIdentity`), for every `z : ℂ` with `1 / 2 < z.re`:
`2 * z * (z - 1) * ∫ t : ℝ, (PrimeEstimate.signedValue thetaKtilde t : ℂ) * cexp (((1/2:ℂ) - z) * t)
  = primeAuxA z * xiEntire z - deriv xiEntire z`. -/
theorem thetaKtilde_signedLaplace_identity
    (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, |PrimeEstimate.signedValue thetaKtilde t| ≤ B)
    (hLaplace : ∀ s : ℂ, 1 < s.re →
      s * (s - 1) * xiEntire s *
        (∫ r in Ioi (0 : ℝ), (primeRampLog r : ℂ) * Complex.exp (-s * (r : ℂ))) =
        primeAuxA s * xiEntire s - deriv xiEntire s)
    {z : ℂ} (hz : (1 / 2 : ℝ) < z.re) :
    2 * z * (z - 1) *
      (∫ t : ℝ, (PrimeEstimate.signedValue thetaKtilde t : ℂ) *
        Complex.exp (((1 / 2 : ℂ) - z) * (t : ℂ))) =
      primeAuxA z * xiEntire z - deriv xiEntire z := by
  let U : Set ℂ := {w : ℂ | (1 / 2 : ℝ) < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    change (1 / 2 : ℝ) < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hx' : (1 / 2 : ℝ) < x.re := hx
    have hy' : (1 / 2 : ℝ) < y.re := hy
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · have hyb : b * (1 / 2 : ℝ) ≤ b * y.re := mul_le_mul_of_nonneg_left hy'.le hb
      have hxa : a * (1 / 2 : ℝ) < a * x.re := mul_lt_mul_of_pos_left hx' ha_pos
      linarith
  have hU_pre : IsPreconnected U := hU_conv.isPreconnected
  let L : ℂ → ℂ := fun w => 2 * w * (w - 1) *
    (∫ t : ℝ, (PrimeEstimate.signedValue thetaKtilde t : ℂ) * Complex.exp (((1 / 2 : ℂ) - w) * (t : ℂ)))
  let R : ℂ → ℂ := fun w => primeAuxA w * xiEntire w - deriv xiEntire w
  have hL_an : AnalyticOnNhd ℂ L U := by
    refine DifferentiableOn.analyticOnNhd ?_ hU_open
    exact (((differentiableOn_const 2).mul differentiableOn_id).mul
      (differentiableOn_id.sub (differentiableOn_const 1))).mul
      (differentiableOn_signedLaplace hb)
  have hR_an : AnalyticOnNhd ℂ R U := by
    refine DifferentiableOn.analyticOnNhd ?_ hU_open
    have hxi_an : AnalyticOnNhd ℂ xiEntire Set.univ :=
      fun w _ => differentiable_xiEntire.analyticAt w
    exact (differentiableOn_primeAuxA.mul differentiable_xiEntire.differentiableOn).sub
      (hxi_an.deriv.differentiableOn.mono (subset_univ U))
  have h2_mem : (2 : ℂ) ∈ U := by change (1 / 2 : ℝ) < (2 : ℂ).re; norm_num
  have hev : L =ᶠ[𝓝 (2 : ℂ)] R := by
    have hopen1 : IsOpen {w : ℂ | (1 : ℝ) < w.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (by change (1 : ℝ) < (2 : ℂ).re; norm_num)] with w hw
    dsimp [L, R]
    rw [signedLaplace_eq_on_re_gt_one hw]
    have h1 := hLaplace w hw
    linear_combination h1
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an hU_pre h2_mem hev hz

/-- **Exact `hid` Interface for `HilbertPolya.PrimeEstimate.Commutator`:**
Combines `thetaKtilde_laplace_eq_half_xiEntire`, `thetaKtilde_signedLaplace_identity`,
and the double-integral crossing identity (`CrossingIdentity`) into the exact `hid` hypothesis
with `U = xiEntire`, `V = deriv xiEntire`, `P = approxP`, and `c z = 2 * z * (z - 1)`. -/
theorem hid_of_crossing_identity
    (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, |PrimeEstimate.signedValue thetaKtilde t| ≤ B)
    (hLaplace : ∀ s : ℂ, 1 < s.re →
      s * (s - 1) * xiEntire s *
        (∫ r in Ioi (0 : ℝ), (primeRampLog r : ℂ) * Complex.exp (-s * (r : ℂ))) =
        primeAuxA s * xiEntire s - deriv xiEntire s)
    (hcross : ∀ u : ℝ, 10 ≤ u → ∀ z : ℂ, (1 / 2 : ℝ) < z.re →
      (∫ t : ℝ, (thetaKtilde t : ℂ) * Complex.exp (((1 / 2 : ℂ) - z) * (t : ℂ))) *
          truncatedRampLaplace u z -
        (∫ t : ℝ, (PrimeEstimate.signedValue thetaKtilde t : ℂ) *
          Complex.exp (((1 / 2 : ℂ) - z) * (t : ℂ))) =
        PrimeEstimate.crossing thetaKtilde u z - PrimeEstimate.remainder thetaKtilde u z) :
    ∀ u : ℝ, 10 ≤ u → ∀ z : ℂ, (1 / 2 : ℝ) < z.re →
      deriv xiEntire z - xiEntire z * approxP u z =
        (2 * z * (z - 1)) * (PrimeEstimate.crossing thetaKtilde u z - PrimeEstimate.remainder thetaKtilde u z) := by
  intro u hu z hz
  have h1 := hcross u hu z hz
  rw [thetaKtilde_laplace_eq_half_xiEntire z] at h1
  have h2 := thetaKtilde_signedLaplace_identity hb hLaplace hz
  unfold approxP
  linear_combination (2 * z * (z - 1)) * h1 + h2

end HilbertPolya.PrimeEstimateTransform

