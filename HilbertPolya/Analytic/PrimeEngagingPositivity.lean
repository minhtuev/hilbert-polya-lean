-- Verified locally on Lean v4.36.0 / Mathlib fc4f59e5 (zero sorries)
/-
ζ-free `L²` Plancherel Identity, Band-Concentration Positivity & Single-Witness
High-Frequency Satisfiability (`HilbertPolya/Analytic/PrimeEngagingPositivity.lean`).

Scope and honesty note:
- Proves the exact `L²` Plancherel identity from Mathlib and establishes **single-witness
  high-frequency satisfiability** on a prime-active support `[-9/25, 9/25]` (`p = 2` active).
- The band-concentration class `{f : low-band fraction ≤ η}` is a cone (not a closed subspace),
  so it yields no GNS inner product and does NOT prove O1 or RH; moreover the bound is
  parametric over any nonnegative `Λ ≥ 0` (hence applies verbatim to planted Beurling weights
  and is not Euler-selective).
- The concrete `archKernZeta` instantiation on `HilbertPolya.weilFormZeta 2` lives in
  `HilbertPolya/Analytic/ArchKernZetaBounds.lean`.

Main components:

1. **Exact `L²` Plancherel Identity for `HilbertPolya.poleEval` (`hPlancherel` & `hint_sq` Proved)**:
   - `poleEval_eq_fourier`:
     exact identification `poleEval f (-(r : ℂ) * Complex.I) = 𝓕 f (r / (2 * Real.pi))`.
   - `lp_fourier_ae_eq_fourier`, `memLp_fourier_of_integrable_memLp`, `integrable_norm_poleEval_sq`,
     `plancherel_poleEval`:
     proves Plancherel's identity `(1 / (2π)) * ∫ ‖poleEval f (-r * I)‖^2 = ∫ ‖f‖^2` for every
     `f ∈ L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)` directly from Mathlib's `MeasureTheory.Lp.norm_fourier_eq` and
     `MeasureTheory.Lp.fourier_toTemperedDistribution_eq`.
   - `integrable_norm_poleEval_sq_of_support_Icc`, `plancherel_poleEval_of_support_Icc`:
     discharges BOTH `hPlancherel` and `hint_sq` unconditionally for every real `f ∈ L²([-L, L])`
     with zero continuity or smoothness assumptions.

2. **Band-Concentration Low-Frequency Split Replacing the Uniform-`2L` Bound**:
   - `archIntegral_re_ge_of_band_concentration`:
     for any real kernel `kern` bounded below by `c_lo` on `[-R, R]` and `c_hi ≥ c_lo` outside
     `[-R, R]`, and any `f ∈ L²([-L, L])` whose low-band energy fraction on `[-R, R]` is at most
     `η`, proves WITHOUT any `hPlancherel` or `hint_sq` assumption:
       `(c_hi - (c_hi - c_lo) * η) * ∫_{[-L, L]} f^2 ≤ (archIntegral kern f_ℂ f_ℂ).re`.
   - `weilForm_re_nonneg_of_band_concentration`,
     `weilFormZeta_re_nonneg_of_even_band_concentration`,
     `weilFormZeta_re_nonneg_of_nonneg_band_concentration`:
     end-to-end positivity on `weilForm` and `weilFormZeta` using `constSchurBound` /
     `constSchurBoundZeta` and the proved `L²` Plancherel theorem.

3. **Concrete Prime-Active Regime (`p = 2`, `L = 9/25 > (log 2)/2`, `M = 2`) & Satisfiability**:
   - `half_log_two_lt_point36`, `constSchurBoundZeta_two_point36_eq`,
     `constSchurBoundZeta_two_point36_pos`, `constSchurBoundZeta_two_point36_lt_one`:
     proves `Real.log 2 / 2 < 9 / 25` and `0 < constSchurBoundZeta 2 (9 / 25) = 2 log 2 / √2 < 1`,
     so the prime `p = 2` genuinely engages with a strictly positive prime-shift Schur bound.
   - `exists_prime_active_band_concentration_params`, `prime_active_band_concentration_concrete_bound`:
     explicit parameter satisfiability (`c_lo = -6`, `c_hi = 2`, `η = 1 / 10` gives
     `c_hi - (c_hi - c_lo) * η = 6 / 5 > 1 > constSchurBoundZeta 2 (9 / 25)`).

4. **Constructive Nonzero Even Witness via Riemann–Lebesgue & Prime-Engaging Instantiation**:
   - `tentFn`, `modulatedTent`:
     explicit continuous even compactly supported test family `f_ω(x) = cos(ω * x) * max 0 (L - |x|)`.
   - `exists_even_nonzero_band_concentrated`:
     using Mathlib's Riemann–Lebesgue lemma (`Real.zero_at_infty_fourier`), proves that for EVERY
     `L > 0`, `R ≥ 0`, and `η > 0`, there exists `ω : ℝ` such that `modulatedTent L ω` is
     continuous, even, supported in `[-L, L]`, strictly nonzero in `L²([-L, L])`, and has low-band
     energy fraction `≤ η` on `[-R, R]`.
   - `exists_prime_active_even_nonzero_satisfies_band_concentration`,
     `exists_prime_active_even_nonzero_weil_pos`:
     demonstrates joint satisfiability of the prime-active band-concentration hypotheses at
     `L = 9 / 25 > (log 2) / 2`, `M = 2`, and gives a 100% unconditional prime-engaging positivity
     witness for the dipping-then-positive kernel `dipKern R (-6) 2`.

Strictly `#hp_natural`-clean: zero imports or references to `RiemannZeta`, `LSeries`, `hardyZ`,
or `RiemannHypothesis`, and only standard axioms `[propext, Classical.choice, Quot.sound]`.
-/
import HilbertPolya.Analytic.ArchimedeanPositivity
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# `HilbertPolya.Analytic.PrimeEngagingPositivity`

Prime-engaging positivity estimates combining archimedean and prime-power terms.
-/

namespace HilbertPolya

open MeasureTheory Filter Complex
open scoped BigOperators FourierTransform Topology

section Plancherel

/-- Exact identification between `HilbertPolya.poleEval f (-(r : ℂ) * I)` and Mathlib's
unitary Fourier transform `𝓕 f (r / (2 * Real.pi))`. -/
theorem poleEval_eq_fourier (f : ℝ → ℂ) (r : ℝ) :
    poleEval f (-(r : ℂ) * Complex.I) = 𝓕 f (r / (2 * Real.pi)) := by
  unfold poleEval
  rw [Real.fourier_eq']
  congr 1 with u
  rw [smul_eq_mul, mul_comm, real_inner_eq_re_inner]
  congr 2
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hinner : ((RCLike.re (inner ℝ u (r / (2 * Real.pi)))) : ℝ) = u * (r / (2 * Real.pi)) := by
    simp [mul_comm]
  rw [hinner]
  have hreal : -2 * Real.pi * (u * (r / (2 * Real.pi))) = -(r * u) := by
    field_simp [hpi]
  rw [hreal]
  push_cast
  ring

/-- For any `f ∈ L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`, the `L²` Plancherel Fourier transform `𝓕 (hf2.toLp f)`
agrees almost everywhere with the classical Fourier integral `𝓕 f`. -/
theorem lp_fourier_ae_eq_fourier (f : ℝ → ℂ) (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ((𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
  let F : Lp ℂ 2 (volume : Measure ℝ) := hf2.toLp f
  let G : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 F
  have hG_loc : LocallyIntegrable (G : ℝ → ℂ) volume :=
    (Lp.memLp G).locallyIntegrable (by norm_num)
  have hf_cont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf1
  have hsub_loc : LocallyIntegrable (fun ξ : ℝ => (G : ℝ → ℂ) ξ - 𝓕 f ξ) volume :=
    hG_loc.sub hf_cont.locallyIntegrable
  have hzero : (fun ξ : ℝ => (G : ℝ → ℂ) ξ - 𝓕 f ξ) =ᵐ[volume] 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hsub_loc
    intro g hg_smooth hg_cpt
    have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
    have hg₂ : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ g) := by fun_prop
    let gS : SchwartzMap ℝ ℂ := hg₁.toSchwartzMap hg₂
    have hGg : ∫ ξ : ℝ, g ξ • (G : ℝ → ℂ) ξ = ∫ ξ : ℝ, gS ξ • (G : ℝ → ℂ) ξ :=
      integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp [gS, Complex.real_smul])
    have hfg : ∫ ξ : ℝ, g ξ • 𝓕 f ξ = ∫ ξ : ℝ, gS ξ • 𝓕 f ξ :=
      integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp [gS, Complex.real_smul])
    have hint_G : Integrable (fun ξ : ℝ => g ξ • (G : ℝ → ℂ) ξ) volume :=
      ((gS.memLp 2 volume).integrable_mul (Lp.memLp G)).congr
        (Filter.Eventually.of_forall fun ξ => by simp [gS, Complex.real_smul, Pi.mul_apply])
    have hint_f : Integrable (fun ξ : ℝ => g ξ • 𝓕 f ξ) volume := by
      have hbd : ∀ ξ : ℝ, ‖𝓕 f ξ‖ ≤ ∫ x : ℝ, ‖f x‖ :=
        Real.norm_fourier_le_integral_norm f
      have hg_int : Integrable (fun ξ : ℝ => (g ξ : ℂ)) volume := by
        simpa [Function.comp_def] using hg₂.continuous.integrable_of_hasCompactSupport hg₁
      refine (hg_int.norm.mul_const (∫ x : ℝ, ‖f x‖)).mono'
        ((hg_smooth.continuous.aestronglyMeasurable).smul hf_cont.aestronglyMeasurable) ?_
      filter_upwards with ξ
      rw [Complex.real_smul, norm_mul]
      exact mul_le_mul_of_nonneg_left (hbd ξ) (norm_nonneg _)
    have hpair : ∫ ξ : ℝ, gS ξ • (G : ℝ → ℂ) ξ = ∫ ξ : ℝ, gS ξ • 𝓕 f ξ := by
      have h1 : ∫ ξ : ℝ, gS ξ • (G : ℝ → ℂ) ξ = (G : TemperedDistribution ℝ ℂ) gS := by
        symm
        exact Lp.toTemperedDistribution_apply G gS
      have h2 : (G : TemperedDistribution ℝ ℂ) gS = (F : TemperedDistribution ℝ ℂ) (𝓕 gS) := by
        change ((𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) : TemperedDistribution ℝ ℂ) gS = _
        rw [← Lp.fourier_toTemperedDistribution_eq F]
        rfl
      have h3 : (F : TemperedDistribution ℝ ℂ) (𝓕 gS) = ∫ x : ℝ, (𝓕 gS x) • f x := by
        rw [Lp.toTemperedDistribution_apply F (𝓕 gS)]
        refine integral_congr_ae ?_
        filter_upwards [hf2.coeFn_toLp] with x hx
        rw [hx]
      have h4 : ∫ x : ℝ, (𝓕 gS x) • f x = ∫ ξ : ℝ, gS ξ • 𝓕 f ξ := by
        have hflip :=
          VectorFourier.integral_fourierIntegral_smul_eq_flip
            (e := Real.fourierChar) (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
            (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner gS.integrable hf1
        have hflip_eq : (innerₗ ℝ).flip = innerₗ ℝ :=
          LinearMap.ext₂ fun x y => real_inner_comm x y
        rw [hflip_eq] at hflip
        simpa only [SchwartzMap.fourier_coe] using
          (show ∫ x : ℝ, 𝓕 (gS : ℝ → ℂ) x • f x = ∫ ξ : ℝ, gS ξ • 𝓕 f ξ from hflip)
      exact h1.trans (h2.trans (h3.trans h4))
    have hsub_eq :
        (fun ξ : ℝ => g ξ • ((G : ℝ → ℂ) ξ - 𝓕 f ξ)) =
          fun ξ : ℝ => g ξ • (G : ℝ → ℂ) ξ - g ξ • 𝓕 f ξ := by
      funext ξ
      exact smul_sub (g ξ) ((G : ℝ → ℂ) ξ) (𝓕 f ξ)
    rw [hsub_eq, integral_sub hint_G hint_f, hGg, hfg, hpair, sub_self]
  filter_upwards [hzero] with ξ hξ
  exact sub_eq_zero.mp hξ

/-- For any `f ∈ L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`, its classical Fourier integral `𝓕 f` lies in `L²(ℝ, ℂ)`. -/
theorem memLp_fourier_of_integrable_memLp (f : ℝ → ℂ) (hf1 : Integrable f) (hf2 : MemLp f 2) :
    MemLp (𝓕 f) 2 volume :=
  (Lp.memLp (𝓕 (hf2.toLp f))).ae_eq (lp_fourier_ae_eq_fourier f hf1 hf2)

/-- For any `f ∈ L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`, `r ↦ ‖poleEval f (-(r : ℂ) * I)‖ ^ 2` is integrable
on `ℝ`. -/
theorem integrable_norm_poleEval_sq (f : ℝ → ℂ) (hf1 : Integrable f) (hf2 : MemLp f 2) :
    Integrable (fun r : ℝ => ‖poleEval f (-(r : ℂ) * Complex.I)‖ ^ 2) := by
  have hmem : MemLp (𝓕 f) 2 volume := memLp_fourier_of_integrable_memLp f hf1 hf2
  have hsq : Integrable (fun ξ : ℝ => ‖𝓕 f ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hcomp : Integrable (fun r : ℝ => ‖𝓕 f (r / (2 * Real.pi))‖ ^ 2) volume := by
    simpa [div_eq_inv_mul] using hsq.comp_mul_left' (inv_ne_zero hpi)
  refine hcomp.congr (Filter.Eventually.of_forall fun r => ?_)
  dsimp only
  rw [poleEval_eq_fourier]

/-- Auxiliary `L²` norm-squared integral identity for `F : Lp ℂ 2 volume`. -/
private theorem lp_norm_sq_eq_integral (F : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖F‖ ^ 2 = ∫ x : ℝ, ‖(F : ℝ → ℂ) x‖ ^ 2 := by
  have hre : ‖F‖ ^ 2 = (inner ℂ F F).re := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    norm_cast
  rw [hre, L2.inner_def]
  have hint_inner : Integrable (fun x : ℝ => inner ℂ ((F : ℝ → ℂ) x) ((F : ℝ → ℂ) x)) volume :=
    L2.integrable_inner F F
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_inner]
  congr 1 with x
  change (inner ℂ ((F : ℝ → ℂ) x) ((F : ℝ → ℂ) x)).re = ‖(F : ℝ → ℂ) x‖ ^ 2
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
  norm_cast

/-- Exact Plancherel identity for `HilbertPolya.poleEval` on `L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`:
`(1 / (2π)) * ∫ r, ‖poleEval f (-(r : ℂ) * I)‖ ^ 2 = ∫ x, ‖f x‖ ^ 2`. -/
theorem plancherel_poleEval (f : ℝ → ℂ) (hf1 : Integrable f) (hf2 : MemLp f 2) :
    (1 / (2 * Real.pi)) * ∫ r : ℝ, ‖poleEval f (-(r : ℂ) * Complex.I)‖ ^ 2 =
      ∫ x : ℝ, ‖f x‖ ^ 2 := by
  have hF_norm : ‖hf2.toLp f‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with x hx
    rw [hx]
  have hG_norm : ‖𝓕 (hf2.toLp f)‖ ^ 2 = ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [lp_fourier_ae_eq_fourier f hf1 hf2] with ξ hξ
    rw [hξ]
  have hplanch_std : ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
    rw [← hG_norm, ← hF_norm, Lp.norm_fourier_eq]
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hchange :
      ∫ r : ℝ, ‖poleEval f (-(r : ℂ) * Complex.I)‖ ^ 2 =
        (2 * Real.pi) * ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 := by
    have hrew :
        (fun r : ℝ => ‖poleEval f (-(r : ℂ) * Complex.I)‖ ^ 2) =
          fun r : ℝ => ‖𝓕 f ((2 * Real.pi)⁻¹ * r)‖ ^ 2 := by
      funext r
      rw [poleEval_eq_fourier, div_eq_inv_mul]
    rw [hrew, Measure.integral_comp_mul_left (fun ξ : ℝ => ‖𝓕 f ξ‖ ^ 2) (2 * Real.pi)⁻¹]
    rw [inv_inv, abs_of_pos hpi_pos, smul_eq_mul]
  rw [hchange, hplanch_std]
  field_simp [hpi_pos.ne']

/-- Helper: a real `L²([-L, L])` function vanishing outside `[-L, L]` coerces to an
`Integrable` complex function on `ℝ`. -/
theorem integrable_ofReal_of_support_Icc {L : ℝ} (f : ℝ → ℝ)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) L)))
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-L) L) volume) :
    Integrable (fun x : ℝ => (f x : ℂ)) := by
  have hvol_lt : volume (Set.Icc (-L) L) < ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have habs_int : IntegrableOn (fun x : ℝ => |f x|) (Set.Icc (-L) L) volume := by
    have hdom : IntegrableOn (fun x : ℝ => (f x) ^ 2 + 1) (Set.Icc (-L) L) volume :=
      hf_sq.add (integrableOn_const hvol_lt.ne)
    refine hdom.mono' hf_meas.norm ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_abs]
    nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x)]
  have hf_intOn : IntegrableOn (fun x : ℝ => (f x : ℂ)) (Set.Icc (-L) L) volume := by
    refine habs_int.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas) ?_
    filter_upwards with x
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hind : (Set.Icc (-L) L).indicator (fun x : ℝ => (f x : ℂ)) = fun x : ℝ => (f x : ℂ) := by
    funext x
    by_cases hx : x ∈ Set.Icc (-L) L
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hsupp x hx]
  rw [← hind]
  exact hf_intOn.integrable_indicator measurableSet_Icc

/-- Helper: a real `L²([-L, L])` function vanishing outside `[-L, L]` coerces to a `MemLp 2`
complex function on `ℝ`. -/
theorem memLp_two_ofReal_of_support_Icc {L : ℝ} (f : ℝ → ℝ)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) L)))
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-L) L) volume) :
    MemLp (fun x : ℝ => (f x : ℂ)) 2 volume := by
  have hmeas_all : AEStronglyMeasurable (fun x : ℝ => (f x : ℂ)) volume :=
    (integrable_ofReal_of_support_Icc f hsupp hf_meas hf_sq).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas_all]
  have hind_sq :
      (Set.Icc (-L) L).indicator (fun x : ℝ => (f x) ^ 2) =
        fun x : ℝ => ‖(f x : ℂ)‖ ^ 2 := by
    funext x
    by_cases hx : x ∈ Set.Icc (-L) L
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hsupp x hx]
  rw [← hind_sq]
  exact hf_sq.integrable_indicator measurableSet_Icc

/-- Discharges `hint_sq` unconditionally for every real `f ∈ L²([-L, L])` vanishing outside
`[-L, L]`. -/
theorem integrable_norm_poleEval_sq_of_support_Icc {L : ℝ} (f : ℝ → ℝ)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) L)))
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-L) L) volume) :
    Integrable (fun r : ℝ => ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2) :=
  integrable_norm_poleEval_sq (fun x => (f x : ℂ))
    (integrable_ofReal_of_support_Icc f hsupp hf_meas hf_sq)
    (memLp_two_ofReal_of_support_Icc f hsupp hf_meas hf_sq)

/-- Discharges `hPlancherel` unconditionally for every real `f ∈ L²([-L, L])` vanishing outside
`[-L, L]`:
`(1 / (2 * Real.pi)) * ∫ r : ℝ, ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2 = ∫ x in Set.Icc (-L) L, (f x) ^ 2`. -/
theorem plancherel_poleEval_of_support_Icc {L : ℝ} (f : ℝ → ℝ)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) L)))
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-L) L) volume) :
    (1 / (2 * Real.pi)) *
        ∫ r : ℝ, ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2 =
      ∫ x in Set.Icc (-L) L, (f x) ^ 2 := by
  have hpl :=
    plancherel_poleEval (fun x => (f x : ℂ))
      (integrable_ofReal_of_support_Icc f hsupp hf_meas hf_sq)
      (memLp_two_ofReal_of_support_Icc f hsupp hf_meas hf_sq)
  rw [hpl, ← integral_indicator measurableSet_Icc]
  congr 1 with x
  by_cases hx : x ∈ Set.Icc (-L) L
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx, hsupp x hx]

end Plancherel

section BandConcentrationPositivity

/-- Band-concentration coercivity lower bound for `HilbertPolya.archIntegral kern` on
`L²([-L, L])`, with **no `hPlancherel` and no `hint_sq` assumption** (both are discharged by
`plancherel_poleEval_of_support_Icc` and `integrable_norm_poleEval_sq_of_support_Icc`).

Replaces the vacuous uniform-`2L` Cauchy–Schwarz estimate `2 * R * L / π` in
`ArchimedeanPositivity.archIntegral_re_ge_of_threshold_split` with the actual low-band energy
concentration fraction `η` on `[-R, R]`:
`(1 / (2π)) * ∫_{[-R, R]} ‖f_hat(r)‖^2 ≤ η * ∫_{[-L, L]} f^2`. -/
theorem archIntegral_re_ge_of_band_concentration (kern : ℝ → ℝ)
    {R c_lo c_hi η L : ℝ} (hc : c_lo ≤ c_hi)
    (hlo : ∀ r ∈ Set.Icc (-R) R, c_lo ≤ kern r)
    (hhi : ∀ r, r ∉ Set.Icc (-R) R → c_hi ≤ kern r)
    (f : ℝ → ℝ) (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) L)))
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-L) L) volume)
    (hint_k : Integrable (fun r : ℝ =>
      kern r * ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2))
    (hconc :
      (1 / (2 * Real.pi)) *
          ∫ r in Set.Icc (-R) R, ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2 ≤
        η * ∫ x in Set.Icc (-L) L, (f x) ^ 2) :
    (c_hi - (c_hi - c_lo) * η) * ∫ x in Set.Icc (-L) L, (f x) ^ 2 ≤
      (archIntegral kern (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re := by
  let g : ℝ → ℝ := fun r => ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2
  have hint_sq : Integrable g :=
    integrable_norm_poleEval_sq_of_support_Icc f hsupp hf_meas hf_sq
  have hPlancherel : (1 / (2 * Real.pi)) * ∫ r : ℝ, g r = ∫ x in Set.Icc (-L) L, (f x) ^ 2 :=
    plancherel_poleEval_of_support_Icc f hsupp hf_meas hf_sq
  have hpoint :
      ∀ r : ℝ,
        c_hi * g r - (c_hi - c_lo) * (Set.Icc (-R) R).indicator g r ≤ kern r * g r := by
    intro r
    have hg : 0 ≤ g r := sq_nonneg _
    by_cases hr : r ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem hr]
      have h1 : c_hi * g r - (c_hi - c_lo) * g r = c_lo * g r := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right (hlo r hr) hg
    · rw [Set.indicator_of_notMem hr, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right (hhi r hr) hg
  have hint_ind : Integrable (fun r : ℝ => (Set.Icc (-R) R).indicator g r) :=
    hint_sq.indicator measurableSet_Icc
  have hdiff_int :
      Integrable (fun r : ℝ => c_hi * g r - (c_hi - c_lo) * (Set.Icc (-R) R).indicator g r) :=
    (hint_sq.const_mul c_hi).sub (hint_ind.const_mul (c_hi - c_lo))
  have hmain :
      c_hi * (∫ r : ℝ, g r) - (c_hi - c_lo) * (∫ r in Set.Icc (-R) R, g r) ≤
        ∫ r : ℝ, kern r * g r := by
    have hsub := integral_mono hdiff_int hint_k hpoint
    rw [integral_sub (hint_sq.const_mul c_hi) (hint_ind.const_mul (c_hi - c_lo)),
      integral_const_mul, integral_const_mul, integral_indicator measurableSet_Icc] at hsub
    exact hsub
  have hpi_inv_nonneg : 0 ≤ 1 / (2 * Real.pi) := by positivity
  have hdiff_nonneg : 0 ≤ c_hi - c_lo := sub_nonneg.mpr hc
  have hstep1 :
      (1 / (2 * Real.pi)) *
        (c_hi * (∫ r : ℝ, g r) - (c_hi - c_lo) * (∫ r in Set.Icc (-R) R, g r)) ≤
      (archIntegral kern (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re := by
    rw [archIntegral_self_re]
    exact mul_le_mul_of_nonneg_left hmain hpi_inv_nonneg
  have hPlanch_mul :
      (1 / (2 * Real.pi)) * (c_hi * ∫ r : ℝ, g r) =
        c_hi * ∫ x in Set.Icc (-L) L, (f x) ^ 2 := by
    calc
      (1 / (2 * Real.pi)) * (c_hi * ∫ r : ℝ, g r)
        = c_hi * ((1 / (2 * Real.pi)) * ∫ r : ℝ, g r) := by ring
      _ = c_hi * ∫ x in Set.Icc (-L) L, (f x) ^ 2 := by rw [hPlancherel]
  have hband_mul :
      (1 / (2 * Real.pi)) * ((c_hi - c_lo) * ∫ r in Set.Icc (-R) R, g r) ≤
        (c_hi - c_lo) * (η * ∫ x in Set.Icc (-L) L, (f x) ^ 2) := by
    calc
      (1 / (2 * Real.pi)) * ((c_hi - c_lo) * ∫ r in Set.Icc (-R) R, g r)
        = (c_hi - c_lo) * ((1 / (2 * Real.pi)) * ∫ r in Set.Icc (-R) R, g r) := by ring
      _ ≤ (c_hi - c_lo) * (η * ∫ x in Set.Icc (-L) L, (f x) ^ 2) :=
          mul_le_mul_of_nonneg_left hconc hdiff_nonneg
  have hstep2 :
      (c_hi - (c_hi - c_lo) * η) * ∫ x in Set.Icc (-L) L, (f x) ^ 2 ≤
        (1 / (2 * Real.pi)) *
          (c_hi * (∫ r : ℝ, g r) - (c_hi - c_lo) * (∫ r in Set.Icc (-R) R, g r)) := by
    linarith [hPlanch_mul, hband_mul]
  exact le_trans hstep2 hstep1

/-- General band-concentration Weil positivity theorem for any nonnegative arithmetic weight `Λ`
and spectral archimedean form `archIntegral kern`, with **no `hPlancherel` and no `hint_sq`
assumption**. -/
theorem weilForm_re_nonneg_of_band_concentration (Λ : ℕ → ℝ) (hΛ : ∀ n, 0 ≤ Λ n)
    (kern : ℝ → ℝ) (M : ℕ) {R c_lo c_hi η L : ℝ} (hc : c_lo ≤ c_hi)
    (hlo : ∀ r ∈ Set.Icc (-R) R, c_lo ≤ kern r)
    (hhi : ∀ r, r ∉ Set.Icc (-R) R → c_hi ≤ kern r)
    (hdom : constSchurBound Λ M L ≤ c_hi - (c_hi - c_lo) * η)
    (f : ℝ → ℝ) (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) L)))
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-L) L) volume)
    (hint_k : Integrable (fun r : ℝ =>
      kern r * ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2))
    (hconc :
      (1 / (2 * Real.pi)) *
          ∫ r in Set.Icc (-R) R, ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2 ≤
        η * ∫ x in Set.Icc (-L) L, (f x) ^ 2) :
    0 ≤ (weilForm Λ (archIntegral kern) M (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re := by
  refine weilForm_re_nonneg_of_arch_ge_constSchur Λ hΛ (archIntegral kern) M L f hsupp hf_meas
    hf_sq ?_
  have hnorm_nonneg : 0 ≤ ∫ x in Set.Icc (-L) L, (f x) ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun x _ => sq_nonneg (f x)
  have harch :=
    archIntegral_re_ge_of_band_concentration kern hc hlo hhi f hsupp hf_meas hf_sq hint_k hconc
  exact le_trans (mul_le_mul_of_nonneg_right hdom hnorm_nonneg) harch

/-- End-to-end band-concentration positivity theorem on `HilbertPolya.weilFormZeta` for even real
functions supported on `[-L, L]`, with **no `hPlancherel` and no `hint_sq` assumption**.

Unlike `ArchimedeanPositivity.weilFormZeta_re_nonneg_of_even_threshold_split` (whose uniform `2L`
factor `2 * R * L / π` becomes vacuous past `L = (log 2) / 2`), this theorem is genuinely
satisfiable by concrete nonzero even functions in the prime-active regime `L > (log 2) / 2`,
`M ≥ 2` (see `exists_prime_active_even_nonzero_satisfies_band_concentration`). -/
theorem weilFormZeta_re_nonneg_of_even_band_concentration (M : ℕ)
    {R c_lo c_hi η L : ℝ} (hc : c_lo ≤ c_hi)
    (hlo : ∀ r ∈ Set.Icc (-R) R, c_lo ≤ archKernZeta r)
    (hhi : ∀ r, r ∉ Set.Icc (-R) R → c_hi ≤ archKernZeta r)
    (hdom : constSchurBoundZeta M L ≤ c_hi - (c_hi - c_lo) * η)
    (f : ℝ → ℝ) (heven : ∀ u, f (-u) = f u)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) L)))
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-L) L) volume)
    (hint_k : Integrable (fun r : ℝ =>
      archKernZeta r * ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2))
    (hconc :
      (1 / (2 * Real.pi)) *
          ∫ r in Set.Icc (-R) R, ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2 ≤
        η * ∫ x in Set.Icc (-L) L, (f x) ^ 2) :
    0 ≤ (weilFormZeta M (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re := by
  refine weilFormZeta_re_nonneg_of_archZeta_ge_constSchur M L f hsupp hf_meas hf_sq ?_
  have hnorm_nonneg : 0 ≤ ∫ x in Set.Icc (-L) L, (f x) ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun x _ => sq_nonneg (f x)
  have harch :=
    archIntegral_re_ge_of_band_concentration archKernZeta hc hlo hhi f hsupp hf_meas hf_sq
      hint_k hconc
  have hpole :=
    archIntegral_le_archZeta_re_of_even (fun x => (f x : ℂ)) (fun u => by simp [heven u])
  exact le_trans (mul_le_mul_of_nonneg_right hdom hnorm_nonneg) (le_trans harch hpole)

/-- End-to-end band-concentration positivity theorem on `HilbertPolya.weilFormZeta` for
nonnegative real functions supported on `[-L, L]` (no evenness, no `hPlancherel`, no `hint_sq`). -/
theorem weilFormZeta_re_nonneg_of_nonneg_band_concentration (M : ℕ)
    {R c_lo c_hi η L : ℝ} (hc : c_lo ≤ c_hi)
    (hlo : ∀ r ∈ Set.Icc (-R) R, c_lo ≤ archKernZeta r)
    (hhi : ∀ r, r ∉ Set.Icc (-R) R → c_hi ≤ archKernZeta r)
    (hdom : constSchurBoundZeta M L ≤ c_hi - (c_hi - c_lo) * η)
    (f : ℝ → ℝ) (hf_nonneg : ∀ u, 0 ≤ f u)
    (hsupp : ∀ x, x ∉ Set.Icc (-L) L → f x = 0)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-L) L)))
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-L) L) volume)
    (hint_k : Integrable (fun r : ℝ =>
      archKernZeta r * ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2))
    (hconc :
      (1 / (2 * Real.pi)) *
          ∫ r in Set.Icc (-R) R, ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2 ≤
        η * ∫ x in Set.Icc (-L) L, (f x) ^ 2) :
    0 ≤ (weilFormZeta M (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re := by
  refine weilFormZeta_re_nonneg_of_archZeta_ge_constSchur M L f hsupp hf_meas hf_sq ?_
  have hnorm_nonneg : 0 ≤ ∫ x in Set.Icc (-L) L, (f x) ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun x _ => sq_nonneg (f x)
  have harch :=
    archIntegral_re_ge_of_band_concentration archKernZeta hc hlo hhi f hsupp hf_meas hf_sq
      hint_k hconc
  have hpole := archIntegral_le_archZeta_re_of_nonneg_real f hf_nonneg
  exact le_trans (mul_le_mul_of_nonneg_right hdom hnorm_nonneg) (le_trans harch hpole)

end BandConcentrationPositivity

section PrimeActiveRegime

/-- Concrete prime-active support threshold: `(log 2) / 2 < 9 / 25 = 0.36`, so the prime `p = 2`
lies strictly inside the active shift window `[-2L, 2L]` at `L = 9 / 25`. -/
theorem half_log_two_lt_point36 : Real.log 2 / 2 < (9 / 25 : ℝ) := by
  linarith [Real.log_two_lt_d9]

/-- Exact evaluation of the constant-weight Schur prime sum at `M = 2`, `L = 9 / 25`:
`p = 2` genuinely enters with `constSchurBoundZeta 2 (9 / 25) = 2 * (log 2 / √2)`. -/
theorem constSchurBoundZeta_two_point36_eq :
    constSchurBoundZeta 2 (9 / 25) = 2 * (Real.log 2 / Real.sqrt 2) := by
  unfold constSchurBoundZeta constSchurBound
  have hIcc : Finset.Icc (2 : ℕ) 2 = {2} := by decide
  have hle : Real.log (2 : ℝ) ≤ 2 * (9 / 25 : ℝ) := by
    linarith [half_log_two_lt_point36]
  rw [hIcc, Finset.sum_singleton]
  simp only [Nat.cast_ofNat, hle, ↓reduceIte,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]

/-- At `M = 2`, `L = 9 / 25`, the prime-shift Schur bound is strictly positive (`p = 2` is
strictly active). -/
theorem constSchurBoundZeta_two_point36_pos :
    0 < constSchurBoundZeta 2 (9 / 25) := by
  rw [constSchurBoundZeta_two_point36_eq]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  positivity

/-- Rigorous numerical upper bound `constSchurBoundZeta 2 (9 / 25) = √2 * log 2 < 1`
(numerically `≈ 0.98026`). -/
theorem constSchurBoundZeta_two_point36_lt_one :
    constSchurBoundZeta 2 (9 / 25) < 1 := by
  rw [constSchurBoundZeta_two_point36_eq]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 142 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 694 / 1000 := by
    linarith [Real.log_two_lt_d9]
  have hrew : 2 * (Real.log 2 / Real.sqrt 2) = Real.sqrt 2 * Real.log 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hsqrt2_pos.ne']
    linarith
  rw [hrew]
  nlinarith

/-- Concrete parameter satisfiability at `M = 2`, `L = 9 / 25`: for ANY lower-band bound `c_lo`
and upper-band threshold `c_hi` with `c_lo ≤ c_hi` and `1 ≤ c_hi` (for example `c_lo = -6`,
`c_hi = 2`), there exists a low-band concentration budget `η ∈ (0, 1)` dominating
`constSchurBoundZeta 2 (9 / 25)`. -/
theorem exists_prime_active_band_concentration_params {c_lo c_hi : ℝ}
    (hc : c_lo ≤ c_hi) (hhi : 1 ≤ c_hi) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      constSchurBoundZeta 2 (9 / 25) ≤ c_hi - (c_hi - c_lo) * η := by
  have hlt1 : constSchurBoundZeta 2 (9 / 25) < 1 := constSchurBoundZeta_two_point36_lt_one
  by_cases heq : c_lo = c_hi
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    rw [heq, sub_self, zero_mul, sub_zero]
    linarith
  · have hdiff_pos : 0 < c_hi - c_lo := sub_pos.mpr (lt_of_le_of_ne hc heq)
    let δ : ℝ := c_hi - constSchurBoundZeta 2 (9 / 25)
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    let η : ℝ := min (1 / 2) (δ / (c_hi - c_lo))
    refine ⟨η, ?_, ?_, ?_⟩
    · exact lt_min (by norm_num) (div_pos hδ_pos hdiff_pos)
    · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    · have hη_le : η ≤ δ / (c_hi - c_lo) := min_le_right _ _
      have hmul : (c_hi - c_lo) * η ≤ δ := by
        calc
          (c_hi - c_lo) * η ≤ (c_hi - c_lo) * (δ / (c_hi - c_lo)) :=
            mul_le_mul_of_nonneg_left hη_le hdiff_pos.le
          _ = δ := mul_div_cancel₀ δ hdiff_pos.ne'
      dsimp [δ] at hmul
      linarith

/-- Explicit numerical instantiation (`c_lo = -6`, `c_hi = 2`, `η = 1 / 10`):
`constSchurBoundZeta 2 (9 / 25) < 1 < 6 / 5 = 2 - (2 - (-6)) * (1 / 10)`. -/
theorem prime_active_band_concentration_concrete_bound :
    constSchurBoundZeta 2 (9 / 25) ≤ (2 : ℝ) - ((2 : ℝ) - (-6 : ℝ)) * (1 / 10 : ℝ) := by
  linarith [constSchurBoundZeta_two_point36_lt_one]

end PrimeActiveRegime

section HighFrequencyWitness

/-- Explicit continuous even tent function supported on `[-L, L]`: `tentFn L x = max 0 (L - |x|)`. -/
def tentFn (L x : ℝ) : ℝ :=
  max 0 (L - |x|)

theorem tentFn_continuous (L : ℝ) : Continuous (tentFn L) := by
  unfold tentFn
  fun_prop

theorem tentFn_even (L x : ℝ) : tentFn L (-x) = tentFn L x := by
  simp [tentFn, abs_neg]

theorem tentFn_nonneg (L x : ℝ) : 0 ≤ tentFn L x :=
  le_max_left _ _

theorem tentFn_eq_zero_of_notMem_Icc {L x : ℝ} (hx : x ∉ Set.Icc (-L) L) :
    tentFn L x = 0 := by
  unfold tentFn
  rw [max_eq_left_iff]
  have hgt : L < |x| := lt_of_not_ge fun hle => hx (abs_le.mp hle)
  linarith

/-- Strictly positive `L²` energy of `tentFn L` on `[-L, L]` whenever `0 < L`. -/
theorem integral_tentFn_sq_pos {L : ℝ} (hL : 0 < L) :
    0 < ∫ x in Set.Icc (-L) L, (tentFn L x) ^ 2 := by
  have hsub : Set.Icc (-(L / 2)) (L / 2) ⊆ Set.Icc (-L) L := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont_sq : Continuous (fun x : ℝ => (tentFn L x) ^ 2) :=
    (tentFn_continuous L).pow 2
  have hint_full : IntegrableOn (fun x : ℝ => (tentFn L x) ^ 2) (Set.Icc (-L) L) volume :=
    hcont_sq.continuousOn.integrableOn_Icc
  have hint_half : IntegrableOn (fun x : ℝ => (tentFn L x) ^ 2) (Set.Icc (-(L / 2)) (L / 2)) volume :=
    hcont_sq.continuousOn.integrableOn_Icc
  have hvol_lt : volume (Set.Icc (-(L / 2)) (L / 2)) < ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hconst_int : IntegrableOn (fun _ : ℝ => (L / 2) ^ 2) (Set.Icc (-(L / 2)) (L / 2)) volume :=
    integrableOn_const hvol_lt.ne
  have hlow_on :
      ∫ x in Set.Icc (-(L / 2)) (L / 2), (L / 2) ^ 2 ≤
        ∫ x in Set.Icc (-(L / 2)) (L / 2), (tentFn L x) ^ 2 := by
    refine setIntegral_mono_on hconst_int hint_half measurableSet_Icc fun x hx => ?_
    have habs : |x| ≤ L / 2 := abs_le.mpr hx
    have hge : L / 2 ≤ tentFn L x := by
      unfold tentFn
      exact le_trans (by linarith) (le_max_right 0 (L - |x|))
    exact pow_le_pow_left₀ (by positivity) hge 2
  have hmono_set :
      ∫ x in Set.Icc (-(L / 2)) (L / 2), (tentFn L x) ^ 2 ≤
        ∫ x in Set.Icc (-L) L, (tentFn L x) ^ 2 :=
    setIntegral_mono_set hint_full
      (Filter.Eventually.of_forall fun x => sq_nonneg (tentFn L x))
      (Filter.Eventually.of_forall fun _ hx => hsub hx)
  have hconst_val :
      ∫ x in Set.Icc (-(L / 2)) (L / 2), (L / 2) ^ 2 = L * (L / 2) ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hpos : 0 < L * (L / 2) ^ 2 := by positivity
  linarith

/-- High-frequency cosine-modulated even tent function `f_ω(x) = cos(ω * x) * tentFn L x`. -/
noncomputable def modulatedTent (L ω x : ℝ) : ℝ :=
  Real.cos (ω * x) * tentFn L x

theorem modulatedTent_continuous (L ω : ℝ) : Continuous (modulatedTent L ω) := by
  unfold modulatedTent
  exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul (tentFn_continuous L)

theorem modulatedTent_even (L ω x : ℝ) : modulatedTent L ω (-x) = modulatedTent L ω x := by
  simp [modulatedTent, tentFn_even, mul_neg, Real.cos_neg]

theorem modulatedTent_eq_zero_of_notMem_Icc {L ω x : ℝ} (hx : x ∉ Set.Icc (-L) L) :
    modulatedTent L ω x = 0 := by
  simp [modulatedTent, tentFn_eq_zero_of_notMem_Icc hx]

/-- Exact frequency-splitting formula for the Fourier transform of `modulatedTent L ω`:
`poleEval (modulatedTent L ω)_ℂ (-r * I) = (1/2) * (𝓕 φ_ℂ ((r - ω)/(2π)) + 𝓕 φ_ℂ ((r + ω)/(2π)))`. -/
theorem poleEval_modulatedTent (L ω r : ℝ) :
    poleEval (fun x => (modulatedTent L ω x : ℂ)) (-(r : ℂ) * Complex.I) =
      (1 / 2 : ℂ) *
        (𝓕 (fun x : ℝ => (tentFn L x : ℂ)) ((r - ω) / (2 * Real.pi)) +
          𝓕 (fun x : ℝ => (tentFn L x : ℂ)) ((r + ω) / (2 * Real.pi))) := by
  have hφ_int : Integrable (fun x : ℝ => (tentFn L x : ℂ)) :=
    integrable_ofReal_of_support_Icc (tentFn L)
      (fun x hx => tentFn_eq_zero_of_notMem_Icc hx)
      (tentFn_continuous L).aestronglyMeasurable
      ((tentFn_continuous L).pow 2).continuousOn.integrableOn_Icc
  have h1 : Integrable (fun x : ℝ =>
      (tentFn L x : ℂ) * Complex.exp (-((r - ω : ℝ) : ℂ) * Complex.I * (x : ℂ))) := by
    refine hφ_int.norm.mono' ?_ ?_
    · exact (Complex.continuous_ofReal.comp (tentFn_continuous L)).aestronglyMeasurable.mul
        (by fun_prop)
    · filter_upwards with x
      rw [norm_mul]
      have hexp :
          -((r - ω : ℝ) : ℂ) * Complex.I * (x : ℂ) = (((-((r - ω) * x) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h2 : Integrable (fun x : ℝ =>
      (tentFn L x : ℂ) * Complex.exp (-((r + ω : ℝ) : ℂ) * Complex.I * (x : ℂ))) := by
    refine hφ_int.norm.mono' ?_ ?_
    · exact (Complex.continuous_ofReal.comp (tentFn_continuous L)).aestronglyMeasurable.mul
        (by fun_prop)
    · filter_upwards with x
      rw [norm_mul]
      have hexp :
          -((r + ω : ℝ) : ℂ) * Complex.I * (x : ℂ) = (((-((r + ω) * x) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [← poleEval_eq_fourier, ← poleEval_eq_fourier]
  unfold poleEval
  rw [← integral_add h1 h2, ← integral_const_mul]
  congr 1 with x
  have hcos : ((Real.cos (ω * x) : ℝ) : ℂ) =
      (Complex.exp ((ω * x : ℂ) * Complex.I) + Complex.exp (-((ω * x : ℂ) * Complex.I))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    push_cast
    ring_nf
  have hexp1 :
      Complex.exp ((ω * x : ℂ) * Complex.I) * Complex.exp (-(r : ℂ) * Complex.I * (x : ℂ)) =
        Complex.exp (-((r - ω : ℝ) : ℂ) * Complex.I * (x : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hexp2 :
      Complex.exp (-((ω * x : ℂ) * Complex.I)) * Complex.exp (-(r : ℂ) * Complex.I * (x : ℂ)) =
        Complex.exp (-((r + ω : ℝ) : ℂ) * Complex.I * (x : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [modulatedTent, Complex.ofReal_mul, hcos]
  calc
    (Complex.exp ((ω * x : ℂ) * Complex.I) + Complex.exp (-((ω * x : ℂ) * Complex.I))) / 2 *
        (tentFn L x : ℂ) * Complex.exp (-(r : ℂ) * Complex.I * (x : ℂ))
      = (1 / 2 : ℂ) *
          ((tentFn L x : ℂ) *
              (Complex.exp ((ω * x : ℂ) * Complex.I) *
                Complex.exp (-(r : ℂ) * Complex.I * (x : ℂ))) +
            (tentFn L x : ℂ) *
              (Complex.exp (-((ω * x : ℂ) * Complex.I)) *
                Complex.exp (-(r : ℂ) * Complex.I * (x : ℂ)))) := by ring
    _ = (1 / 2 : ℂ) *
          ((tentFn L x : ℂ) * Complex.exp (-((r - ω : ℝ) : ℂ) * Complex.I * (x : ℂ)) +
            (tentFn L x : ℂ) * Complex.exp (-((r + ω : ℝ) : ℂ) * Complex.I * (x : ℂ))) := by
        rw [hexp1, hexp2]

/-- Exact energy formula for `modulatedTent L ω` via the double-angle cosine identity:
`∫_{[-L, L]} (modulatedTent L ω)^2 = (1/2) * ∫_{[-L, L]} (tentFn L)^2 + (1/2) * Re(𝓕 (tentFn L)^2 (ω / π))`. -/
theorem integral_modulatedTent_sq_eq (L ω : ℝ) :
    ∫ x in Set.Icc (-L) L, (modulatedTent L ω x) ^ 2 =
      (1 / 2 : ℝ) * (∫ x in Set.Icc (-L) L, (tentFn L x) ^ 2) +
        (1 / 2 : ℝ) * (𝓕 (fun x : ℝ => (((tentFn L x) ^ 2 : ℝ) : ℂ)) (ω / Real.pi)).re := by
  have hsq_cont : Continuous (fun x : ℝ => (tentFn L x) ^ 2) := (tentFn_continuous L).pow 2
  have hsq_intOn : IntegrableOn (fun x : ℝ => (tentFn L x) ^ 2) (Set.Icc (-L) L) volume :=
    hsq_cont.continuousOn.integrableOn_Icc
  have hcos_intOn :
      IntegrableOn (fun x : ℝ => Real.cos (2 * ω * x) * (tentFn L x) ^ 2)
        (Set.Icc (-L) L) volume :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hsq_cont).continuousOn.integrableOn_Icc
  have hpt :
      ∀ x : ℝ,
        (modulatedTent L ω x) ^ 2 =
          (1 / 2 : ℝ) * (tentFn L x) ^ 2 +
            (1 / 2 : ℝ) * (Real.cos (2 * ω * x) * (tentFn L x) ^ 2) := by
    intro x
    unfold modulatedTent
    have hcos_sq : (Real.cos (ω * x)) ^ 2 = (1 + Real.cos (2 * (ω * x))) / 2 := by
      have := Real.cos_two_mul (ω * x)
      linarith
    have h2 : 2 * (ω * x) = 2 * ω * x := by ring
    rw [mul_pow, hcos_sq, h2]
    ring
  have hsplit :
      ∫ x in Set.Icc (-L) L, (modulatedTent L ω x) ^ 2 =
        (1 / 2 : ℝ) * (∫ x in Set.Icc (-L) L, (tentFn L x) ^ 2) +
          (1 / 2 : ℝ) * ∫ x in Set.Icc (-L) L, Real.cos (2 * ω * x) * (tentFn L x) ^ 2 := by
    simp_rw [hpt]
    rw [integral_add (hsq_intOn.const_mul (1 / 2)) (hcos_intOn.const_mul (1 / 2)),
      integral_const_mul, integral_const_mul]
  rw [hsplit]
  congr 2
  have hfourier_int :
      Integrable (fun x : ℝ =>
        Complex.exp (↑(-2 * Real.pi * inner ℝ x (ω / Real.pi)) * Complex.I) *
          (((tentFn L x) ^ 2 : ℝ) : ℂ)) volume := by
    have hbase : Integrable (fun x : ℝ => (((tentFn L x) ^ 2 : ℝ) : ℂ)) volume := by
      have hind :
          (Set.Icc (-L) L).indicator (fun x : ℝ => (((tentFn L x) ^ 2 : ℝ) : ℂ)) =
            fun x : ℝ => (((tentFn L x) ^ 2 : ℝ) : ℂ) := by
        funext x
        by_cases hx : x ∈ Set.Icc (-L) L
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx, tentFn_eq_zero_of_notMem_Icc hx]
      rw [← hind]
      exact (Complex.continuous_ofReal.comp hsq_cont).continuousOn.integrableOn_Icc.integrable_indicator
        measurableSet_Icc
    refine hbase.norm.mono' ?_ ?_
    · exact (by fun_prop : Continuous fun x : ℝ =>
        Complex.exp (↑(-2 * Real.pi * inner ℝ x (ω / Real.pi)) * Complex.I) *
          (((tentFn L x) ^ 2 : ℝ) : ℂ)).aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [Real.fourier_eq']
  simp_rw [smul_eq_mul]
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hfourier_int]
  rw [← integral_indicator measurableSet_Icc]
  congr 1 with x
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hangle : -2 * Real.pi * inner ℝ x (ω / Real.pi) = -(2 * ω * x) := by
    change -2 * Real.pi * ((ω / Real.pi) * x) = -(2 * ω * x)
    field_simp [hpi]
  by_cases hx : x ∈ Set.Icc (-L) L
  · rw [Set.indicator_of_mem hx]
    change Real.cos (2 * ω * x) * (tentFn L x) ^ 2 =
      (Complex.exp (↑(-2 * Real.pi * inner ℝ x (ω / Real.pi)) * Complex.I) *
        (((tentFn L x) ^ 2 : ℝ) : ℂ)).re
    rw [hangle, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  · rw [Set.indicator_of_notMem hx, tentFn_eq_zero_of_notMem_Icc hx]
    simp

/-- Helper: Riemann–Lebesgue threshold form for `𝓕 g` on `ℝ`: for every `ε > 0`, there exists
`T ≥ 0` such that `T ≤ |ξ| → ‖𝓕 g ξ‖ ≤ ε`. -/
private theorem exists_fourier_norm_le_of_ge (g : ℝ → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ ξ : ℝ, T ≤ |ξ| → ‖𝓕 g ξ‖ ≤ ε := by
  have htend : Tendsto (𝓕 g) (cocompact ℝ) (𝓝 0) := Real.zero_at_infty_fourier g
  have hev : ∀ᶠ ξ : ℝ in cocompact ℝ, ‖𝓕 g ξ‖ < ε := by
    have hmem : {z : ℂ | ‖z‖ < ε} ∈ 𝓝 (0 : ℂ) := by
      simpa [Metric.ball, dist_eq_norm] using Metric.ball_mem_nhds (0 : ℂ) hε
    exact htend.eventually hmem
  rw [← comap_dist_left_atTop_eq_cocompact (0 : ℝ), Filter.eventually_comap,
    Filter.eventually_atTop] at hev
  obtain ⟨T₀, hT₀⟩ := hev
  refine ⟨max 0 T₀, le_max_left _ _, fun ξ hξ => ?_⟩
  have hge : T₀ ≤ dist (0 : ℝ) ξ := by
    rw [Real.dist_eq, zero_sub, abs_neg]
    exact le_trans (le_max_right 0 T₀) hξ
  exact (hT₀ (dist (0 : ℝ) ξ) hge ξ rfl).le

/-- **Constructive Band-Concentration Witness via Riemann–Lebesgue**:
for EVERY `L > 0`, EVERY low-frequency cutoff `R ≥ 0`, and EVERY target low-band energy fraction
`η > 0`, there exists a modulation frequency `ω : ℝ` such that the explicit continuous even
compactly supported function `f = modulatedTent L ω` is strictly nonzero in `L²([-L, L])` and
concentrates at most fraction `η` of its `L²` energy inside `[-R, R]`.

This constructively establishes high-frequency band-concentration satisfiability
for ALL `L > (log 2) / 2` and ALL `R ≥ 0`. -/
theorem exists_even_nonzero_band_concentrated {L R η : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hη : 0 < η) :
    ∃ ω : ℝ,
      Continuous (modulatedTent L ω) ∧
      (∀ u : ℝ, modulatedTent L ω (-u) = modulatedTent L ω u) ∧
      (∀ x : ℝ, x ∉ Set.Icc (-L) L → modulatedTent L ω x = 0) ∧
      0 < ∫ x in Set.Icc (-L) L, (modulatedTent L ω x) ^ 2 ∧
      (1 / (2 * Real.pi)) *
          ∫ r in Set.Icc (-R) R,
            ‖poleEval (fun x => (modulatedTent L ω x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2 ≤
        η * ∫ x in Set.Icc (-L) L, (modulatedTent L ω x) ^ 2 := by
  set I0 : ℝ := ∫ x in Set.Icc (-L) L, (tentFn L x) ^ 2
  have hI0_pos : 0 < I0 := integral_tentFn_sq_pos hL
  -- Choose `T₁` so that `|Re(𝓕 (tentFn L)^2 (ω / π))| ≤ I0 / 2` for `ω ≥ π * T₁`,
  -- ensuring `∫ (modulatedTent L ω)^2 ≥ I0 / 4 > 0`.
  obtain ⟨T₁, hT₁_nonneg, hT₁⟩ :=
    exists_fourier_norm_le_of_ge (fun x : ℝ => (((tentFn L x) ^ 2 : ℝ) : ℂ))
      (show (0 : ℝ) < I0 / 2 by positivity)
  -- Choose `ε > 0` so that `(R / π) * ε ^ 2 ≤ η * (I0 / 4)`.
  let ε : ℝ := Real.sqrt (η * (I0 / 4) / ((R + 1) / Real.pi))
  have hR1_pos : 0 < (R + 1) / Real.pi := by positivity
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos (by positivity) hR1_pos)
  have hε_sq : ((R + 1) / Real.pi) * ε ^ 2 = η * (I0 / 4) := by
    rw [Real.sq_sqrt (div_nonneg (by positivity) hR1_pos.le)]
    field_simp [hR1_pos.ne']
  -- Choose `T₂` so that `‖𝓕 (tentFn L)_ℂ ξ‖ ≤ ε` for `|ξ| ≥ T₂`.
  obtain ⟨T₂, hT₂_nonneg, hT₂⟩ :=
    exists_fourier_norm_le_of_ge (fun x : ℝ => (tentFn L x : ℂ)) hε_pos
  -- Pick `ω := max (Real.pi * T₁) (R + 2 * Real.pi * T₂)`.
  let ω : ℝ := max (Real.pi * T₁) (R + 2 * Real.pi * T₂)
  have hω1 : Real.pi * T₁ ≤ ω := le_max_left _ _
  have hω2 : R + 2 * Real.pi * T₂ ≤ ω := le_max_right _ _
  have hω_nonneg : 0 ≤ ω := le_trans (by positivity) hω1
  -- Lower bound `∫ (modulatedTent L ω)^2 ≥ I0 / 4 > 0`.
  have hnorm_ge : I0 / 4 ≤ ∫ x in Set.Icc (-L) L, (modulatedTent L ω x) ^ 2 := by
    rw [integral_modulatedTent_sq_eq L ω]
    have hξ1 : T₁ ≤ |ω / Real.pi| := by
      rw [abs_of_nonneg (div_nonneg hω_nonneg Real.pi_pos.le)]
      exact (le_div_iff₀ Real.pi_pos).mpr (by linarith)
    have hre_le :
        |(𝓕 (fun x : ℝ => (((tentFn L x) ^ 2 : ℝ) : ℂ)) (ω / Real.pi)).re| ≤ I0 / 2 :=
      le_trans (Complex.abs_re_le_norm _) (hT₁ (ω / Real.pi) hξ1)
    have hre_ge : -(I0 / 2) ≤ (𝓕 (fun x : ℝ => (((tentFn L x) ^ 2 : ℝ) : ℂ)) (ω / Real.pi)).re :=
      (abs_le.mp hre_le).1
    linarith
  have hnorm_pos : 0 < ∫ x in Set.Icc (-L) L, (modulatedTent L ω x) ^ 2 :=
    lt_of_lt_of_le (by positivity) hnorm_ge
  -- Pointwise bound on `[-R, R]`: `‖poleEval (modulatedTent L ω)_ℂ (-r * I)‖ ≤ ε`.
  have hpt_band :
      ∀ r ∈ Set.Icc (-R) R,
        ‖poleEval (fun x => (modulatedTent L ω x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2 ≤ ε ^ 2 := by
    intro r hr
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hminus : T₂ ≤ |(r - ω) / (2 * Real.pi)| := by
      rw [abs_div, abs_of_pos h2pi_pos, le_div_iff₀ h2pi_pos]
      have hsub : ω - r ≥ 2 * Real.pi * T₂ := by linarith [hr.2]
      have habs : ω - r ≤ |r - ω| := by
        rw [abs_sub_comm]
        exact le_abs_self (ω - r)
      linarith
    have hplus : T₂ ≤ |(r + ω) / (2 * Real.pi)| := by
      rw [abs_div, abs_of_pos h2pi_pos, le_div_iff₀ h2pi_pos]
      have hadd : r + ω ≥ 2 * Real.pi * T₂ := by linarith [hr.1]
      exact le_trans (by linarith) (le_abs_self (r + ω))
    have hnorm_le :
        ‖poleEval (fun x => (modulatedTent L ω x : ℂ)) (-(r : ℂ) * Complex.I)‖ ≤ ε := by
      rw [poleEval_modulatedTent L ω r, norm_mul]
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [hhalf]
      have htri := norm_add_le
        (𝓕 (fun x : ℝ => (tentFn L x : ℂ)) ((r - ω) / (2 * Real.pi)))
        (𝓕 (fun x : ℝ => (tentFn L x : ℂ)) ((r + ω) / (2 * Real.pi)))
      have h1 := hT₂ ((r - ω) / (2 * Real.pi)) hminus
      have h2 := hT₂ ((r + ω) / (2 * Real.pi)) hplus
      linarith
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  -- Integrate over `[-R, R]`.
  have hf_meas :
      AEStronglyMeasurable (modulatedTent L ω) (volume.restrict (Set.Icc (-L) L)) :=
    (modulatedTent_continuous L ω).aestronglyMeasurable
  have hf_sq :
      IntegrableOn (fun x => (modulatedTent L ω x) ^ 2) (Set.Icc (-L) L) volume :=
    ((modulatedTent_continuous L ω).pow 2).continuousOn.integrableOn_Icc
  have hint_sq :
      Integrable (fun r : ℝ =>
        ‖poleEval (fun x => (modulatedTent L ω x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2) :=
    integrable_norm_poleEval_sq_of_support_Icc (modulatedTent L ω)
      (fun x hx => modulatedTent_eq_zero_of_notMem_Icc hx) hf_meas hf_sq
  have hvol_R_lt : volume (Set.Icc (-R) R) < ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hvol_R_real : volume.real (Set.Icc (-R) R) = 2 * R := by
    rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hband_int :
      ∫ r in Set.Icc (-R) R,
        ‖poleEval (fun x => (modulatedTent L ω x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2 ≤
        (2 * R) * ε ^ 2 := by
    have hconst_int : IntegrableOn (fun _ : ℝ => ε ^ 2) (Set.Icc (-R) R) volume :=
      integrableOn_const hvol_R_lt.ne
    have hle := setIntegral_mono_on hint_sq.integrableOn hconst_int measurableSet_Icc hpt_band
    rw [setIntegral_const, smul_eq_mul, hvol_R_real] at hle
    exact hle
  have hconc :
      (1 / (2 * Real.pi)) *
          ∫ r in Set.Icc (-R) R,
            ‖poleEval (fun x => (modulatedTent L ω x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2 ≤
        η * ∫ x in Set.Icc (-L) L, (modulatedTent L ω x) ^ 2 := by
    have h1 :
        (1 / (2 * Real.pi)) *
            ∫ r in Set.Icc (-R) R,
              ‖poleEval (fun x => (modulatedTent L ω x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2 ≤
          (R / Real.pi) * ε ^ 2 := by
      calc
        (1 / (2 * Real.pi)) *
            ∫ r in Set.Icc (-R) R,
              ‖poleEval (fun x => (modulatedTent L ω x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2
          ≤ (1 / (2 * Real.pi)) * ((2 * R) * ε ^ 2) :=
            mul_le_mul_of_nonneg_left hband_int (by positivity)
        _ = (R / Real.pi) * ε ^ 2 := by field_simp [Real.pi_ne_zero]
    have h2 : (R / Real.pi) * ε ^ 2 ≤ ((R + 1) / Real.pi) * ε ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ε)
      exact div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le
    have h3 : η * (I0 / 4) ≤ η * ∫ x in Set.Icc (-L) L, (modulatedTent L ω x) ^ 2 :=
      mul_le_mul_of_nonneg_left hnorm_ge hη.le
    linarith [h1, h2, hε_sq, h3]
  exact ⟨ω, modulatedTent_continuous L ω, modulatedTent_even L ω,
    fun x hx => modulatedTent_eq_zero_of_notMem_Icc hx, hnorm_pos, hconc⟩

/-- Joint satisfiability of ALL functional, numerical, and band-concentration hypotheses of
`weilFormZeta_re_nonneg_of_even_band_concentration` in the prime-active regime
`L = 9 / 25 > (log 2) / 2`, `M = 2` (`0 < constSchurBoundZeta 2 (9 / 25) < 1`):
for EVERY cutoff `R ≥ 0` and EVERY spectral split `c_lo ≤ c_hi` with `1 ≤ c_hi`, there exist
`η ∈ (0, 1)` and a concrete continuous even nonzero `f = modulatedTent (9 / 25) ω` supported on
`[-(9 / 25), 9 / 25]` satisfying BOTH the prime-dominating threshold inequality
`constSchurBoundZeta 2 (9 / 25) ≤ c_hi - (c_hi - c_lo) * η` AND the band-concentration bound on
`[-R, R]`. -/
theorem exists_prime_active_even_nonzero_satisfies_band_concentration
    {R c_lo c_hi : ℝ} (hR : 0 ≤ R) (hc : c_lo ≤ c_hi) (hhi : 1 ≤ c_hi) :
    ∃ (η ω : ℝ),
      0 < η ∧ η < 1 ∧
      constSchurBoundZeta 2 (9 / 25) ≤ c_hi - (c_hi - c_lo) * η ∧
      Continuous (modulatedTent (9 / 25) ω) ∧
      (∀ u : ℝ, modulatedTent (9 / 25) ω (-u) = modulatedTent (9 / 25) ω u) ∧
      (∀ x : ℝ, x ∉ Set.Icc (-(9 / 25 : ℝ)) (9 / 25) → modulatedTent (9 / 25) ω x = 0) ∧
      0 < ∫ x in Set.Icc (-(9 / 25 : ℝ)) (9 / 25), (modulatedTent (9 / 25) ω x) ^ 2 ∧
      (1 / (2 * Real.pi)) *
          ∫ r in Set.Icc (-R) R,
            ‖poleEval (fun x => (modulatedTent (9 / 25) ω x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2 ≤
        η * ∫ x in Set.Icc (-(9 / 25 : ℝ)) (9 / 25), (modulatedTent (9 / 25) ω x) ^ 2 := by
  obtain ⟨η, hη_pos, hη_lt, hdom⟩ := exists_prime_active_band_concentration_params hc hhi
  obtain ⟨ω, hcont, heven, hsupp, hpos, hconc⟩ :=
    exists_even_nonzero_band_concentrated (L := (9 / 25 : ℝ)) (by norm_num) hR hη_pos
  exact ⟨η, ω, hη_pos, hη_lt, hdom, hcont, heven, hsupp, hpos, hconc⟩

/-- Concrete dipping-then-positive model archimedean kernel taking value `c_lo` on `[-R, R]` and
`c_hi` on `|r| > R` (for example `c_lo = -6`, `c_hi = 2`, modelling the negative dip of
`archKernZeta` near `r = 0` and its positive tail). -/
noncomputable def dipKern (R c_lo c_hi r : ℝ) : ℝ :=
  if r ∈ Set.Icc (-R) R then c_lo else c_hi

/-- **Unconditional Prime-Engaging End-to-End Positivity Witness (`L = 9/25 > (log 2)/2`, `M = 2`)**:
for EVERY negative-dip bandwidth `R ≥ 0`, with the prime `p = 2` strictly active
(`Real.log 2 / 2 < 9 / 25` and `0 < constSchurBoundZeta 2 (9 / 25) = 2 log 2 / √2 < 1`), there
exists an explicit continuous even nonzero function `f = modulatedTent (9 / 25) ω` supported on
`[-(9 / 25), 9 / 25]` whose Weil form with von Mangoldt weight `Λ`, `s = 0, 1` pole term
`zetaPoleTerm`, and dipping spectral kernel `dipKern R (-6) 2` is unconditionally nonnegative. -/
theorem exists_prime_active_even_nonzero_weil_pos {R : ℝ} (hR : 0 ≤ R) :
    ∃ ω : ℝ,
      0 < ∫ x in Set.Icc (-(9 / 25 : ℝ)) (9 / 25), (modulatedTent (9 / 25) ω x) ^ 2 ∧
      0 ≤ (weilForm (fun n => ArithmeticFunction.vonMangoldt n)
        (fun g h => zetaPoleTerm g h + archIntegral (dipKern R (-6) 2) g h)
        2
        (fun x => (modulatedTent (9 / 25) ω x : ℂ))
        (fun x => (modulatedTent (9 / 25) ω x : ℂ))).re := by
  obtain ⟨ω, hcont, heven, hsupp, hpos, hconc⟩ :=
    exists_even_nonzero_band_concentrated (L := (9 / 25 : ℝ)) (R := R) (η := (1 / 10 : ℝ))
      (by norm_num) hR (by norm_num)
  refine ⟨ω, hpos, ?_⟩
  let f : ℝ → ℝ := modulatedTent (9 / 25) ω
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (-(9 / 25 : ℝ)) (9 / 25))) :=
    hcont.aestronglyMeasurable
  have hf_sq : IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (-(9 / 25 : ℝ)) (9 / 25)) volume :=
    (hcont.pow 2).continuousOn.integrableOn_Icc
  have hint_sq :
      Integrable (fun r : ℝ =>
        ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2) :=
    integrable_norm_poleEval_sq_of_support_Icc f hsupp hf_meas hf_sq
  have hint_k :
      Integrable (fun r : ℝ =>
        dipKern R (-6) 2 r *
          ‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖ ^ 2) := by
    have hmeas_k : AEStronglyMeasurable (dipKern R (-6) 2) volume :=
      (measurable_const.ite measurableSet_Icc measurable_const).aestronglyMeasurable
    refine (hint_sq.const_mul 6).mono' (hmeas_k.mul hint_sq.aestronglyMeasurable) ?_
    filter_upwards with r
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (‖poleEval (fun x => (f x : ℂ)) (-(r : ℂ) * Complex.I)‖))]
    have hk_le : |dipKern R (-6) 2 r| ≤ 6 := by
      unfold dipKern
      split_ifs <;> norm_num
    exact mul_le_mul_of_nonneg_right hk_le (sq_nonneg _)
  have harch_int :
      ((2 : ℝ) - ((2 : ℝ) - (-6 : ℝ)) * (1 / 10 : ℝ)) *
          ∫ x in Set.Icc (-(9 / 25 : ℝ)) (9 / 25), (f x) ^ 2 ≤
        (archIntegral (dipKern R (-6) 2) (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re :=
    archIntegral_re_ge_of_band_concentration (dipKern R (-6) 2) (by norm_num)
      (fun r hr => by simp [dipKern, hr])
      (fun r hr => by simp [dipKern, hr])
      f hsupp hf_meas hf_sq hint_k hconc
  have hpole : 0 ≤ (zetaPoleTerm (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re :=
    zetaPoleTerm_re_nonneg_of_even (fun x => (f x : ℂ)) (fun u => by simp [f, heven u])
  have harch_total :
      constSchurBound (fun n => ArithmeticFunction.vonMangoldt n) 2 (9 / 25) *
          ∫ x in Set.Icc (-(9 / 25 : ℝ)) (9 / 25), (f x) ^ 2 ≤
        (zetaPoleTerm (fun x => (f x : ℂ)) (fun x => (f x : ℂ)) +
          archIntegral (dipKern R (-6) 2) (fun x => (f x : ℂ)) (fun x => (f x : ℂ))).re := by
    rw [Complex.add_re]
    have hdom :
        constSchurBound (fun n => ArithmeticFunction.vonMangoldt n) 2 (9 / 25) ≤
          (2 : ℝ) - ((2 : ℝ) - (-6 : ℝ)) * (1 / 10 : ℝ) :=
      prime_active_band_concentration_concrete_bound
    have hmul := mul_le_mul_of_nonneg_right hdom hpos.le
    linarith
  exact weilForm_re_nonneg_of_arch_ge_constSchur
    (fun n => ArithmeticFunction.vonMangoldt n)
    (fun n => ArithmeticFunction.vonMangoldt_nonneg)
    (fun g h => zetaPoleTerm g h + archIntegral (dipKern R (-6) 2) g h)
    2 (9 / 25) f hsupp hf_meas hf_sq harch_total

end HighFrequencyWitness

end HilbertPolya
