import HilbertPolya.Analytic.RectResidue
import HilbertPolya.Analytic.TierABridge

/-!
# `HilbertPolya.PrimeEstimate.ThetaODE`

Local factorization of `xiEntire` and Hurwitz/circle-integral nonvanishing from locally uniform holomorphic approximants (the Lean formalization's route for `(P) → RH`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex Filter Topology Metric MeasureTheory
open scoped Real

namespace HilbertPolya

/-! ### Part 1: Non-vanishing of `xiEntire` and finite vanishing order everywhere -/

/-- `xiEntire` does not vanish identically in any neighborhood of any point `s₀ : ℂ`. -/
theorem analyticOrderAt_xiEntire_ne_top_all (s₀ : ℂ) :
    analyticOrderAt xiEntire s₀ ≠ ⊤ := by
  intro htop
  have hev : xiEntire =ᶠ[𝓝 s₀] (0 : ℂ → ℂ) := analyticOrderAt_eq_top.mp htop
  have han : AnalyticOnNhd ℂ xiEntire Set.univ :=
    fun z _ => differentiable_xiEntire.analyticAt z
  have heq : Set.EqOn xiEntire 0 Set.univ :=
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ s₀) hev
  have h0 : xiEntire 0 = 0 := heq (Set.mem_univ 0)
  rw [xiEntire_zero] at h0
  exact one_ne_zero h0

/-- Local factorization of `xiEntire` at a zero `s₀`: `xiEntire z = (z - s₀) ^ (k + 1) * g z`
with `g` analytic at `s₀` and `g s₀ ≠ 0`. -/
private theorem xiEntire_local_factor_at_zero {s₀ : ℂ} (h0 : xiEntire s₀ = 0) :
    ∃ (k : ℕ) (g : ℂ → ℂ),
      AnalyticAt ℂ g s₀ ∧ g s₀ ≠ 0 ∧
      ∀ᶠ z in 𝓝 s₀, xiEntire z = (z - s₀) ^ (k + 1) * g z := by
  have ha : AnalyticAt ℂ xiEntire s₀ := differentiable_xiEntire.analyticAt s₀
  have hne : analyticOrderAt xiEntire s₀ ≠ ⊤ := analyticOrderAt_xiEntire_ne_top_all s₀
  obtain ⟨g, hg, hg0, hfg⟩ := ha.analyticOrderAt_ne_top.mp hne
  set m := analyticOrderNatAt xiEntire s₀
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hval := hfg.self_of_nhds
    simp only [hm0, pow_zero, one_smul] at hval
    exact hg0 (hval.symm.trans h0)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  refine ⟨k, g, hg, hg0, ?_⟩
  filter_upwards [hfg] with z hz
  simpa only [hk, smul_eq_mul] using hz

/-! ### Part 2: Nonvanishing from a local continuous logarithmic derivative `U' = P U` -/

/-- If `deriv xiEntire z = P z * xiEntire z` near `s₀` with `P` continuous at `s₀`, then
`xiEntire s₀ ≠ 0`. (Local analytic-order proof of the ODE step `PrimeEstimate (7)`.) -/
theorem xiEntire_ne_zero_of_holomorphic_logDeriv {P : ℂ → ℂ} {s₀ : ℂ}
    (hP : ContinuousAt P s₀)
    (hode : ∀ᶠ z in 𝓝 s₀, deriv xiEntire z = P z * xiEntire z) :
    xiEntire s₀ ≠ 0 := by
  intro h0
  obtain ⟨k, g, hg, hg0, hfg⟩ := xiEntire_local_factor_at_zero h0
  have hU_open : ∃ U ∈ 𝓝 s₀, IsOpen U ∧
      (∀ z ∈ U, xiEntire z = (z - s₀) ^ (k + 1) * g z) ∧
      (∀ z ∈ U, deriv xiEntire z = P z * xiEntire z) ∧
      AnalyticOnNhd ℂ g U := by
    obtain ⟨U₁, hU₁, hU₁_open, hU₁_mem⟩ := _root_.eventually_nhds_iff.mp hfg
    obtain ⟨U₂, hU₂, hU₂_open, hU₂_mem⟩ := _root_.eventually_nhds_iff.mp hode
    obtain ⟨U₃, hU₃, hU₃_open, hU₃_mem⟩ := _root_.eventually_nhds_iff.mp hg.eventually_analyticAt
    refine ⟨U₁ ∩ U₂ ∩ U₃, ?_, (hU₁_open.inter hU₂_open).inter hU₃_open, ?_, ?_, ?_⟩
    · exact Filter.inter_mem
        (Filter.inter_mem (hU₁_open.mem_nhds hU₁_mem) (hU₂_open.mem_nhds hU₂_mem))
        (hU₃_open.mem_nhds hU₃_mem)
    · intro z hz; exact hU₁ z hz.1.1
    · intro z hz; exact hU₂ z hz.1.2
    · intro z hz; exact hU₃ z hz.2
  obtain ⟨U, hU_nhds, hU_open, hfac, hodeU, hg_an⟩ := hU_open
  have heq_punct : ∀ᶠ z in 𝓝[≠] s₀,
      ((k + 1 : ℂ)) * g z = (z - s₀) * (P z * g z - deriv g z) := by
    filter_upwards [nhdsWithin_le_nhds hU_nhds, self_mem_nhdsWithin] with z hzU hzne
    have hsub_ne : z - s₀ ≠ 0 := sub_ne_zero.mpr hzne
    have hpow_ne : (z - s₀) ^ k ≠ 0 := pow_ne_zero k hsub_ne
    have hfac_ev : xiEntire =ᶠ[𝓝 z] fun w => (w - s₀) ^ (k + 1) * g w :=
      Filter.eventually_of_mem (hU_open.mem_nhds hzU) hfac
    have hdg : HasDerivAt g (deriv g z) z := (hg_an z hzU).differentiableAt.hasDerivAt
    have hdp : HasDerivAt (fun w : ℂ => (w - s₀) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * (z - s₀) ^ k) z := by
      simpa [Function.comp_def] using
        (hasDerivAt_pow (k + 1) (z - s₀)).comp z ((hasDerivAt_id z).sub_const s₀)
    have hd_prod : HasDerivAt (fun w : ℂ => (w - s₀) ^ (k + 1) * g w)
        ((((k + 1 : ℕ) : ℂ) * (z - s₀) ^ k) * g z + (z - s₀) ^ (k + 1) * deriv g z) z :=
      hdp.mul hdg
    have hd_xi : deriv xiEntire z =
        (((k + 1 : ℕ) : ℂ) * (z - s₀) ^ k) * g z + (z - s₀) ^ (k + 1) * deriv g z := by
      rw [hfac_ev.deriv_eq, hd_prod.deriv]
    have h1 := hodeU z hzU
    rw [hd_xi, hfac z hzU] at h1
    have h2 : (z - s₀) ^ k * (((k + 1 : ℂ)) * g z) =
        (z - s₀) ^ k * ((z - s₀) * (P z * g z - deriv g z)) := by
      push_cast at h1 ⊢
      have hp : (z - s₀) ^ (k + 1) = (z - s₀) ^ k * (z - s₀) := pow_succ (z - s₀) k
      rw [hp] at h1
      linear_combination h1
    exact mul_left_cancel₀ hpow_ne h2
  have hLHS : Tendsto (fun z : ℂ => ((k + 1 : ℂ)) * g z) (𝓝[≠] s₀) (𝓝 (((k + 1 : ℂ)) * g s₀)) :=
    ((hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul ((k + 1 : ℂ)))
  have hdg_cont : ContinuousAt (deriv g) s₀ := hg.deriv.continuousAt
  have hRHS : Tendsto (fun z : ℂ => (z - s₀) * (P z * g z - deriv g z)) (𝓝[≠] s₀) (𝓝 0) := by
    have h1 : Tendsto (fun z : ℂ => z - s₀) (𝓝[≠] s₀) (𝓝 (s₀ - s₀)) :=
      ((continuousAt_id.sub continuousAt_const).tendsto).mono_left nhdsWithin_le_nhds
    rw [sub_self] at h1
    have h2 : Tendsto (fun z : ℂ => P z * g z - deriv g z) (𝓝[≠] s₀)
        (𝓝 (P s₀ * g s₀ - deriv g s₀)) :=
      ((hP.mul hg.continuousAt).sub hdg_cont).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using h1.mul h2
  have hzero : ((k + 1 : ℂ)) * g s₀ = 0 :=
    tendsto_nhds_unique (hLHS.congr' heq_punct) hRHS
  have hk_ne : ((k + 1 : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  exact hg0 ((mul_eq_zero.mp hzero).resolve_left hk_ne)

/-! ### Part 3: Nonvanishing from Locally Uniform Holomorphic Approximants (`(P) ⇒ RH`) -/

/-- **Nonvanishing Theorem (Circle-Integral / Residue Proof for `(P) ⇒ RH`):**
Let `U : Set ℂ` be open, and let `P : ℕ → ℂ → ℂ` be holomorphic on `U` such that
`xiEntire * P n → deriv xiEntire` uniformly on every compact subset of `U`.
Then `xiEntire s₀ ≠ 0` for every `s₀ ∈ U`. -/
theorem xiEntire_ne_zero_of_locallyUniform_approx {U : Set ℂ} (hU : IsOpen U)
    {P : ℕ → ℂ → ℂ} (hP_diff : ∀ n, DifferentiableOn ℂ (P n) U)
    (hconv : ∀ K ⊆ U, IsCompact K →
      TendstoUniformlyOn (fun n z => xiEntire z * P n z) (deriv xiEntire) atTop K)
    {s₀ : ℂ} (hs₀ : s₀ ∈ U) :
    xiEntire s₀ ≠ 0 := by
  intro h0
  obtain ⟨k, g, hg, hg0, hfg⟩ := xiEntire_local_factor_at_zero h0
  -- Choose an open ball `ball s₀ R` inside `U` on which `xiEntire z = (z - s₀)^(k+1) * g z`,
  -- `g` is analytic, and `g` is nonvanishing; then integrate on the circle of radius `r = R / 2`.
  have hR_ex : ∃ R > 0, ball s₀ R ⊆ U ∧
      (∀ z ∈ ball s₀ R, xiEntire z = (z - s₀) ^ (k + 1) * g z) ∧
      AnalyticOnNhd ℂ g (ball s₀ R) ∧
      (∀ z ∈ ball s₀ R, g z ≠ 0) := by
    have hmem : ∀ᶠ z in 𝓝 s₀, z ∈ U ∧ xiEntire z = (z - s₀) ^ (k + 1) * g z ∧
        AnalyticAt ℂ g z ∧ g z ≠ 0 := by
      filter_upwards [hU.mem_nhds hs₀, hfg, hg.eventually_analyticAt,
        hg.continuousAt.eventually_ne hg0] with z h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    obtain ⟨R, hRpos, hRsub⟩ := Metric.eventually_nhds_iff.mp hmem
    refine ⟨R, hRpos, fun z hz => (hRsub (mem_ball.mp hz)).1,
      fun z hz => (hRsub (mem_ball.mp hz)).2.1,
      fun z hz => (hRsub (mem_ball.mp hz)).2.2.1,
      fun z hz => (hRsub (mem_ball.mp hz)).2.2.2⟩
  obtain ⟨R, hRpos, hRU, hfac, hg_an, hg_ne⟩ := hR_ex
  set r : ℝ := R / 2
  have hr_pos : 0 < r := half_pos hRpos
  have hcb_sub_ball : closedBall s₀ r ⊆ ball s₀ R :=
    closedBall_subset_ball (half_lt_self hRpos)
  have hcb_sub_U : closedBall s₀ r ⊆ U := hcb_sub_ball.trans hRU
  have hsph_sub_cb : sphere s₀ r ⊆ closedBall s₀ r := sphere_subset_closedBall
  have hsph_sub_U : sphere s₀ r ⊆ U := hsph_sub_cb.trans hcb_sub_U
  -- On `sphere s₀ r`, `xiEntire` is nonvanishing and `(xiEntire ·)⁻¹` is bounded.
  have hxi_ne_sph : ∀ z ∈ sphere s₀ r, xiEntire z ≠ 0 := by
    intro z hz
    rw [hfac z (hcb_sub_ball (hsph_sub_cb hz))]
    have hzne : z - s₀ ≠ 0 := by
      intro hsub
      have hd : dist z s₀ = 0 := by rw [dist_eq_norm, hsub, norm_zero]
      have hsr : dist z s₀ = r := mem_sphere.mp hz
      linarith
    exact mul_ne_zero (pow_ne_zero (k + 1) hzne) (hg_ne z (hcb_sub_ball (hsph_sub_cb hz)))
  have hinv_cont : ContinuousOn (fun z : ℂ => (xiEntire z)⁻¹) (sphere s₀ r) :=
    differentiable_xiEntire.continuous.continuousOn.inv₀ hxi_ne_sph
  obtain ⟨M, hM_bound⟩ := (isCompact_sphere s₀ r).exists_bound_of_continuousOn hinv_cont
  have hM_nonneg : 0 ≤ M := by
    have hz : circleMap s₀ r 0 ∈ sphere s₀ r := circleMap_mem_sphere s₀ hr_pos.le 0
    exact (norm_nonneg _).trans (hM_bound _ hz)
  -- Uniform convergence of `P n → deriv xiEntire / xiEntire` on `sphere s₀ r`.
  have hconv_sph : TendstoUniformlyOn (fun n z => xiEntire z * P n z) (deriv xiEntire)
      atTop (sphere s₀ r) := hconv (sphere s₀ r) hsph_sub_U (isCompact_sphere s₀ r)
  have hP_unif : TendstoUniformlyOn P (fun z => deriv xiEntire z / xiEntire z)
      atTop (sphere s₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff] at hconv_sph ⊢
    intro ε hε
    have hM1 : 0 < M + 1 := by linarith
    filter_upwards [hconv_sph (ε / (M + 1)) (div_pos hε hM1)] with n hn z hz
    have hxi_ne : xiEntire z ≠ 0 := hxi_ne_sph z hz
    have hdist_eq : dist (deriv xiEntire z / xiEntire z) (P n z) =
        ‖(xiEntire z)⁻¹‖ * dist (deriv xiEntire z) (xiEntire z * P n z) := by
      rw [dist_eq_norm, dist_eq_norm, ← norm_mul]
      congr 1
      field_simp [hxi_ne]
    rw [hdist_eq]
    have hle1 : ‖(xiEntire z)⁻¹‖ ≤ M := hM_bound z hz
    have hlt2 : dist (deriv xiEntire z) (xiEntire z * P n z) < ε / (M + 1) := hn z hz
    calc ‖(xiEntire z)⁻¹‖ * dist (deriv xiEntire z) (xiEntire z * P n z)
        ≤ M * (ε / (M + 1)) := by
          exact mul_le_mul hle1 hlt2.le dist_nonneg hM_nonneg
      _ < (M + 1) * (ε / (M + 1)) := by
          exact mul_lt_mul_of_pos_right (by linarith) (div_pos hε hM1)
      _ = ε := mul_div_cancel₀ ε hM1.ne'
  -- Step A: Circle integrals of `P n` vanish by Cauchy–Goursat, hence the limit integral is 0.
  have hP_cont : ∀ᶠ n in (atTop : Filter ℕ), ContinuousOn (P n) (sphere s₀ r) :=
    Filter.Eventually.of_forall fun n => (hP_diff n).continuousOn.mono hsph_sub_U
  have htend_int : Tendsto (fun n => ∮ z in C(s₀, r), P n z) atTop
      (𝓝 (∮ z in C(s₀, r), deriv xiEntire z / xiEntire z)) :=
    hP_unif.tendsto_circleIntegral_of_continuousOn hr_pos.le hP_cont
  have hPn_zero : ∀ n, (∮ z in C(s₀, r), P n z) = 0 := fun n => by
    have hdc : DiffContOnCl ℂ (P n) (ball s₀ r) :=
      ⟨(hP_diff n).mono (ball_subset_closedBall.trans hcb_sub_U),
        (hP_diff n).continuousOn.mono (closure_ball_subset_closedBall.trans hcb_sub_U)⟩
    exact hdc.circleIntegral_eq_zero hr_pos.le
  have hint_zero : (∮ z in C(s₀, r), deriv xiEntire z / xiEntire z) = 0 := by
    have hconst : Tendsto (fun n : ℕ => ∮ z in C(s₀, r), P n z) atTop (𝓝 0) := by
      simp_rw [hPn_zero]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique htend_int hconst
  -- Step B: Compute the exact residue integral `(2 * π * I) * (k + 1) ≠ 0`.
  have hlog_eq : Set.EqOn (fun z => deriv xiEntire z / xiEntire z)
      (fun z => (z - s₀)⁻¹ • ((k + 1 : ℂ)) + deriv g z / g z) (sphere s₀ r) := by
    intro z hz
    have hz_ball : z ∈ ball s₀ R := hcb_sub_ball (hsph_sub_cb hz)
    have hzne : z - s₀ ≠ 0 := by
      intro hsub
      have hd : dist z s₀ = 0 := by rw [dist_eq_norm, hsub, norm_zero]
      have hsr : dist z s₀ = r := mem_sphere.mp hz
      linarith
    have hgz_ne : g z ≠ 0 := hg_ne z hz_ball
    have hfac_ev : xiEntire =ᶠ[𝓝 z] fun w => (w - s₀) ^ (k + 1) * g w :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz_ball) hfac
    have hdg : HasDerivAt g (deriv g z) z := (hg_an z hz_ball).differentiableAt.hasDerivAt
    have hdp : HasDerivAt (fun w : ℂ => (w - s₀) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * (z - s₀) ^ k) z := by
      simpa [Function.comp_def] using
        (hasDerivAt_pow (k + 1) (z - s₀)).comp z ((hasDerivAt_id z).sub_const s₀)
    have hd_prod : HasDerivAt (fun w : ℂ => (w - s₀) ^ (k + 1) * g w)
        ((((k + 1 : ℕ) : ℂ) * (z - s₀) ^ k) * g z + (z - s₀) ^ (k + 1) * deriv g z) z :=
      hdp.mul hdg
    have hd_xi : deriv xiEntire z =
        (((k + 1 : ℕ) : ℂ) * (z - s₀) ^ k) * g z + (z - s₀) ^ (k + 1) * deriv g z := by
      rw [hfac_ev.deriv_eq, hd_prod.deriv]
    dsimp only
    rw [hd_xi, hfac z hz_ball]
    simp only [smul_eq_mul]
    have hpow_ne : (z - s₀) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hzne
    have hp : (z - s₀) ^ (k + 1) = (z - s₀) ^ k * (z - s₀) := pow_succ (z - s₀) k
    push_cast
    field_simp [hpow_ne, hzne, hgz_ne]
    rw [hp]
    ring
  have hint_g_diff : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball s₀ R) :=
    (hg_an.deriv.differentiableOn).div hg_an.differentiableOn hg_ne
  have hint_g_zero : (∮ z in C(s₀, r), deriv g z / g z) = 0 := by
    have hdc : DiffContOnCl ℂ (fun z => deriv g z / g z) (ball s₀ r) :=
      ⟨hint_g_diff.mono (ball_subset_closedBall.trans hcb_sub_ball),
        hint_g_diff.continuousOn.mono (closure_ball_subset_closedBall.trans hcb_sub_ball)⟩
    exact hdc.circleIntegral_eq_zero hr_pos.le
  have hint_pole : (∮ z in C(s₀, r), (z - s₀)⁻¹ • ((k + 1 : ℂ))) =
      (2 * π * I : ℂ) * ((k + 1 : ℂ)) := by
    have hdc : DiffContOnCl ℂ (fun _ : ℂ => ((k + 1 : ℂ))) (ball s₀ r) :=
      ⟨differentiableOn_const _, continuousOn_const⟩
    simpa only [smul_eq_mul] using hdc.circleIntegral_sub_inv_smul (mem_ball_self hr_pos)
  have hint_pole_int : CircleIntegrable (fun z : ℂ => (z - s₀)⁻¹ • ((k + 1 : ℂ))) s₀ r := by
    simp only [smul_eq_mul]
    refine ContinuousOn.circleIntegrable hr_pos.le ?_
    refine ContinuousOn.mul ?_ continuousOn_const
    refine (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => ?_
    intro hsub
    dsimp at hsub
    have hd : dist z s₀ = 0 := by rw [dist_eq_norm, hsub, norm_zero]
    have hsr : dist z s₀ = r := mem_sphere.mp hz
    linarith
  have hint_g_int : CircleIntegrable (fun z : ℂ => deriv g z / g z) s₀ r :=
    (hint_g_diff.continuousOn.mono (hsph_sub_cb.trans hcb_sub_ball)).circleIntegrable hr_pos.le
  have hint_val : (∮ z in C(s₀, r), deriv xiEntire z / xiEntire z) =
      (2 * π * I : ℂ) * ((k + 1 : ℂ)) := by
    rw [circleIntegral.integral_congr hr_pos.le hlog_eq,
      circleIntegral.integral_add hint_pole_int hint_g_int, hint_pole, hint_g_zero, add_zero]
  rw [hint_zero] at hint_val
  have hne_res : (2 * π * I : ℂ) * ((k + 1 : ℂ)) ≠ 0 := by
    refine mul_ne_zero ?_ (by exact_mod_cast Nat.succ_ne_zero k)
    refine mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact hne_res hint_val.symm

/-! ### Part 4: Right-Half-Plane Nonvanishing → RH → `HilbertPolya.Analytic.TierABridge` -/

/-- Nonvanishing of `xiEntire` on `{s : ℂ | 1/2 < s.re}` implies Mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_of_xiEntire_ne_zero_right
    (hne : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → xiEntire s ≠ 0) :
    RiemannHypothesis := by
  intro s hζ htriv _
  -- Show `IsNontrivialZero s`, hence `xiEntire s = 0`.
  have hnt : IsNontrivialZero s := by
    have hs_lt : s.re < 1 := by
      by_contra h
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hζ
    have hs_ne0 : s ≠ 0 := by
      intro h0; rw [h0, riemannZeta_zero] at hζ; norm_num at hζ
    have hs_pos : 0 < s.re := by
      by_contra hle
      have hre : 1 ≤ (1 - s).re := by simp; linarith [not_lt.mp hle]
      have h1s_ne0 : (1 : ℂ) - s ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      have hζ1 : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hre
      rw [riemannZeta_def_of_ne_zero h1s_ne0] at hζ1
      have hΛ1 : completedRiemannZeta (1 - s) ≠ 0 :=
        left_ne_zero_of_mul (by simpa [div_eq_mul_inv] using hζ1)
      have hΛ : completedRiemannZeta s ≠ 0 := by rwa [completedRiemannZeta_one_sub] at hΛ1
      rw [riemannZeta_def_of_ne_zero hs_ne0] at hζ
      have hΓℝ : s.Gammaℝ = 0 := (div_eq_zero_iff.mp hζ).resolve_left hΛ
      rw [Complex.Gammaℝ_def] at hΓℝ
      have hpi : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]
        intro h; exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp h.1)
      have hΓ : Complex.Gamma (s / 2) = 0 := (mul_eq_zero.mp hΓℝ).resolve_left hpi
      rcases (Complex.Gamma_eq_zero_iff (s / 2)).mp hΓ with ⟨m, hm⟩
      have hsm : s = -2 * (m : ℂ) := by
        have := congrArg (fun z : ℂ => 2 * z) hm
        ring_nf at this ⊢; simpa using this
      cases m with
      | zero => simp at hsm; exact hs_ne0 hsm
      | succ n => exact htriv ⟨n, by push_cast at hsm ⊢; exact hsm⟩
    exact ⟨hζ, hs_pos, hs_lt⟩
  have hξ0 : xiEntire s = 0 := xiEntire_eq_zero_iff.mpr hnt
  have hle : s.re ≤ 1 / 2 := by
    by_contra hgt
    exact hne s (not_le.mp hgt) hξ0
  have hge : 1 / 2 ≤ s.re := by
    by_contra hlt
    have hre1 : (1 / 2 : ℝ) < (1 - s).re := by simp; linarith [not_le.mp hlt]
    have hξ1 : xiEntire (1 - s) = 0 := by rw [xiEntire_one_sub, hξ0]
    exact hne (1 - s) hre1 hξ1
  linarith

/-- **Holomorphic Approximation → Full Joint Hilbert–Pólya Realization (`HilbertPolya.Analytic.TierABridge`):**
Given any sequence `P : ℕ → ℂ → ℂ` holomorphic on `{s | 1/2 < s.re}` with
`xiEntire * P n → deriv xiEntire` uniformly on compact subsets of `{s | 1/2 < s.re}`,
the 100% `#hp_natural`-strict prime-side pair `(weilCDResolvent, weilCDHamiltonian)` satisfies
`IsHilbertPolyaCompact`, `IsHilbertPolyaUnboundedStrip`, the exact resolvent identity
`(H² + 1/4) ∘ K = I`, and classical `C_c^2(ℝ)` Weil positivity. -/
theorem tierA_realization_of_primeEstimate_approx
    {P : ℕ → ℂ → ℂ}
    (hP_diff : ∀ n, DifferentiableOn ℂ (P n) {s : ℂ | (1 / 2 : ℝ) < s.re})
    (hconv : ∀ K ⊆ {s : ℂ | (1 / 2 : ℝ) < s.re}, IsCompact K →
      TendstoUniformlyOn (fun n z => xiEntire z * P n z) (deriv xiEntire) atTop K) :
    IsHilbertPolyaCompact weilCDResolvent ∧
    IsHilbertPolyaUnboundedStrip weilCDHamiltonian ∧
    (∀ x : CDHilbert weilFormZetaFull,
      weilCDHamiltonian
        ⟨weilCDHamiltonian ⟨weilCDResolvent x, cdResolvent_mem_cdHamiltonianDomain _ x⟩,
          cdHamiltonian_cdResolvent_mem_cdHamiltonianDomain _ x⟩ +
        ((1 / 4 : ℝ) : ℂ) • weilCDResolvent x = x) ∧
    (∀ f : ℝ → ℂ, IsCc2Test f → 0 ≤ (weilFormZetaFull f).re) := by
  have hU : IsOpen {s : ℂ | (1 / 2 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hRH : RiemannHypothesis :=
    riemannHypothesis_of_xiEntire_ne_zero_right fun s hs =>
      xiEntire_ne_zero_of_locallyUniform_approx hU hP_diff hconv hs
  exact tierA_joint_hilbertPolya_realization_of_rh hRH

/-- **Direct Discharge of `Challenge.lean:74–76` from the Holomorphic Approximation Hypothesis:**
Witnesses `K := weilCDResolvent` (`#hp_natural`-strict). -/
theorem exists_natural_hilbertPolyaCompact_of_primeEstimate_approx
    {P : ℕ → ℂ → ℂ}
    (hP_diff : ∀ n, DifferentiableOn ℂ (P n) {s : ℂ | (1 / 2 : ℝ) < s.re})
    (hconv : ∀ K ⊆ {s : ℂ | (1 / 2 : ℝ) < s.re}, IsCompact K →
      TendstoUniformlyOn (fun n z => xiEntire z * P n z) (deriv xiEntire) atTop K) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (K : E →L[ℂ] E), IsHilbertPolyaCompact K :=
  ⟨CDHilbert weilFormZetaFull, inferInstance, inferInstance, inferInstance,
    weilCDResolvent, (tierA_realization_of_primeEstimate_approx hP_diff hconv).1⟩

end HilbertPolya
