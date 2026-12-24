-- Verified locally on Lean v4.36.0 / Mathlib fc4f59e5 (zero sorries)
/-
ζ-free Compact Form-Resolvent Infrastructure (`HilbertPolya/Analytic/FormResolvent.lean`).

Implements the Hilbert-space form resolvent `K = J ∘L J†` for a bounded dense-range
embedding `J : V →L[ℂ] H` (the quadratic-form factorization of `(H^2 + 1/4)⁻¹` on the
Friedrichs form domain `V ↪ H`), together with:
- Self-adjointness (`formResolvent_isSelfAdjoint`),
- Positivity (`formResolvent_isPositive`),
- Injectivity from dense range (`formResolvent_ker_eq_bot`),
- Compactness equivalence `IsCompactOperator (formResolvent J) ↔ IsCompactOperator J`
  (`formResolvent_isCompactOperator_iff`, via the Hilbert Schauder helper
  `isCompactOperator_of_adjoint`),
- Galerkin finite-dimensional truncations `galerkinResolvent J Π` and operator-norm
  convergence `galerkin_norm_tendsto` (plus `Submodule.starProjection` specialization),
- Algebraic Jordan-block obstruction elimination (`jordan_positivity`).

Strictly ζ-free: zero imports or dependencies on `LSeries`, `RiemannZeta`, or zeta zeros.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# `HilbertPolya.Analytic.FormResolvent`

Sesquilinear form resolvent and Hilbert-space operator helper lemmas.
-/

namespace HilbertPolya

open scoped InnerProductSpace

section FormResolvent

/-- The compact form resolvent `K = J ∘L J† : H →L[ℂ] H` associated with a continuous
linear map `J : V →L[ℂ] H` between complex Hilbert spaces. -/
noncomputable def formResolvent {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : V →L[ℂ] H) : H →L[ℂ] H :=
  J.comp (ContinuousLinearMap.adjoint J)

/-- `formResolvent J` is always self-adjoint (`(J ∘L J†)† = J ∘L J†`). -/
theorem formResolvent_isSelfAdjoint {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (J : V →L[ℂ] H) :
    IsSelfAdjoint (formResolvent J) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, formResolvent,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

/-- `formResolvent J` is positive: `⟪(J ∘L J†) x, x⟫_ℂ = ‖J† x‖^2 ≥ 0` for all `x : H`. -/
theorem formResolvent_isPositive {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (J : V →L[ℂ] H) :
    (formResolvent J).IsPositive := by
  -- Verified via `ContinuousLinearMap.isPositive_iff'` + `adjoint_inner_right`
  -- (equivalently `ContinuousLinearMap.isPositive_one.conj_adjoint J`).
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨formResolvent_isSelfAdjoint J, fun x => ?_⟩
  rw [formResolvent, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
    Complex.le_def]
  exact ⟨by simpa using inner_self_nonneg (𝕜 := ℂ) (x := ContinuousLinearMap.adjoint J x),
    (inner_self_im (𝕜 := ℂ) (x := ContinuousLinearMap.adjoint J x)).symm⟩

/-- If `J : V →L[ℂ] H` has dense range, then `formResolvent J` has trivial kernel. -/
theorem formResolvent_ker_eq_bot {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (J : V →L[ℂ] H)
    (hdense : DenseRange J) :
    LinearMap.ker ((formResolvent J) : H →ₗ[ℂ] H) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have hadj : ContinuousLinearMap.adjoint J x = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff]
    have hinner :
        ⟪ContinuousLinearMap.adjoint J x, ContinuousLinearMap.adjoint J x⟫_ℂ = 0 := by
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ⟪formResolvent J x, x⟫_ℂ = 0
      have hx' : formResolvent J x = 0 := hx
      rw [hx', inner_zero_left]
    have hre := congrArg Complex.re hinner
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using hre
  have hzero : ∀ v : V, ⟪J v, x⟫_ℂ = 0 := by
    intro v
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj, inner_zero_right]
  have hcont : Continuous (fun y : H => ⟪y, x⟫_ℂ) :=
    continuous_inner.comp (continuous_id.prodMk continuous_const)
  have hfun : (fun y : H => ⟪y, x⟫_ℂ) = fun _ : H => (0 : ℂ) :=
    hdense.equalizer hcont continuous_const (funext hzero)
  have hself : ⟪x, x⟫_ℂ = 0 := congrFun hfun x
  exact inner_self_eq_zero.mp hself

/-- Elementary Hilbert-space compactness helper: if `T† ∘L T` is a compact operator,
then `T` is compact. Uses `‖T (x - y)‖^2 = (⟪(T† ∘L T) (x - y), x - y⟫_ℂ).re ≤ 2 ‖(T† ∘L T)(x - y)‖`
on the unit closed ball to transfer finite nets from `(T† ∘L T) '' closedBall 0 1`
to `T '' closedBall 0 1`. -/
private theorem isCompactOperator_of_adjoint_comp {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (T : E →L[ℂ] F)
    (hT : IsCompactOperator ((ContinuousLinearMap.adjoint T).comp T)) :
    IsCompactOperator T := by
  let S : E →L[ℂ] E := (ContinuousLinearMap.adjoint T).comp T
  suffices hTB : TotallyBounded (T '' Metric.closedBall (0 : E) 1) by
    change IsCompactOperator (T : E →ₗ[ℂ] F)
    rw [isCompactOperator_iff_isCompact_closure_image_closedBall (T : E →ₗ[ℂ] F) zero_lt_one]
    exact hTB.closure.isCompact_of_isClosed isClosed_closure
  have hTB_S : TotallyBounded (S '' Metric.closedBall (0 : E) 1) :=
    ((hT.isCompact_closure_image_closedBall (f := (S : E →ₗ[ℂ] E)) 1).totallyBounded).subset
      subset_closure
  rw [Metric.totallyBounded_iff]
  intro ε hε
  rcases Metric.finite_approx_of_totallyBounded hTB_S (ε ^ 2 / 2) (by positivity) with
    ⟨t, ht_sub, ht_fin, ht_cov⟩
  have : Finite t := ht_fin.to_subtype
  refine ⟨Set.range (fun y : t => T (Classical.choose (ht_sub y.2))), Set.finite_range _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hSx : S x ∈ ⋃ y ∈ t, Metric.ball y (ε ^ 2 / 2) := ht_cov ⟨x, hx, rfl⟩
  rw [Set.mem_iUnion₂] at hSx
  rcases hSx with ⟨y, hy, hdist⟩
  rw [Set.mem_iUnion₂]
  let x₀ : E := Classical.choose (ht_sub hy)
  have hx₀_mem : x₀ ∈ Metric.closedBall (0 : E) 1 := (Classical.choose_spec (ht_sub hy)).1
  have hx₀_eq : S x₀ = y := (Classical.choose_spec (ht_sub hy)).2
  refine ⟨T x₀, ⟨⟨y, hy⟩, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
  have hSdist : ‖S (x - x₀)‖ < ε ^ 2 / 2 := by
    rw [map_sub, hx₀_eq, ← dist_eq_norm]
    exact Metric.mem_ball.mp hdist
  have hnorm_diff : ‖x - x₀‖ ≤ 2 := by
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have hx₀1 : ‖x₀‖ ≤ 1 := mem_closedBall_zero_iff.mp hx₀_mem
    linarith [norm_sub_le x x₀]
  have hsq : ‖T (x - x₀)‖ ^ 2 = (⟪S (x - x₀), x - x₀⟫_ℂ).re := by
    have h1 : (‖T (x - x₀)‖ : ℂ) ^ 2 = ⟪T (x - x₀), T (x - x₀)⟫_ℂ := by
      simp
    have h2 : ⟪T (x - x₀), T (x - x₀)⟫_ℂ = ⟪S (x - x₀), x - x₀⟫_ℂ := by
      change ⟪T (x - x₀), T (x - x₀)⟫_ℂ =
        ⟪ContinuousLinearMap.adjoint T (T (x - x₀)), x - x₀⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_left]
    have h3 := congrArg Complex.re (h1.trans h2)
    simpa [← Complex.ofReal_pow] using h3
  have hbound : ‖T (x - x₀)‖ ^ 2 < ε ^ 2 := by
    have hre : (⟪S (x - x₀), x - x₀⟫_ℂ).re ≤ ‖S (x - x₀)‖ * ‖x - x₀‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hmul : ‖S (x - x₀)‖ * ‖x - x₀‖ ≤ ‖S (x - x₀)‖ * 2 :=
      mul_le_mul_of_nonneg_left hnorm_diff (norm_nonneg _)
    nlinarith
  nlinarith [norm_nonneg (T (x - x₀))]

/-- Hilbert-space Schauder helper: if `J† : H →L[ℂ] V` is compact, then `J : V →L[ℂ] H`
is compact. -/
theorem isCompactOperator_of_adjoint {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {J : V →L[ℂ] H}
    (hadj : IsCompactOperator (ContinuousLinearMap.adjoint J)) :
    IsCompactOperator J :=
  isCompactOperator_of_adjoint_comp J (hadj.comp_clm J)

/-- Compactness of `formResolvent J` is equivalent to compactness of the embedding `J`. -/
theorem formResolvent_isCompactOperator_iff {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (J : V →L[ℂ] H) :
    IsCompactOperator (formResolvent J) ↔ IsCompactOperator J := by
  constructor
  · intro hK
    have hadj : IsCompactOperator (ContinuousLinearMap.adjoint J) := by
      apply isCompactOperator_of_adjoint_comp (ContinuousLinearMap.adjoint J)
      rwa [ContinuousLinearMap.adjoint_adjoint]
    exact isCompactOperator_of_adjoint hadj
  · intro hJ
    exact hJ.comp_clm (ContinuousLinearMap.adjoint J)

end FormResolvent

section Galerkin

/-- Finite-rank / subspace Galerkin approximation `K_P = J ∘L P ∘L J† : H →L[ℂ] H`
associated with a continuous projection or approximation operator `P : V →L[ℂ] V`. -/
noncomputable def galerkinResolvent {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : V →L[ℂ] H) (P : V →L[ℂ] V) : H →L[ℂ] H :=
  J.comp (P.comp (ContinuousLinearMap.adjoint J))

/-- Strong convergence of uniformly bounded operators `P n → I` on `V`, combined with
compactness of `J : V →L[ℂ] H`, upgrades to operator-norm convergence `‖K - K_n‖ → 0`
for `galerkinResolvent J (P n)` (finite-subcover compactness on `J† '' ball 0 1`). -/
theorem galerkin_norm_tendsto {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : V →L[ℂ] H) (hJ : IsCompactOperator J)
    (P : ℕ → V →L[ℂ] V)
    (hbound : ∃ C : ℝ, ∀ n : ℕ, ‖P n‖ ≤ C)
    (hstrong : ∀ v : V, Filter.Tendsto (fun n => P n v) Filter.atTop (nhds v)) :
    Filter.Tendsto
      (fun n => ‖formResolvent J - galerkinResolvent J (P n)‖)
      Filter.atTop (nhds 0) := by
  have hadj : IsCompactOperator (ContinuousLinearMap.adjoint J) :=
    isCompactOperator_of_adjoint (by rwa [ContinuousLinearMap.adjoint_adjoint])
  have hTB_adj : TotallyBounded
      ((ContinuousLinearMap.adjoint J) '' Metric.closedBall (0 : H) 1) :=
    ((hadj.isCompact_closure_image_closedBall
      (f := ((ContinuousLinearMap.adjoint J) : H →ₗ[ℂ] V)) 1).totallyBounded).subset
      subset_closure
  rcases hbound with ⟨C, hC⟩
  let K₁ : ℝ := ‖J‖ + 1
  let K₂ : ℝ := max C 0 + 1
  have hK₁_pos : 0 < K₁ := by positivity
  have hK₂_pos : 0 < K₂ := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (4 * K₁ * K₂)
  have hδ : 0 < δ := by positivity
  rcases Metric.totallyBounded_iff.mp hTB_adj δ hδ with ⟨t, ht_fin, ht_cov⟩
  have hN_each : ∀ w : V, ∃ N : ℕ, ∀ n ≥ N, ‖w - P n w‖ < ε / (4 * K₁) := by
    intro w
    rcases Metric.tendsto_atTop.mp (hstrong w) (ε / (4 * K₁)) (by positivity) with ⟨N, hN⟩
    exact ⟨N, fun n hn => by simpa [dist_eq_norm, norm_sub_rev] using hN n hn⟩
  choose N_of hN_of using hN_each
  let N : ℕ := ht_fin.toFinset.sup N_of
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hop : ‖formResolvent J - galerkinResolvent J (P n)‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : H := ((‖x‖ : ℂ)⁻¹) • x
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, hnx.ne']
      have hu_mem : u ∈ Metric.closedBall (0 : H) 1 := by
        rw [mem_closedBall_zero_iff, hu_norm]
      have hx_eq : x = (‖x‖ : ℂ) • u := by
        simp [u, smul_smul, Complex.ofReal_eq_zero.not.mpr hnx.ne']
      have hscale : ‖(formResolvent J - galerkinResolvent J (P n)) x‖ =
          ‖x‖ * ‖(formResolvent J - galerkinResolvent J (P n)) u‖ := by
        conv_lhs => rw [hx_eq]
        rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hnx.le]
      have hunit : ‖(formResolvent J - galerkinResolvent J (P n)) u‖ ≤ ε / 2 := by
        have hJu : ContinuousLinearMap.adjoint J u ∈ ⋃ w ∈ t, Metric.ball w δ :=
          ht_cov ⟨u, hu_mem, rfl⟩
        rw [Set.mem_iUnion₂] at hJu
        rcases hJu with ⟨w, hw, hdist⟩
        have hw_dist : ‖ContinuousLinearMap.adjoint J u - w‖ < δ := by
          simpa [Metric.mem_ball, dist_eq_norm] using hdist
        have hn_w : N_of w ≤ n :=
          le_trans (Finset.le_sup (f := N_of) (ht_fin.mem_toFinset.mpr hw)) hn
        have hw_P : ‖w - P n w‖ < ε / (4 * K₁) := hN_of w n hn_w
        let v : V := ContinuousLinearMap.adjoint J u
        have hdiff_eq : (formResolvent J - galerkinResolvent J (P n)) u =
            J (v - P n v) := by
          simp [formResolvent, galerkinResolvent, v, map_sub]
        have hv_split : v - P n v = (v - w) - P n (v - w) + (w - P n w) := by
          rw [map_sub]
          abel
        have hv_bound : ‖v - P n v‖ ≤ K₂ * ‖v - w‖ + ‖w - P n w‖ := by
          rw [hv_split]
          have h1 : ‖(v - w) - P n (v - w) + (w - P n w)‖ ≤
              ‖(v - w) - P n (v - w)‖ + ‖w - P n w‖ := norm_add_le _ _
          have h2 : ‖(v - w) - P n (v - w)‖ ≤ ‖v - w‖ + ‖P n (v - w)‖ := norm_sub_le _ _
          have h3 : ‖P n (v - w)‖ ≤ ‖P n‖ * ‖v - w‖ := (P n).le_opNorm _
          have hPn : ‖P n‖ ≤ max C 0 := le_trans (hC n) (le_max_left C 0)
          have h4 : ‖v - w‖ + ‖P n‖ * ‖v - w‖ ≤ K₂ * ‖v - w‖ := by
            have : 1 + ‖P n‖ ≤ K₂ := by dsimp [K₂]; linarith
            nlinarith [norm_nonneg (v - w)]
          linarith
        have hJ_bound : ‖J (v - P n v)‖ ≤ K₁ * ‖v - P n v‖ := by
          calc ‖J (v - P n v)‖ ≤ ‖J‖ * ‖v - P n v‖ := J.le_opNorm _
            _ ≤ K₁ * ‖v - P n v‖ := by
              have : ‖J‖ ≤ K₁ := by dsimp [K₁]; linarith
              exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
        rw [hdiff_eq]
        have hstep : K₁ * (K₂ * ‖v - w‖ + ‖w - P n w‖) ≤
            K₁ * (K₂ * δ + ε / (4 * K₁)) := by
          gcongr
        have hcal : K₁ * (K₂ * δ + ε / (4 * K₁)) = ε / 2 := by
          dsimp [δ]
          field_simp
          ring
        calc ‖J (v - P n v)‖ ≤ K₁ * ‖v - P n v‖ := hJ_bound
          _ ≤ K₁ * (K₂ * ‖v - w‖ + ‖w - P n w‖) :=
            mul_le_mul_of_nonneg_left hv_bound hK₁_pos.le
          _ ≤ K₁ * (K₂ * δ + ε / (4 * K₁)) := hstep
          _ = ε / 2 := hcal
      rw [hscale]
      nlinarith
  linarith

/-- Specialization of `galerkin_norm_tendsto` to orthogonal projections `Submodule.starProjection`
onto a nested/exhausting sequence of closed subspaces `V_N : ℕ → Submodule ℂ V`. -/
theorem galerkin_starProjection_norm_tendsto {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : V →L[ℂ] H) (hJ : IsCompactOperator J)
    (V_N : ℕ → Submodule ℂ V) [∀ n : ℕ, (V_N n).HasOrthogonalProjection]
    (hstrong : ∀ v : V, Filter.Tendsto (fun n => (V_N n).starProjection v) Filter.atTop (nhds v)) :
    Filter.Tendsto
      (fun n => ‖formResolvent J - galerkinResolvent J (V_N n).starProjection‖)
      Filter.atTop (nhds 0) := by
  refine galerkin_norm_tendsto J hJ (fun n => (V_N n).starProjection) ⟨1, ?_⟩ hstrong
  intro n
  exact Submodule.starProjection_norm_le (V_N n)

end Galerkin

section JordanPositivity

/-- Algebraic Jordan-block obstruction lemma: if `T` is symmetric with respect to a
sesquilinear form `B : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ` and `v₁ = T v₂ - γ v₂` is an eigenvector of `T`
with real eigenvalue `γ : ℝ`, then `B v₁ v₁ = 0`. In particular, a positive-definite form
`B` (`v₁ ≠ 0 → B v₁ v₁ ≠ 0`) forbids nontrivial Jordan blocks for real eigenvalues. -/
theorem jordan_positivity {E : Type*} [AddCommGroup E] [Module ℂ E]
    (B : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (T : E →ₗ[ℂ] E)
    (hT : ∀ x y : E, B (T x) y = B x (T y))
    (γ : ℝ) (v₁ v₂ : E) (hv₁ : v₁ = T v₂ - (γ : ℂ) • v₂)
    (heig : T v₁ = (γ : ℂ) • v₁) : B v₁ v₁ = 0 := by
  nth_rw 1 [hv₁]
  rw [map_sub, LinearMap.sub_apply, hT, heig, map_smulₛₗ, Complex.conj_ofReal,
    LinearMap.map_smul, LinearMap.smul_apply, sub_self]

end JordanPositivity

end HilbertPolya
