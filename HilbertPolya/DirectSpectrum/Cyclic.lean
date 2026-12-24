/-
An elementary polynomial filter on lp and a Bessel bound on all edges.
No spacing lower bound or uniform separation of levels is needed.
-/
import HilbertPolya.DirectSpectrum.Chain
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# `HilbertPolya.DirectSpectrum.Cyclic`

Cyclicity of the seed vector `v_0` for `T^2` and completeness of the even and odd orthonormal bases.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Filter
open scoped Topology InnerProductSpace ComplexConjugate Classical

namespace HilbertPolya.DirectSpectrum

noncomputable abbrev SeqSpace (I : Type) := lp (fun _ : I => ℂ) 2

variable {I : Type}

noncomputable def dirac (i : I) : SeqSpace I := lp.single 2 i (1 : ℂ)

lemma dirac_ip (i : I) (f : SeqSpace I) : ⟪dirac i,f⟫_ℂ = f i := by
  rw [dirac,lp.inner_single_left]
  simp

lemma dirac_orth : Orthonormal ℂ (dirac (I := I)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [dirac_ip]
  by_cases hij : i = j
  · subst j
    exact (lp.single_apply_self (E := fun _ : I => ℂ) 2 i (1 : ℂ)).trans (by simp)
  · exact (lp.single_apply_ne (E := fun _ : I => ℂ) 2 j (1 : ℂ) hij).trans (by simp [hij])

lemma infinite_seq [Infinite I] : ¬FiniteDimensional ℂ (SeqSpace I) := by
  intro hf
  have : Finite I := (dirac_orth (I := I)).linearIndependent.finite
  exact not_finite I

variable {x : I → ℝ} {T : SeqSpace I →L[ℂ] SeqSpace I} {u : SeqSpace I}

lemma diag_sq (h : ∀ f i, T f i = (Real.sqrt (x i) : ℂ)*f i)
    (hp : ∀ i, 0 < x i) (f : SeqSpace I) (i : I) :
    T (T f) i = (x i : ℂ)*f i := by
  rw [h,h,← mul_assoc,← pow_two,← Complex.ofReal_pow,Real.sq_sqrt (hp i).le]

lemma diag_symm (h : ∀ f i, T f i = (Real.sqrt (x i) : ℂ)*f i)
    (f g : SeqSpace I) : ⟪T f,g⟫_ℂ = ⟪f,T g⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  simp only [h,RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- A polynomial in T² isolates any specified coordinate in the weak limit. -/
theorem diag_cyclic (h : ∀ f i, T f i = (Real.sqrt (x i) : ℂ)*f i)
    (hp : ∀ i, 0 < x i) (hl : ∀ i, x i < 1) (hi : Function.Injective x)
    (hu : ∀ i, u i ≠ 0) : CyclicSq T u := by
  intro W hc hw hW
  have : CompleteSpace W := hc.completeSpace_coe
  have : W.HasOrthogonalProjection := by infer_instance
  apply W.orthogonal_eq_bot_iff.mp
  refine eq_bot_iff.mpr ?_
  intro y hy
  change y = 0
  apply lp.ext
  funext t
  change y t = 0
  let b (i : I) := 1-(x i-x t)^2
  have hb (i : I) : 0 ≤ b i := by
    apply sub_nonneg.mpr
    apply (sq_le_one_iff_abs_le_one _).mpr
    exact abs_le.mpr ⟨by linarith [hp i, hl t], by linarith [hp t, hl i]⟩
  have hle (i : I) : b i ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hlt (i : I) (hne : i ≠ t) : b i < 1 := by
    exact sub_lt_self _ (sq_pos_of_ne_zero (sub_ne_zero.mpr (hi.ne hne)))
  let A (f : SeqSpace I) := T (T f) - (x t : ℂ) • f
  have hA (f : SeqSpace I) (hf : f ∈ W) : A f ∈ W :=
    W.sub_mem (hW f hf) (W.smul_mem _ hf)
  have hAc (f : SeqSpace I) (i : I) : A f i = ((x i - x t : ℝ) : ℂ) * f i := by
    change T (T f) i - (x t : ℂ) * f i = _
    rw [diag_sq h hp,Complex.ofReal_sub,sub_mul]
  have hf (n : ℕ) : ∃ v ∈ W, ∀ i, v i = ((b i ^ n : ℝ) : ℂ) * u i := by
    induction n with
    | zero => exact ⟨u,hw,by simp⟩
    | succ n ih =>
      obtain ⟨v,hv,he⟩ := ih
      refine ⟨v - A (A v), W.sub_mem hv (hA _ (hA _ hv)), ?_⟩
      intro i
      change v i - A (A v) i = _
      rw [hAc,hAc,he,pow_succ, Complex.ofReal_mul]
      have hb' : (b i : ℂ) = 1-((x i-x t : ℝ) : ℂ)^2 := by
        unfold b; rw [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow]
      rw [hb']
      ring
  let g (i : I) := ⟪u i,y i⟫_ℂ
  let G (n : ℕ) (i : I) := ((b i ^ n : ℝ) : ℂ) * g i
  have hzero (n : ℕ) : ∑' i, G n i = 0 := by
    obtain ⟨v,hv,he⟩ := hf n
    have hip : ⟪v,y⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hy _ hv
    rw [lp.inner_eq_tsum] at hip
    refine Eq.trans (tsum_congr ?_) hip
    intro i
    rw [he]
    change G n i = ⟪((b i ^ n : ℝ) : ℂ) • (u i), y i⟫_ℂ
    rw [inner_smul_left,Complex.conj_ofReal]
  have ht : Tendsto (fun n => ∑' i, G n i) atTop (𝓝 (g t)) := by
    have hg : Summable (fun i => ‖g i‖) := (lp.summable_inner (𝕜 := ℂ) u y).norm
    rw [← tsum_ite_eq t g]
    refine tendsto_tsum_of_dominated_convergence (f := G) hg ?_ ?_
    · intro i
      by_cases hi : i = t
      · subst i; simp [G,b]
      · have hv := tendsto_pow_atTop_nhds_zero_of_lt_one (hb i) (hlt i hi)
        have ha := (Complex.continuous_ofReal.continuousAt.tendsto.comp hv).mul_const (g i)
        simpa [G,Function.comp_def,hi] using ha
    · exact Eventually.of_forall fun n i => by
        dsimp only [G]
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hb i) n)]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hb i) (hle i))
  have hz : g t = 0 := tendsto_nhds_unique ht
    (tendsto_const_nhds.congr (fun n => (hzero n).symm))
  change ⟪u t,y t⟫_ℂ = 0 at hz
  rw [RCLike.inner_apply] at hz
  exact (mul_eq_zero.mp hz).resolve_right (by simpa using hu t)

lemma finite_trace {w : ℕ → SeqSpace I} (hw : Orthonormal ℂ w)
    (h : ∀ f i, T f i = (Real.sqrt (x i) : ℂ)*f i)
    (hp : ∀ i, 0 < x i) (hs : Summable x) (N : ℕ) :
    ∑ k ∈ Finset.range N, ‖T (w k)‖^2 ≤ ∑' i, x i := by
  have hb (i : I) : (∑ k ∈ Finset.range N, ‖w k i‖^2) ≤ 1 := by
    have hh := hw.sum_inner_products_le (s := Finset.range N) (dirac i)
    have hd : ‖dirac i‖ = 1 := dirac_orth.norm_eq_one i
    rw [hd,one_pow] at hh
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun k _ => ?_))) hh
    rw [← dirac_ip i (w k),norm_inner_symm]
  have hk (k : ℕ) : Summable (fun i => ‖T (w k) i‖^2) := by
    simpa using (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp
      (lp.memℓp (T (w k)))
  have hle (i : I) : (∑ k ∈ Finset.range N, ‖T (w k) i‖^2) ≤ x i := by
    simp_rw [h,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (hp i).le, ← Finset.mul_sum]
    exact mul_le_of_le_one_right (hp i).le (hb i)
  simp_rw [PrimeJacobi.lp_norm_sq_eq_tsum]
  rw [← Summable.tsum_finsetSum (fun k _ => hk k)]
  exact (Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    hle hs).tsum_le_tsum hle hs

namespace Chain
variable (C : Chain T u)

lemma odd_energy (hs : ∀ f g, ⟪T f,g⟫_ℂ = ⟪f,T g⟫_ℂ) (k : ℕ) :
    ‖T (C.v (2*k+1))‖^2 = (C.a (2*k))^2 + (C.a (2*k+1))^2 := by
  rw [C.next, pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)]
  · simp only [norm_smul,C.unit,Complex.norm_real,Real.norm_eq_abs,mul_one,← pow_two,sq_abs]
  · rw [inner_smul_left,inner_smul_right,C.ip_zero hs (2*k) (2*k+2) (by omega) (by omega),
      mul_zero,mul_zero]

lemma edges_twice (hs : ∀ f g, ⟪T f,g⟫_ℂ = ⟪f,T g⟫_ℂ) (N : ℕ) :
    ∑ j ∈ Finset.range (2*N), (C.a j)^2 =
      ∑ k ∈ Finset.range N, ‖T (C.v (2*k+1))‖^2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1) = 2*N+1+1 by omega,Finset.sum_range_succ,
      Finset.sum_range_succ,ih,Finset.sum_range_succ,C.odd_energy hs,add_assoc]

theorem edges_le (h : ∀ f i, T f i = (Real.sqrt (x i) : ℂ)*f i)
    (hp : ∀ i, 0 < x i) (hs : Summable x) (N : ℕ) :
    ∑ j ∈ Finset.range N, (C.a j)^2 ≤ ∑' i, x i := by
  have he := diag_symm h
  calc
    _ ≤ ∑ j ∈ Finset.range (2*N), (C.a j)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun _ _ _ => sq_nonneg _)
    _ = _ := C.edges_twice he N
    _ ≤ _ := finite_trace (C.orth he 1) h hp hs N

end Chain

#print axioms infinite_seq
#print axioms diag_cyclic
#print axioms Chain.edges_le

end HilbertPolya.DirectSpectrum
