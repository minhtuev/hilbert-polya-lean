/-
The spectral data of the actual PrimeJacobi operator from the prime estimate.
All levels, multipliers and diagonalizations occur only in the proof.
-/
import HilbertPolya.DirectSpectrum.Samples
import HilbertPolya.DirectSpectrum.Basis
import HilbertPolya.DirectSpectrum.Cyclic
import HilbertPolya.PrimeJacobi.GradeUnitary

/-!
# `HilbertPolya.DirectSpectrum.Data`

Packaging of the grade-diagonalizing unitary chart from `PrimeSumEstimate`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Topology Classical InnerProductSpace ComplexConjugate

namespace HilbertPolya.DirectSpectrum
open PrimeJacobi

noncomputable def rootWeight (q : Level) : ℂ := (Real.sqrt q.x : ℂ)

lemma rootWeight_le (q : Level) : ‖rootWeight q‖ ≤ 1 := by
  rw [rootWeight,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_one.mpr q.x_lt.le

noncomputable def rootOp : SeqSpace Level →L[ℂ] SeqSpace Level :=
  diagL2 rootWeight 1 zero_le_one rootWeight_le

lemma root_apply (f : SeqSpace Level) (q : Level) : rootOp f q = (Real.sqrt q.x : ℂ)*f q :=
  rfl

lemma root_symm (f g : SeqSpace Level) : ⟪rootOp f,g⟫_ℂ = ⟪f,rootOp g⟫_ℂ :=
  diag_symm root_apply f g

lemma root_sq (f : SeqSpace Level) (q : Level) :
    rootOp (rootOp f) q = (q.x : ℂ) * f q :=
  diag_sq root_apply Level.x_pos f q

lemma mass_pos (h : PrimeEstimate.PrimeSumEstimate) : 0 < primeJacobiMoment 0 := (raw_cap h).1

lemma mass_lt (h : PrimeEstimate.PrimeSumEstimate) : primeJacobiMoment 0 < 1 :=
  (raw_cap h).2.trans (by norm_num)

lemma mass_budget (h : PrimeEstimate.PrimeSumEstimate) : cfBudget primeJacobiMoment = primeJacobiMass :=
  cfBudget_eq_of_bounds (mass_pos h) (mass_lt h)

lemma series_bound (h : PrimeEstimate.PrimeSumEstimate) :
    Summable Level.x ∧ ∑' q : Level, q.x ≤ cfBudget primeJacobiMoment := by
  have he (q : Level) : q.x ≤ q.d*q.x := by
    exact le_mul_of_one_le_left q.x_pos.le (by exact_mod_cast (Nat.succ_le_of_lt q.d_pos))
  have hs := Summable.of_nonneg_of_le (fun q : Level => q.x_pos.le) he Level.mass_summable
  rw [mass_budget h,raw_mass h]
  exact ⟨hs,hs.tsum_le_tsum he Level.mass_summable⟩

noncomputable def seedCoord (q : Level) : ℂ := (Real.sqrt ((q.d : ℝ)*q.x/primeJacobiMass) : ℂ)

lemma seed_sq (h : PrimeEstimate.PrimeSumEstimate) (q : Level) :
    ‖seedCoord q‖^2 = (q.d : ℝ)*q.x/primeJacobiMass := by
  have hm : 0 < primeJacobiMass := mass_pos h
  have hx := q.x_pos
  rw [seedCoord,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity)]

noncomputable def seedV (h : PrimeEstimate.PrimeSumEstimate) : SeqSpace Level :=
  ⟨seedCoord,memℓp_two_of_summable_sq (by
    simp_rw [seed_sq h]; exact Level.mass_summable.div_const _)⟩

lemma seed_full (h : PrimeEstimate.PrimeSumEstimate) (q : Level) : seedV h q ≠ 0 := by
  have hx := q.x_pos
  have hd := q.d_pos
  have hm : 0 < primeJacobiMass := mass_pos h
  change seedCoord q ≠ 0
  unfold seedCoord
  exact Complex.ofReal_ne_zero.mpr (by positivity)

lemma seed_unit (h : PrimeEstimate.PrimeSumEstimate) : ‖seedV h‖ = 1 := by
  have he : ‖seedV h‖^2 = 1 := by
    rw [lp_norm_sq_eq_tsum]
    change ∑' q : Level, ‖seedCoord q‖^2 = 1
    simp_rw [seed_sq h]
    rw [tsum_div_const,← raw_mass h,div_self (show primeJacobiMass ≠ 0 from (mass_pos h).ne')]
  nlinarith [norm_nonneg (seedV h)]

lemma seed_cyclic (h : PrimeEstimate.PrimeSumEstimate) : CyclicSq rootOp (seedV h) :=
  diag_cyclic root_apply Level.x_pos Level.x_lt Level.x_inj (seed_full h)

lemma root_even (f : SeqSpace Level) (n : ℕ) (q : Level) :
    Chain.powerVec rootOp f (2*n) q = (q.x : ℂ)^n * f q := by
  induction n with
  | zero => simp [Chain.powerVec]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,Chain.powerVec_next, Chain.powerVec_next,
      root_sq,ih,pow_succ]
    ring

lemma seed_moment (h : PrimeEstimate.PrimeSumEstimate) (n : ℕ) :
    ⟪seedV h, Chain.powerVec rootOp (seedV h) (2*n)⟫_ℂ =
      ((primeJacobiMoment n / primeJacobiMass : ℝ) : ℂ) := by
  rw [lp.inner_eq_tsum,raw_moment h n,← tsum_div_const,Complex.ofReal_tsum]
  refine tsum_congr fun q => ?_
  rw [root_even]
  change ⟪seedCoord q, (q.x : ℂ)^n • seedCoord q⟫_ℂ = _
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K]
  change (q.x : ℂ)^n * ((‖seedCoord q‖ : ℂ)^2) = _
  have he : (‖seedCoord q‖ : ℂ)^2 = ((‖seedCoord q‖^2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
  rw [he,seed_sq h q]
  push_cast
  rw [pow_succ]
  ring

noncomputable def primeChain (h : PrimeEstimate.PrimeSumEstimate) : Chain rootOp (seedV h) := by
  have := infinite_levels h
  exact makeChain rootOp (seedV h) (seed_cyclic h) infinite_seq (seed_unit h)

lemma start_row (h : PrimeEstimate.PrimeSumEstimate) :
    cfInitRow primeJacobiMoment = walkRow (primeChain h).a 0 := by
  funext n
  rw [cfInitRow,if_pos ⟨mass_pos h,mass_lt h⟩]
  apply Complex.ofReal_injective
  exact (seed_moment h n).symm.trans ((primeChain h).even_power root_symm n)

lemma actual_cap (h : PrimeEstimate.PrimeSumEstimate) (j : ℕ) :
    cappedB primeJacobiMoment j = ((primeChain h).a j)^2 := by
  apply cap_of_walk _ _ (primeChain h).pos (start_row h)
  intro N
  exact ((primeChain h).edges_le root_apply Level.x_pos (series_bound h).1 N).trans
    (series_bound h).2

/-- No auxiliary eigenvectors or projected-out subspace. -/
noncomputable def dataOfEstimate (h : PrimeEstimate.PrimeSumEstimate) :
    SpectralDiagData Level (primeJacobiJ primeJacobiMoment) (cfBudget primeJacobiMoment) where
  x := Level.x
  d := Level.d
  V := ((primeChain h).evenBasis root_symm (seed_cyclic h)).repr.symm
  hc_pos := by rw [mass_budget h]; exact mass_pos h
  hc_lt := cfBudget_lt_one _
  hx_pos := Level.x_pos
  hx_lt := Level.x_lt
  hx_inj := Level.x_inj
  hd_pos := Level.d_pos
  hsumm := Level.mass_summable
  htsum := by rw [mass_budget h,raw_mass h]
  hVJ := by
    intro f q
    rw [(primeChain h).intertwines root_symm (seed_cyclic h) (actual_cap h),root_sq]
  hV0 := by
    intro q
    rw [(primeChain h).seed root_symm (seed_cyclic h),mass_budget h]
    rfl

theorem exists_spectralDiagData (h : PrimeEstimate.PrimeSumEstimate) :
    ∃ D : SpectralDiagData Level (primeJacobiJ primeJacobiMoment) (cfBudget primeJacobiMoment),
      (∀ q : Level, D.x q = 1 / (1 + q.val ^ 2)) ∧
      (∀ q : Level, D.d q = zeroOrder ((1 / 2 : ℂ) + (q.val : ℂ) * Complex.I)) :=
  ⟨dataOfEstimate h, fun _ => rfl, fun _ => rfl⟩

#print axioms seed_cyclic
#print axioms actual_cap
#print axioms exists_spectralDiagData

end HilbertPolya.DirectSpectrum
