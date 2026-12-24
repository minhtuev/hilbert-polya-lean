import HilbertPolya.DirectSpectrum.Constant
import HilbertPolya.PrimeJacobi.CompactOperator

/-!
# `HilbertPolya.DirectSpectrum.Samples`

Identification of divided-difference prime samples with spectral moments `m_j = sum d_t x_t^{j+1}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex Filter
open scoped Topology Classical ArithmeticFunction.vonMangoldt

namespace HilbertPolya.DirectSpectrum
open PrimeJacobi

lemma tendsto_prime {s : ℝ} (hs : 1 < s) :
    Tendsto (primePartialSum s) atTop
      (𝓝 (-(deriv riemannZeta (s : ℂ) / riemannZeta s).re)) := by
  have hc : 1 < (s : ℂ).re := hs
  let f : ℕ → ℂ := LSeries.term (fun k : ℕ => (Λ k : ℂ)) (s : ℂ)
  have hsum : Summable f := ArithmeticFunction.LSeriesSummable_vonMangoldt hc
  have hr := (Complex.reCLM.hasSum hsum.hasSum).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  rw [prime_deriv_eq hc, Complex.neg_re, neg_neg]
  refine hr.congr fun N => ?_
  change ∑ k ∈ Finset.range (N+1), (f k).re = ∑ k ∈ Finset.Icc 2 N, Λ k * (k : ℝ) ^ (-s)
  have hsub : Finset.Icc 2 N ⊆ Finset.range (N+1) :=
    fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
  rw [← Finset.sum_subset hsub (f := fun k => (f k).re) (by
    intro k hk hn
    simp only [Finset.mem_range,Finset.mem_Icc] at hk hn
    have : k = 0 ∨ k = 1 := by omega
    rcases this with h|h <;> subst k <;> simp [f])]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  have hh : f k = ((Λ k * (k : ℝ) ^ (-s) : ℝ) : ℂ) := by
    unfold f
    rw [LSeries.term_of_ne_zero hk0, Real.rpow_neg (Nat.cast_nonneg k),
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg k),
      Complex.ofReal_natCast, div_eq_mul_inv]
  rw [hh, ofReal_re]

theorem germ (h : PrimeEstimate.PrimeSumEstimate) {a : ℝ} (ha : 1/2 < a) :
    primeJacobiG a = Level.total a := by
  let s : ℝ := 1/2 + a
  have hs : 1 < s := by unfold s; linarith
  have he := scalar_identity h ha.le
  have hh : realL a = 1 / s + 1 / (s - 1) +
      ((Complex.digamma ((s / 2 : ℝ) : ℂ)).re - Real.log Real.pi) / 2 -
      limUnder atTop (primePartialSum s) := by
    rw [(tendsto_prime hs).limUnder_eq]
    rw [realL, show (1/2 : ℂ) + (a : ℂ) = (s : ℂ) by unfold s; push_cast <;> rfl,
      logDeriv_apply, PrimeEstimateLaplace.deriv_xiEntire_div_xiEntire (show 1 < (s : ℂ).re from hs)]
    rw [show (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) by push_cast <;> rfl]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_inv]
    simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re]
    simp [Complex.mul_re,one_div]
    ring
  unfold primeJacobiG
  dsimp only
  rw [← hh, show 1 / (2 * a) * realL a = (realL a / a) / 2 by ring, he]
  ring

lemma grid_pos (n : ℕ) : 0 < primeJacobiW n := by unfold primeJacobiW; positivity

lemma grid_le (n : ℕ) : primeJacobiW n ≤ 1/2 := by
  exact one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg n))

lemma grid_limit : Tendsto primeJacobiW atTop (𝓝 0) := by
  refine tendsto_const_nhds.div_atTop ?_
  exact tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
    (fun n => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop

lemma grid_gap (n : ℕ) (q : Level) : 1/2 ≤ 1 - primeJacobiW n*q.x := by
  nlinarith [grid_pos n, grid_le n, q.x_lt]

noncomputable def massTerm (j : ℕ) (q : Level) : ℝ := (q.d : ℝ) * q.x^(j+1)

noncomputable def sampleTerm (j n : ℕ) (q : Level) : ℝ :=
  massTerm j q / (1 - primeJacobiW n * q.x)

lemma massTerm_bound (j : ℕ) (q : Level) : 0 ≤ massTerm j q ∧ massTerm j q ≤ q.d*q.x := by
  have hx := q.x_pos
  constructor
  · unfold massTerm; positivity
  · unfold massTerm
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hx.le (pow_le_one₀ hx.le q.x_lt.le)) (by positivity)

lemma massTerm_summable (j : ℕ) : Summable (massTerm j) :=
  Summable.of_nonneg_of_le (fun q => (massTerm_bound j q).1)
    (fun q => (massTerm_bound j q).2) Level.mass_summable

lemma sampleTerm_bound (j n : ℕ) (q : Level) : ‖sampleTerm j n q‖ ≤ 2*(q.d*q.x) := by
  obtain ⟨hm,hle⟩ := massTerm_bound j q
  have hg := grid_gap n q
  have hp : 0 < 1 - primeJacobiW n*q.x := by linarith
  unfold sampleTerm
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hm hp.le)]
  refine (div_le_div_of_nonneg_left hm (by norm_num) hg).trans ?_
  linarith

lemma sampleTerm_summable (j n : ℕ) : Summable (sampleTerm j n) :=
  Summable.of_norm_bounded (Level.mass_summable.mul_left 2) (sampleTerm_bound j n)

lemma sampleTerm_limit (j : ℕ) :
    Tendsto (fun n => ∑' q, sampleTerm j n q) atTop (𝓝 (∑' q, massTerm j q)) := by
  refine tendsto_tsum_of_dominated_convergence (f := sampleTerm j) (g := massTerm j)
    (Level.mass_summable.mul_left 2) ?_ (Eventually.of_forall fun n => sampleTerm_bound j n)
  intro q
  have he : Tendsto (fun n => 1 - primeJacobiW n*q.x) atTop (𝓝 1) := by
    simpa using (grid_limit.mul_const q.x).const_sub 1
  have hq := (tendsto_const_nhds (x := massTerm j q)).div he one_ne_zero
  rw [div_one] at hq
  exact hq

theorem samples (h : PrimeEstimate.PrimeSumEstimate) (j : ℕ) :
    ∀ n, primeJacobiF j n = ∑' q, sampleTerm j n q := by
  induction j with
  | zero =>
    intro n
    have hn : 0 ≤ 1 - primeJacobiW n := by linarith [grid_le n]
    have hs : 1/2 < Real.sqrt (1-primeJacobiW n) := by
      nlinarith [Real.sq_sqrt hn, Real.sqrt_nonneg (1-primeJacobiW n), grid_le n]
    rw [primeJacobiF, germ h hs]
    refine tsum_congr fun q => ?_
    have hg : 1-primeJacobiW n*q.x ≠ 0 := by linarith [grid_gap n q]
    have hq : 1-primeJacobiW n+q.y^2 ≠ 0 := by nlinarith [grid_le n, sq_nonneg q.y]
    have hd : 1+q.y^2 ≠ 0 := by positivity
    simp only [Level.term,Real.sq_sqrt hn,sampleTerm,massTerm,zero_add,pow_one]
    rw [eq_div_iff hg]
    unfold Level.x
    field_simp
    ring
  | succ j ih =>
    intro n
    have ht : Tendsto (primeJacobiF j) atTop (𝓝 (∑' q, massTerm j q)) :=
      (sampleTerm_limit j).congr fun i => (ih i).symm
    rw [primeJacobiF, ht.limUnder_eq, ih n,
      ← (sampleTerm_summable j n).tsum_sub (massTerm_summable j), ← tsum_div_const]
    refine tsum_congr fun q => ?_
    have hn := (grid_pos n).ne'
    have hg : 1-primeJacobiW n*q.x ≠ 0 := by linarith [grid_gap n q]
    simp only [sampleTerm, massTerm, pow_succ _ (j+1)]
    field_simp
    ring

theorem raw_moment (h : PrimeEstimate.PrimeSumEstimate) (j : ℕ) :
    primeJacobiMoment j = ∑' q : Level, (q.d : ℝ)*q.x^(j+1) :=
  ((sampleTerm_limit j).congr (fun n => (samples h j n).symm)).limUnder_eq

theorem raw_mass (h : PrimeEstimate.PrimeSumEstimate) :
    primeJacobiMass = ∑' q : Level, (q.d : ℝ)*q.x := by
  simp only [primeJacobiMass, raw_moment h, zero_add, pow_one]

theorem raw_cap (h : PrimeEstimate.PrimeSumEstimate) :
    0 < primeJacobiMass ∧ primeJacobiMass < 1/35 := by
  rw [raw_mass h, ← total_one_eq_mass]
  exact total_one h

#print axioms germ
#print axioms raw_moment
#print axioms raw_cap

end HilbertPolya.DirectSpectrum
