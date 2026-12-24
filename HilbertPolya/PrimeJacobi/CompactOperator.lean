import HilbertPolya.Analytic.FormResolvent
import HilbertPolya.PrimeJacobi.Naturality
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# `HilbertPolya.PrimeJacobi.CompactOperator`

Intrinsic prime-built Jacobi matrix `J = L L^*` (`primeJacobiJ`), commutator-pinching operator `B` (`primeJacobiB`), threshold-graded Hilbert space (`gradeSpace`), and compact self-adjoint resolvent `primeJacobiCompact` (see `README.md` for paper notation mapping).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology
open scoped BigOperators ENNReal InnerProductSpace ArithmeticFunction.vonMangoldt

namespace HilbertPolya.PrimeJacobi

/-! ### Section 1: Arithmetic Germ and Sampled Moments (PrimeJacobi §2.1) -/

section ArithmeticGerm

/-- Finite ordinary-prime von Mangoldt Dirichlet partial sum `∑_{2 ≤ k ≤ N} Λ(k) k^{-s}`.
Uses only finite sums over `Finset.Icc`, avoiding `LSeries`. -/
noncomputable def primePartialSum (s : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 N, Λ k * (k : ℝ) ^ (-s)

/-- The ordinary-prime scalar function `G(a)` of PrimeJacobi §2.1 (with `s = 1/2 + a`). -/
noncomputable def primeJacobiG (a : ℝ) : ℝ :=
  let s : ℝ := (1 / 2 : ℝ) + a
  (1 / (2 * a)) *
    (1 / s + 1 / (s - 1) +
      ((Complex.digamma ((s / 2 : ℝ) : ℂ)).re - Real.log Real.pi) / 2 -
      Filter.limUnder Filter.atTop (primePartialSum s))

/-- Sample grid `w_n = 1 / (n + 2)` in `(0, 1/2]`. -/
noncomputable def primeJacobiW (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 2)

/-- Iterated difference quotients `F_j(n)` extracting Taylor coefficients of `w ↦ G(√(1 - w))`
at `w = 0` without differentiating infinite sums (PrimeJacobi §2.1). -/
noncomputable def primeJacobiF : ℕ → ℕ → ℝ
  | 0, n => primeJacobiG (Real.sqrt (1 - primeJacobiW n))
  | j + 1, n => (primeJacobiF j n - Filter.limUnder Filter.atTop (primeJacobiF j)) / primeJacobiW n

/-- Extracted `j`-th raw arithmetic moment `m_j = lim_n F_j(n)`. -/
noncomputable def primeJacobiMoment (j : ℕ) : ℝ :=
  Filter.limUnder Filter.atTop (primeJacobiF j)

/-- Leading arithmetic mass `c = m_0`. -/
noncomputable def primeJacobiMass : ℝ :=
  primeJacobiMoment 0

end ArithmeticGerm

/-! ### Section 2: Generic Continued-Fraction Recursion and Running Cap (PrimeJacobi §2.2) -/

section ContinuedFraction

/-- One scalar continued-fraction row step (PrimeJacobi §2.2).
If `p 1 = 0`, returns `(1, 0, 0, ...)`. Otherwise solves
`p (n + 1) = p 1 * ∑_{i=0}^n p (n - i) * q i` recursively for `q n`. -/
noncomputable def cfStepRow (p : ℕ → ℝ) : ℕ → ℝ := fun n =>
  if p 1 = 0 then (if n = 0 then 1 else 0)
  else p (n + 1) / p 1 - ∑ i : Fin n, p (n - i.1) * cfStepRow p i.1

theorem cfStepRow_of_pivot_zero {p : ℕ → ℝ} (h0 : p 1 = 0) (n : ℕ) :
    cfStepRow p n = if n = 0 then 1 else 0 := by
  rw [cfStepRow]
  simp only [h0, ↓reduceIte]

theorem cfStepRow_zero {p : ℕ → ℝ} : cfStepRow p 0 = 1 := by
  rw [cfStepRow]
  by_cases h0 : p 1 = 0
  · simp [h0]
  · simp [h0]

theorem cfStepRow_eq_sub {p : ℕ → ℝ} (h0 : p 1 ≠ 0) (n : ℕ) :
    cfStepRow p n = p (n + 1) / p 1 - ∑ i ∈ Finset.range n, p (n - i) * cfStepRow p i := by
  rw [cfStepRow]
  simp only [h0, ↓reduceIte]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i => p (n - i) * cfStepRow p i) n

/-- Exact recurrence identity `DirectSpectrum (3)` whenever `p 0 = 1` and `p 1 ≠ 0`. -/
theorem cfStepRow_spec {p : ℕ → ℝ} (hp0 : p 0 = 1) (hp1 : p 1 ≠ 0) (n : ℕ) :
    p (n + 1) = p 1 * ∑ i ∈ Finset.range (n + 1), p (n - i) * cfStepRow p i := by
  rw [Finset.sum_range_succ, Nat.sub_self, hp0, one_mul, cfStepRow_eq_sub hp1 n]
  have h1 : (∑ i ∈ Finset.range n, p (n - i) * cfStepRow p i) +
      (p (n + 1) / p 1 - ∑ i ∈ Finset.range n, p (n - i) * cfStepRow p i) = p (n + 1) / p 1 := by
    ring
  rw [h1, mul_div_cancel₀ _ hp1]

/-- Uniqueness of the solution to `DirectSpectrum (3)` whenever `p 0 = 1` and `p 1 ≠ 0`. -/
theorem cfStepRow_unique {p q : ℕ → ℝ} (hp0 : p 0 = 1) (hp1 : p 1 ≠ 0)
    (hq : ∀ n : ℕ, p (n + 1) = p 1 * ∑ i ∈ Finset.range (n + 1), p (n - i) * q i) :
    q = cfStepRow p := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hqn := hq n
    rw [Finset.sum_range_succ, Nat.sub_self, hp0, one_mul] at hqn
    have hcongr : ∑ i ∈ Finset.range n, p (n - i) * q i =
        ∑ i ∈ Finset.range n, p (n - i) * cfStepRow p i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih i (Finset.mem_range.mp hi)]
    rw [hcongr] at hqn
    rw [cfStepRow_eq_sub hp1 n]
    have hdiv : p (n + 1) / p 1 =
        (∑ i ∈ Finset.range n, p (n - i) * cfStepRow p i) + q n := by
      rw [hqn, mul_div_cancel_left₀ _ hp1]
    linarith

/-- Guarded trace budget `c` (zero outside `0 < m 0 < 1`, ensuring totality and `0 ≤ c < 1`). -/
noncomputable def cfBudget (m : ℕ → ℝ) : ℝ :=
  if 0 < m 0 ∧ m 0 < 1 then m 0 else 0

theorem cfBudget_nonneg (m : ℕ → ℝ) : 0 ≤ cfBudget m := by
  unfold cfBudget
  split_ifs with h
  · exact h.1.le
  · exact le_rfl

theorem cfBudget_lt_one (m : ℕ → ℝ) : cfBudget m < 1 := by
  unfold cfBudget
  split_ifs with h
  · exact h.2
  · norm_num

theorem cfBudget_eq_of_bounds {m : ℕ → ℝ} (h0 : 0 < m 0) (h1 : m 0 < 1) :
    cfBudget m = m 0 := by
  simp [cfBudget, h0, h1]

/-- Initial normalized formal series row `S_0 = M / c` (or `(1, 0, ...)` outside `0 < m 0 < 1`). -/
noncomputable def cfInitRow (m : ℕ → ℝ) (n : ℕ) : ℝ :=
  if 0 < m 0 ∧ m 0 < 1 then m n / m 0 else (if n = 0 then 1 else 0)

theorem cfInitRow_zero (m : ℕ → ℝ) : cfInitRow m 0 = 1 := by
  unfold cfInitRow
  split_ifs with h
  · exact div_self h.1.ne'
  · rfl
  · exact absurd rfl (by assumption)

/-- Successive continued-fraction rows `S_j` (`j = 0, 1, 2, ...`). -/
noncomputable def cfRow (m : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => cfInitRow m
  | j + 1 => cfStepRow (cfRow m j)

theorem cfRow_zero (m : ℕ → ℝ) (j : ℕ) : cfRow m j 0 = 1 := by
  cases j with
  | zero => exact cfInitRow_zero m
  | succ j => exact cfStepRow_zero

/-- Raw continued-fraction pivot `u_j = [w] P_j` (0-indexed: `cfPivot m j` is `u_j`). -/
noncomputable def cfPivot (m : ℕ → ℝ) (j : ℕ) : ℝ :=
  cfRow m j 1

/-- Running-budget capped coefficients `b_j = min(|u_j|, c - ∑_{r < j} b_r)` (0-indexed). -/
noncomputable def cappedB (m : ℕ → ℝ) : ℕ → ℝ := fun j =>
  min |cfPivot m j| (cfBudget m - ∑ r : Fin j, cappedB m r.1)

theorem cappedB_eq (m : ℕ → ℝ) (j : ℕ) :
    cappedB m j = min |cfPivot m j| (cfBudget m - ∑ r ∈ Finset.range j, cappedB m r) := by
  rw [cappedB]
  congr 2
  exact Fin.sum_univ_eq_sum_range (cappedB m) j

/-- Simultaneous unconditional nonnegativity and partial-sum budget bound for `cappedB m`. -/
theorem cappedB_nonneg_and_sum_le (m : ℕ → ℝ) :
    ∀ N : ℕ, (∀ j < N, 0 ≤ cappedB m j) ∧ ∑ r ∈ Finset.range N, cappedB m r ≤ cfBudget m := by
  intro N
  induction N with
  | zero =>
    exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), by simpa using cfBudget_nonneg m⟩
  | succ N ih =>
    have hrem : 0 ≤ cfBudget m - ∑ r ∈ Finset.range N, cappedB m r := sub_nonneg.mpr ih.2
    have hN_nonneg : 0 ≤ cappedB m N := by
      rw [cappedB_eq]
      exact le_min (abs_nonneg _) hrem
    have hN_le : cappedB m N ≤ cfBudget m - ∑ r ∈ Finset.range N, cappedB m r := by
      rw [cappedB_eq]
      exact min_le_right _ _
    refine ⟨fun j hj => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact ih.1 j hlt
      · exact hN_nonneg
    · rw [Finset.sum_range_succ]
      linarith

theorem cappedB_nonneg (m : ℕ → ℝ) (j : ℕ) : 0 ≤ cappedB m j :=
  (cappedB_nonneg_and_sum_le m (j + 1)).1 j (Nat.lt_succ_self j)

theorem sum_cappedB_le_budget (m : ℕ → ℝ) (N : ℕ) :
    ∑ r ∈ Finset.range N, cappedB m r ≤ cfBudget m :=
  (cappedB_nonneg_and_sum_le m N).2

theorem summable_cappedB (m : ℕ → ℝ) : Summable (cappedB m) :=
  summable_of_sum_range_le (cappedB_nonneg m) (sum_cappedB_le_budget m)

theorem tsum_cappedB_le_budget (m : ℕ → ℝ) :
    ∑' j : ℕ, cappedB m j ≤ cfBudget m :=
  (summable_cappedB m).tsum_le_of_sum_range_le (sum_cappedB_le_budget m)

theorem tsum_cappedB_lt_one (m : ℕ → ℝ) :
    ∑' j : ℕ, cappedB m j < 1 :=
  lt_of_le_of_lt (tsum_cappedB_le_budget m) (cfBudget_lt_one m)

/-- **Exact Cap-Inactivity Lemma (Proposition 4.3, cap inactivity):** if every raw pivot `cfPivot m j` is nonnegative
and all finite partial sums of raw pivots stay within `cfBudget m`, then the running cap
never modifies any coefficient: `cappedB m j = cfPivot m j` for all `j`. -/
theorem cappedB_eq_of_nonneg_of_sum_le {m : ℕ → ℝ}
    (hpos : ∀ j : ℕ, 0 ≤ cfPivot m j)
    (hsum : ∀ N : ℕ, ∑ r ∈ Finset.range N, cfPivot m r ≤ cfBudget m) :
    ∀ j : ℕ, cappedB m j = cfPivot m j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [cappedB_eq, abs_of_nonneg (hpos j)]
    have hcongr : ∑ r ∈ Finset.range j, cappedB m r = ∑ r ∈ Finset.range j, cfPivot m r :=
      Finset.sum_congr rfl fun r hr => ih r (Finset.mem_range.mp hr)
    rw [hcongr]
    have hle : cfPivot m j ≤ cfBudget m - ∑ r ∈ Finset.range j, cfPivot m r := by
      have h1 := hsum (j + 1)
      rw [Finset.sum_range_succ] at h1
      linarith
    exact min_eq_left hle

end ContinuedFraction

/-! ### Section 3: Half-Line Bidiagonal `L_0` and Tridiagonal Jacobi `J = L_0 L_0^*` -/

section HalfLineJacobi

/-- The standard half-line sequence Hilbert space `ℓ²(ℕ, ℂ)`. -/
abbrev HalfLine : Type :=
  lp (fun _ : ℕ => ℂ) 2

/-- Standard orthonormal basis vector `δ_k` on `ℓ²(ℕ, ℂ)`. -/
noncomputable def stdBasis (k : ℕ) : HalfLine :=
  lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ)

/-- Coordinate evaluation functional `x ↦ x k` on `ℓ²(ℕ, ℂ)`. -/
noncomputable def coordCLM (k : ℕ) : HalfLine →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => x k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun x => by
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num) x k)

@[simp]
theorem coordCLM_apply (k : ℕ) (x : HalfLine) : coordCLM k x = x k :=
  rfl

/-- Elementary helper: squared norm in `lp (fun _ : ι => ℂ) 2` equals `∑' i, ‖x i‖ ^ 2`. -/
theorem lp_norm_sq_eq_tsum {ι : Type*} (x : lp (fun _ : ι => ℂ) 2) :
    ‖x‖ ^ 2 = ∑' i : ι, ‖x i‖ ^ 2 := by
  have hre : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [← hre, lp.inner_eq_tsum (𝕜 := ℂ)]
  have hs := lp.summable_inner (𝕜 := ℂ) x x
  rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hs]
  refine tsum_congr fun i => ?_
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (x i)

/-- Elementary helper: `Memℓp f 2` from a summable bound on `‖f i‖ ^ 2`. -/
theorem memℓp_two_of_summable_sq {ι : Type*} {f : ι → ℂ}
    (hf : Summable (fun i : ι => ‖f i‖ ^ 2)) :
    Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa using hf

/-- Elementary helper: `‖y‖ ≤ C * ‖x‖` in `ℓ²` from a tsum-of-squares bound. -/
theorem lp_norm_le_of_tsum_sq_le {ι κ : Type*} {x : lp (fun _ : ι => ℂ) 2}
    {y : lp (fun _ : κ => ℂ) 2} {C : ℝ} (hC : 0 ≤ C)
    (h : ∑' j : κ, ‖y j‖ ^ 2 ≤ C ^ 2 * ∑' i : ι, ‖x i‖ ^ 2) :
    ‖y‖ ≤ C * ‖x‖ := by
  rw [← lp_norm_sq_eq_tsum y, ← lp_norm_sq_eq_tsum x] at h
  have hsq : ‖y‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [mul_pow]
    exact h
  nlinarith [norm_nonneg y, mul_nonneg hC (norm_nonneg x)]

/-- Pointwise action of the lower bidiagonal operator `L_0` with weights `√(b_{2k})` on the
diagonal and `√(b_{2k+1})` on the subdiagonal (PrimeJacobi §2.2). -/
noncomputable def bidiagFun (b : ℕ → ℝ) (x : HalfLine) : ℕ → ℂ
  | 0 => ((Real.sqrt (b 0) : ℝ) : ℂ) * x 0
  | k + 1 =>
      ((Real.sqrt (b (2 * (k + 1))) : ℝ) : ℂ) * x (k + 1) +
        ((Real.sqrt (b (2 * k + 1)) : ℝ) : ℂ) * x k

/-- Majorant for the squared norm of coordinate `n` of `bidiagFun b x` using 2-term Cauchy–Schwarz. -/
theorem bidiagFun_norm_sq_le {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) (x : HalfLine) :
    ∀ n : ℕ, ‖bidiagFun b x n‖ ^ 2 ≤
      (match n with
        | 0 => b 0
        | k + 1 => b (2 * (k + 1)) + b (2 * k + 1)) * ‖x‖ ^ 2 := by
  intro n
  cases n with
  | zero =>
    dsimp only [bidiagFun]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (hb 0)]
    have h0 : ‖x 0‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have h1 : ‖x 0‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by norm_num) x 0
      nlinarith [norm_nonneg (x 0), norm_nonneg x]
    exact mul_le_mul_of_nonneg_left h0 (hb 0)
  | succ k =>
    dsimp only [bidiagFun]
    set s1 : ℝ := Real.sqrt (b (2 * (k + 1)))
    set s2 : ℝ := Real.sqrt (b (2 * k + 1))
    have htri : ‖((s1 : ℝ) : ℂ) * x (k + 1) + ((s2 : ℝ) : ℂ) * x k‖ ≤
        s1 * ‖x (k + 1)‖ + s2 * ‖x k‖ := by
      calc
        ‖((s1 : ℝ) : ℂ) * x (k + 1) + ((s2 : ℝ) : ℂ) * x k‖
          ≤ ‖((s1 : ℝ) : ℂ) * x (k + 1)‖ + ‖((s2 : ℝ) : ℂ) * x k‖ := norm_add_le _ _
        _ = s1 * ‖x (k + 1)‖ + s2 * ‖x k‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    have hcs : (s1 * ‖x (k + 1)‖ + s2 * ‖x k‖) ^ 2 ≤
        (s1 ^ 2 + s2 ^ 2) * (‖x (k + 1)‖ ^ 2 + ‖x k‖ ^ 2) := by
      nlinarith [sq_nonneg (s1 * ‖x k‖ - s2 * ‖x (k + 1)‖)]
    have hsq1 : s1 ^ 2 = b (2 * (k + 1)) := Real.sq_sqrt (hb _)
    have hsq2 : s2 ^ 2 = b (2 * k + 1) := Real.sq_sqrt (hb _)
    have hpair : ‖x (k + 1)‖ ^ 2 + ‖x k‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [lp_norm_sq_eq_tsum x]
      have hsumm : Summable (fun i : ℕ => ‖x i‖ ^ 2) := by
        simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp x)
      have hsub := hsumm.sum_le_tsum ({k, k + 1} : Finset ℕ) (fun _ _ => sq_nonneg _)
      have hne : k ≠ k + 1 := by omega
      rw [Finset.sum_pair hne] at hsub
      linarith
    have h1 : ‖((s1 : ℝ) : ℂ) * x (k + 1) + ((s2 : ℝ) : ℂ) * x k‖ ^ 2 ≤
        (s1 * ‖x (k + 1)‖ + s2 * ‖x k‖) ^ 2 := by
      nlinarith [norm_nonneg (((s1 : ℝ) : ℂ) * x (k + 1) + ((s2 : ℝ) : ℂ) * x k)]
    calc
      ‖((s1 : ℝ) : ℂ) * x (k + 1) + ((s2 : ℝ) : ℂ) * x k‖ ^ 2
        ≤ (b (2 * (k + 1)) + b (2 * k + 1)) * (‖x (k + 1)‖ ^ 2 + ‖x k‖ ^ 2) := by
          rw [← hsq1, ← hsq2]; exact h1.trans hcs
      _ ≤ (b (2 * (k + 1)) + b (2 * k + 1)) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hpair (add_nonneg (hb _) (hb _))

/-- Pairwise regrouping of `∑' j, b j` as `b 0 + ∑' k, (b (2*(k+1)) + b (2*k+1))`. -/
private theorem summable_and_tsum_bidiag_weights {b : ℕ → ℝ} (_hb : ∀ j, 0 ≤ b j)
    (hs : Summable b) :
    Summable (fun n : ℕ => match n with | 0 => b 0 | k + 1 => b (2 * (k + 1)) + b (2 * k + 1)) ∧
    (∑' n : ℕ, match n with | 0 => b 0 | k + 1 => b (2 * (k + 1)) + b (2 * k + 1)) =
      ∑' j : ℕ, b j := by
  let w : ℕ → ℝ := fun n => match n with | 0 => b 0 | k + 1 => b (2 * (k + 1)) + b (2 * k + 1)
  have heven : Summable (fun k : ℕ => b (2 * k)) :=
    hs.comp_injective fun _ _ h => by omega
  have hodd : Summable (fun k : ℕ => b (2 * k + 1)) :=
    hs.comp_injective fun _ _ h => by omega
  have heven_shift : Summable (fun k : ℕ => b (2 * (k + 1))) :=
    heven.comp_injective fun _ _ h => Nat.succ.inj h
  have htail : Summable (fun k : ℕ => b (2 * (k + 1)) + b (2 * k + 1)) :=
    heven_shift.add hodd
  have hw_summ : Summable w := by
    rw [← summable_nat_add_iff 1]
    exact htail
  refine ⟨hw_summ, ?_⟩
  rw [hw_summ.tsum_eq_zero_add]
  change b 0 + (∑' k : ℕ, (b (2 * (k + 1)) + b (2 * k + 1))) = ∑' j : ℕ, b j
  rw [heven_shift.tsum_add hodd, ← add_assoc]
  have he0 : b 0 + ∑' k : ℕ, b (2 * (k + 1)) = ∑' k : ℕ, b (2 * k) := by
    simpa using (heven.tsum_eq_zero_add).symm
  rw [he0, tsum_even_add_odd heven hodd]

/-- The bounded lower-bidiagonal Hilbert–Schmidt operator `L_0 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)`. -/
noncomputable def bidiagOp (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (hs : Summable b) :
    HalfLine →L[ℂ] HalfLine :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨bidiagFun b x, by
          apply memℓp_two_of_summable_sq
          have hw := (summable_and_tsum_bidiag_weights hb hs).1.mul_right (‖x‖ ^ 2)
          exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (bidiagFun_norm_sq_le hb x) hw⟩
      map_add' := fun x y => by
        ext n
        rw [lp.coeFn_add, Pi.add_apply]
        cases n with
        | zero =>
          change ((Real.sqrt (b 0) : ℝ) : ℂ) * (x 0 + y 0) =
            ((Real.sqrt (b 0) : ℝ) : ℂ) * x 0 + ((Real.sqrt (b 0) : ℝ) : ℂ) * y 0
          ring
        | succ k =>
          change ((Real.sqrt (b (2 * (k + 1))) : ℝ) : ℂ) * (x (k + 1) + y (k + 1)) +
              ((Real.sqrt (b (2 * k + 1)) : ℝ) : ℂ) * (x k + y k) =
            (((Real.sqrt (b (2 * (k + 1))) : ℝ) : ℂ) * x (k + 1) +
              ((Real.sqrt (b (2 * k + 1)) : ℝ) : ℂ) * x k) +
            (((Real.sqrt (b (2 * (k + 1))) : ℝ) : ℂ) * y (k + 1) +
              ((Real.sqrt (b (2 * k + 1)) : ℝ) : ℂ) * y k)
          ring
      map_smul' := fun c x => by
        ext n
        cases n with
        | zero => simp [bidiagFun, mul_left_comm]
        | succ k => simp [bidiagFun, mul_add, mul_left_comm] }
    (Real.sqrt (∑' j : ℕ, b j))
    (fun x => by
      have hw := summable_and_tsum_bidiag_weights hb hs
      have htsum_nonneg : 0 ≤ ∑' j : ℕ, b j := tsum_nonneg hb
      refine lp_norm_le_of_tsum_sq_le (Real.sqrt_nonneg _) ?_
      rw [Real.sq_sqrt htsum_nonneg, ← lp_norm_sq_eq_tsum x]
      have hle := Summable.tsum_le_tsum (bidiagFun_norm_sq_le hb x)
        (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (bidiagFun_norm_sq_le hb x)
          (hw.1.mul_right (‖x‖ ^ 2)))
        (hw.1.mul_right (‖x‖ ^ 2))
      rw [tsum_mul_right, hw.2] at hle
      exact hle)

@[simp]
theorem bidiagOp_apply_zero {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) (hs : Summable b) (x : HalfLine) :
    bidiagOp b hb hs x 0 = ((Real.sqrt (b 0) : ℝ) : ℂ) * x 0 :=
  rfl

@[simp]
theorem bidiagOp_apply_succ {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) (hs : Summable b)
    (x : HalfLine) (k : ℕ) :
    bidiagOp b hb hs x (k + 1) =
      ((Real.sqrt (b (2 * (k + 1))) : ℝ) : ℂ) * x (k + 1) +
        ((Real.sqrt (b (2 * k + 1)) : ℝ) : ℂ) * x k :=
  rfl

theorem norm_bidiagOp_le_sqrt_tsum {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) (hs : Summable b) :
    ‖bidiagOp b hb hs‖ ≤ Real.sqrt (∑' j : ℕ, b j) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Exact column action `L_0 δ_k = √(b_{2k}) δ_k + √(b_{2k+1}) δ_{k+1}`. -/
theorem bidiagOp_stdBasis {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) (hs : Summable b) (k : ℕ) :
    bidiagOp b hb hs (stdBasis k) =
      ((Real.sqrt (b (2 * k)) : ℝ) : ℂ) • stdBasis k +
        ((Real.sqrt (b (2 * k + 1)) : ℝ) : ℂ) • stdBasis (k + 1) := by
  ext n
  cases n with
  | zero =>
    rw [bidiagOp_apply_zero, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul,
      Pi.smul_apply, Pi.smul_apply]
    by_cases hk : k = 0
    · subst hk
      simp [stdBasis]
    · have hk0 : (0 : ℕ) ≠ k := Ne.symm hk
      simp [stdBasis, Pi.single_eq_of_ne hk0]
  | succ m =>
    rw [bidiagOp_apply_succ, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul,
      Pi.smul_apply, Pi.smul_apply]
    by_cases h1 : k = m + 1
    · subst h1
      simp [stdBasis]
    · by_cases h2 : k = m
      · subst h2
        simp [stdBasis]
      · have hne1 : m + 1 ≠ k := Ne.symm h1
        have hne2 : m ≠ k := Ne.symm h2
        have hne3 : m + 1 ≠ k + 1 := by omega
        simp [stdBasis, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2,
          Pi.single_eq_of_ne hne3]

/-- Exact coordinate formula for the adjoint `(L_0^* x) k = √(b_{2k}) x_k + √(b_{2k+1}) x_{k+1}`. -/
theorem bidiagOp_adjoint_apply {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) (hs : Summable b)
    (x : HalfLine) (k : ℕ) :
    ContinuousLinearMap.adjoint (bidiagOp b hb hs) x k =
      ((Real.sqrt (b (2 * k)) : ℝ) : ℂ) * x k +
        ((Real.sqrt (b (2 * k + 1)) : ℝ) : ℂ) * x (k + 1) := by
  have h1 : ContinuousLinearMap.adjoint (bidiagOp b hb hs) x k =
      ⟪stdBasis k, ContinuousLinearMap.adjoint (bidiagOp b hb hs) x⟫_ℂ := by
    simp [stdBasis, lp.inner_single_left]
  rw [h1, ContinuousLinearMap.adjoint_inner_right, bidiagOp_stdBasis,
    inner_add_left, inner_smul_left, inner_smul_left]
  have hL : ∀ (r : ℕ), ⟪stdBasis r, x⟫_ℂ = x r := fun r => by
    simp [stdBasis, lp.inner_single_left]
  rw [hL k, hL (k + 1), Complex.conj_ofReal, Complex.conj_ofReal]

/-- Finite-rank truncation of `bidiagOp` keeping columns `k < N`. -/
private noncomputable def bidiagOpFin (b : ℕ → ℝ) (N : ℕ) : HalfLine →L[ℂ] HalfLine :=
  ∑ k ∈ Finset.range N,
    (((Real.sqrt (b (2 * k)) : ℝ) : ℂ) •
        ((lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 k).comp (coordCLM k)) +
      ((Real.sqrt (b (2 * k + 1)) : ℝ) : ℂ) •
        ((lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 (k + 1)).comp (coordCLM k)))

private theorem bidiagOpFin_isCompactOperator (b : ℕ → ℝ) (N : ℕ) :
    IsCompactOperator (bidiagOpFin b N) := by
  unfold bidiagOpFin
  induction N with
  | zero =>
    simpa using (isCompactOperator_zero (M₁ := HalfLine) (M₂ := HalfLine))
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hrank : ∀ (c : ℂ) (i j : ℕ),
        IsCompactOperator
          (c • ((lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 i).comp (coordCLM j))) := by
      intro c i j
      have hcoord : IsCompactOperator (coordCLM j) :=
        isCompactOperator_of_locallyCompactSpace_dom (coordCLM j)
      exact (hcoord.clm_comp (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 i)).smul c
    exact ih.add ((hrank _ _ _).add (hrank _ _ _))

private theorem sum_halfLine_apply {α : Type*} (s : Finset α) (f : α → HalfLine) (n : ℕ) :
    (∑ a ∈ s, f a) n = ∑ a ∈ s, f a n := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]

private theorem bidiagOp_sub_fin_eq_tail {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) (hs : Summable b)
    (N : ℕ) :
    bidiagOp b hb hs - bidiagOpFin b N =
      bidiagOp (fun j => if j < 2 * N then 0 else b j)
        (fun j => by split_ifs; exact le_rfl; exact hb j)
        (Summable.of_nonneg_of_le (fun j => by split_ifs; exact le_rfl; exact hb j)
          (fun j => by split_ifs; exact hb j; exact le_rfl) hs) := by
  ext x n
  rw [sub_apply, lp.coeFn_sub, Pi.sub_apply]
  have hfin : bidiagOpFin b N x n =
      ∑ k ∈ Finset.range N,
        ((if k = n then ((Real.sqrt (b (2 * k)) : ℝ) : ℂ) * x k else 0) +
          (if k + 1 = n then ((Real.sqrt (b (2 * k + 1)) : ℝ) : ℂ) * x k else 0)) := by
    unfold bidiagOpFin
    rw [FunLike.coe_sum, Finset.sum_apply, sum_halfLine_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, coordCLM_apply,
      lp.singleContinuousLinearMap_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul]
    congr 1
    · by_cases hkn : k = n
      · subst hkn; simp
      · simp [hkn]
    · by_cases hkn : k + 1 = n
      · subst hkn; simp
      · simp [hkn]
  rw [hfin, Finset.sum_add_distrib]
  have hsum1 : (∑ k ∈ Finset.range N,
      if k = n then ((Real.sqrt (b (2 * k)) : ℝ) : ℂ) * x k else 0) =
      if n < N then ((Real.sqrt (b (2 * n)) : ℝ) : ℂ) * x n else 0 := by
    by_cases hn : n < N
    · simp only [hn, ↓reduceIte]
      rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hkn; simp [hkn]
      · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
    · simp only [hn, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkN : k < N := Finset.mem_range.mp hk
      have hkn : k ≠ n := fun h => hn (h ▸ hkN)
      simp [hkn]
  rw [hsum1]
  cases n with
  | zero =>
    have hsum2 : (∑ k ∈ Finset.range N,
        if k + 1 = 0 then ((Real.sqrt (b (2 * k + 1)) : ℝ) : ℂ) * x k else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp
    rw [hsum2, add_zero, bidiagOp_apply_zero, bidiagOp_apply_zero]
    by_cases h0 : 0 < N
    · have h0' : 0 < 2 * N := by omega
      simp [h0, h0']
    · have h0' : ¬ (0 < 2 * N) := by omega
      simp [h0, h0']
  | succ m =>
    have hsum2 : (∑ k ∈ Finset.range N,
        if k + 1 = m + 1 then ((Real.sqrt (b (2 * k + 1)) : ℝ) : ℂ) * x k else 0) =
        if m < N then ((Real.sqrt (b (2 * m + 1)) : ℝ) : ℂ) * x m else 0 := by
      by_cases hm : m < N
      · simp only [hm, ↓reduceIte]
        rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hkm; simp [hkm]
        · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
      · simp only [hm, ↓reduceIte]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkN : k < N := Finset.mem_range.mp hk
        have hkm : k ≠ m := fun h => hm (h ▸ hkN)
        simp [hkm]
    rw [hsum2, bidiagOp_apply_succ, bidiagOp_apply_succ]
    have hc1 : (m + 1 < N) ↔ (2 * (m + 1) < 2 * N) := by omega
    have hc2 : (m < N) ↔ (2 * m + 1 < 2 * N) := by omega
    by_cases h1 : m + 1 < N <;> by_cases h2 : m < N <;>
      simp [h1, h2, hc1.mp, hc2.mp, mt hc1.mpr, mt hc2.mpr]

/-- Every summable-weight lower bidiagonal operator `bidiagOp` is compact. -/
theorem bidiagOp_isCompactOperator {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) (hs : Summable b) :
    IsCompactOperator (bidiagOp b hb hs) := by
  refine isCompactOperator_of_tendsto (l := atTop) (F := bidiagOpFin b) ?_
    (Eventually.of_forall (bidiagOpFin_isCompactOperator b))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have htail_zero : Tendsto (fun N : ℕ =>
      Real.sqrt (∑' j : ℕ, if j < 2 * N then (0 : ℝ) else b j)) atTop (𝓝 0) := by
    have hrem : Tendsto (fun N : ℕ => ∑' j : ℕ, b (j + 2 * N)) atTop (𝓝 0) :=
      (tendsto_sum_nat_add b).comp (tendsto_atTop_mono (fun n : ℕ => show n ≤ 2 * n by omega) tendsto_id)
    have hsqrt : Tendsto (fun N : ℕ => Real.sqrt (∑' j : ℕ, b (j + 2 * N))) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hrem
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun N => ?_
    congr 1
    have hshift : (∑' j : ℕ, if j < 2 * N then (0 : ℝ) else b j) =
        ∑' j : ℕ, b (j + 2 * N) := by
      have hs_tail : Summable (fun j : ℕ => if j < 2 * N then (0 : ℝ) else b j) :=
        Summable.of_nonneg_of_le (fun j => by split_ifs; exact le_rfl; exact hb j)
          (fun j => by split_ifs; exact hb j; exact le_rfl) hs
      rw [← hs_tail.sum_add_tsum_nat_add (2 * N)]
      have h0 : ∑ i ∈ Finset.range (2 * N), (if i < 2 * N then (0 : ℝ) else b i) = 0 :=
        Finset.sum_eq_zero fun i hi => by simp [Finset.mem_range.mp hi]
      rw [h0, zero_add]
      refine tsum_congr fun j => ?_
      have : ¬ (j + 2 * N < 2 * N) := by omega
      simp [this]
    exact hshift.symm
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) htail_zero
  rw [norm_sub_rev, bidiagOp_sub_fin_eq_tail hb hs N]
  exact norm_bidiagOp_le_sqrt_tsum _ _

/-- The intrinsic lower-bidiagonal factor `L_0` for a raw moment sequence `m`. -/
noncomputable def primeJacobiL0 (m : ℕ → ℝ) : HalfLine →L[ℂ] HalfLine :=
  bidiagOp (cappedB m) (cappedB_nonneg m) (summable_cappedB m)

/-- The intrinsic prime-side tridiagonal Jacobi operator `J = L_0 L_0^*` (PrimeJacobi §2.2). -/
noncomputable def primeJacobiJ (m : ℕ → ℝ) : HalfLine →L[ℂ] HalfLine :=
  formResolvent (primeJacobiL0 m)

theorem primeJacobiJ_isSelfAdjoint (m : ℕ → ℝ) : IsSelfAdjoint (primeJacobiJ m) :=
  formResolvent_isSelfAdjoint (primeJacobiL0 m)

theorem primeJacobiJ_isPositive (m : ℕ → ℝ) : (primeJacobiJ m).IsPositive :=
  formResolvent_isPositive (primeJacobiL0 m)

theorem primeJacobiJ_isCompactOperator (m : ℕ → ℝ) : IsCompactOperator (primeJacobiJ m) :=
  (formResolvent_isCompactOperator_iff (primeJacobiL0 m)).mpr
    (bidiagOp_isCompactOperator (cappedB_nonneg m) (summable_cappedB m))

theorem norm_primeJacobiL0_le_sqrt_budget (m : ℕ → ℝ) :
    ‖primeJacobiL0 m‖ ≤ Real.sqrt (cfBudget m) :=
  (norm_bidiagOp_le_sqrt_tsum (cappedB_nonneg m) (summable_cappedB m)).trans
    (Real.sqrt_le_sqrt (tsum_cappedB_le_budget m))

theorem norm_primeJacobiJ_le_budget (m : ℕ → ℝ) : ‖primeJacobiJ m‖ ≤ cfBudget m := by
  have h1 : ‖primeJacobiJ m‖ ≤ ‖primeJacobiL0 m‖ * ‖ContinuousLinearMap.adjoint (primeJacobiL0 m)‖ :=
    ContinuousLinearMap.opNorm_comp_le _ _
  have hadj : ‖ContinuousLinearMap.adjoint (primeJacobiL0 m)‖ = ‖primeJacobiL0 m‖ :=
    LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (primeJacobiL0 m)
  rw [hadj] at h1
  have hL := norm_primeJacobiL0_le_sqrt_budget m
  have h2 : ‖primeJacobiL0 m‖ * ‖primeJacobiL0 m‖ ≤ Real.sqrt (cfBudget m) * Real.sqrt (cfBudget m) :=
    mul_le_mul hL hL (norm_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.mul_self_sqrt (cfBudget_nonneg m)] at h2
  exact h1.trans h2

theorem norm_primeJacobiJ_lt_one (m : ℕ → ℝ) : ‖primeJacobiJ m‖ < 1 :=
  lt_of_le_of_lt (norm_primeJacobiJ_le_budget m) (cfBudget_lt_one m)

/-- Sanity check: the `(0, 0)` diagonal entry of `J` is `b_0 = cappedB m 0`. -/
theorem primeJacobiJ_stdBasis_zero_coord_zero (m : ℕ → ℝ) :
    primeJacobiJ m (stdBasis 0) 0 = (cappedB m 0 : ℂ) := by
  change primeJacobiL0 m (ContinuousLinearMap.adjoint (primeJacobiL0 m) (stdBasis 0)) 0 = (cappedB m 0 : ℂ)
  rw [primeJacobiL0, bidiagOp_apply_zero, bidiagOp_adjoint_apply]
  have h10 : (1 : ℕ) ≠ 0 := by omega
  simp only [zero_add, stdBasis, lp.single_apply_self,
    lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 0 _ h10, mul_one, mul_zero, add_zero]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (cappedB_nonneg m 0)]

/-- Sanity check: the `(1, 0)` off-diagonal entry of `J` is `√(b_0 b_1) = √(cappedB m 0 * cappedB m 1)`. -/
theorem primeJacobiJ_stdBasis_zero_coord_one (m : ℕ → ℝ) :
    primeJacobiJ m (stdBasis 0) 1 = ((Real.sqrt (cappedB m 0 * cappedB m 1) : ℝ) : ℂ) := by
  change primeJacobiL0 m (ContinuousLinearMap.adjoint (primeJacobiL0 m) (stdBasis 0)) 1 = _
  rw [primeJacobiL0, bidiagOp_apply_succ, bidiagOp_adjoint_apply, bidiagOp_adjoint_apply]
  have h10 : (1 : ℕ) ≠ 0 := by omega
  have h20 : (2 : ℕ) ≠ 0 := by omega
  simp only [zero_add, stdBasis, lp.single_apply_self,
    lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 0 _ h10,
    lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 0 _ h20,
    mul_one, mul_zero, add_zero, zero_add]
  rw [← Complex.ofReal_mul, Real.sqrt_mul (cappedB_nonneg m 0), mul_comm]

end HalfLineJacobi

/-! ### Section 4: Seed Rank-One, Commutator Average `B`, and Closed Grade Spaces (PrimeJacobi §2.3–2.4) -/

section CommutatorAndGrades

/-- The rank-one seed operator `C = c |δ_0⟩⟨δ_0|` on `ℓ²(ℕ, ℂ)`. -/
noncomputable def primeJacobiSeedOp (m : ℕ → ℝ) : HalfLine →L[ℂ] HalfLine :=
  ((cfBudget m : ℝ) : ℂ) •
    ((lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 0).comp (coordCLM 0))

@[simp]
theorem primeJacobiSeedOp_apply (m : ℕ → ℝ) (x : HalfLine) :
    primeJacobiSeedOp m x = (((cfBudget m : ℝ) : ℂ) * x 0) • stdBasis 0 := by
  ext n
  change ((cfBudget m : ℝ) : ℂ) * (lp.single (E := fun _ : ℕ => ℂ) 2 0 (x 0) n) =
    (((cfBudget m : ℝ) : ℂ) * x 0) * (stdBasis 0 n)
  by_cases hn : n = 0
  · subst hn
    simp [stdBasis]
  · simp [stdBasis, Pi.single_eq_of_ne hn]

/-- Commutator characterization `DirectSpectrum (8)` for the ergodic mean `B` of `C` under `exp(i t J)`:
`J B = B J` and `C - B` lies in the operator-norm closure of `{J Y - Y J}`. -/
def IsCommutatorLimit (J C B : HalfLine →L[ℂ] HalfLine) : Prop :=
  J.comp B = B.comp J ∧
  C - B ∈ closure {T : HalfLine →L[ℂ] HalfLine | ∃ Y : HalfLine →L[ℂ] HalfLine,
    T = J.comp Y - Y.comp J}

/-- Total intrinsic definition of the commutator average `B`: selects the unique solution of
`IsCommutatorLimit J C B` when it exists, and `0` otherwise. -/
noncomputable def commutatorAvg (J C : HalfLine →L[ℂ] HalfLine) : HalfLine →L[ℂ] HalfLine := by
  classical
  exact if h : ∃! B, IsCommutatorLimit J C B then Classical.choose h.exists else 0

/-- If `B` is the unique solution of `IsCommutatorLimit J C`, then `commutatorAvg J C = B`. -/
theorem commutatorAvg_eq_of_unique {J C B : HalfLine →L[ℂ] HalfLine}
    (hB : IsCommutatorLimit J C B) (huniq : ∀ B', IsCommutatorLimit J C B' → B' = B) :
    commutatorAvg J C = B := by
  classical
  have hex : ∃! B', IsCommutatorLimit J C B' := ⟨B, hB, huniq⟩
  simp only [commutatorAvg, hex, ↓reduceDIte]
  exact huniq _ (Classical.choose_spec hex.exists)

/-- The intrinsic time-averaged rank-one operator `B` for a raw moment sequence `m`. -/
noncomputable def primeJacobiB (m : ℕ → ℝ) : HalfLine →L[ℂ] HalfLine :=
  commutatorAvg (primeJacobiJ m) (primeJacobiSeedOp m)

/-- First grade space `E_1 = (ker J)⊥`. -/
noncomputable def gradeSpaceOne (J : HalfLine →L[ℂ] HalfLine) : Submodule ℂ HalfLine :=
  (LinearMap.ker (J : HalfLine →ₗ[ℂ] HalfLine))ᗮ

/-- Shifted self-adjoint difference operator `D_j = (j - 1/2) J - B` (PrimeJacobi §2.4). -/
noncomputable def gradeDiffOp (J B : HalfLine →L[ℂ] HalfLine) (j : ℕ) :
    HalfLine →L[ℂ] HalfLine :=
  (((j : ℝ) - 1 / 2 : ℝ) : ℂ) • J - B

/-- Square-root-free closed grade space `E_j` (PrimeJacobi §2.4):
`E_1 = (ker J)⊥`, and for `j ≥ 2`, `E_j` intersects `E_1` with the orthogonal complement of
the span of all strictly positive eigenspaces of `D_j = (j - 1/2) J - B`. -/
noncomputable def gradeSpace (J B : HalfLine →L[ℂ] HalfLine) (j : ℕ) :
    Submodule ℂ HalfLine :=
  if j ≤ 1 then gradeSpaceOne J
  else gradeSpaceOne J ⊓
    (Submodule.span ℂ
      (⋃ (μ : ℝ) (_ : 0 < μ),
        (LinearMap.ker (((gradeDiffOp J B j - ((μ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ HalfLine) :
          HalfLine →L[ℂ] HalfLine) : HalfLine →ₗ[ℂ] HalfLine) : Set HalfLine)))ᗮ

theorem isClosed_gradeSpaceOne (J : HalfLine →L[ℂ] HalfLine) :
    IsClosed (gradeSpaceOne J : Set HalfLine) :=
  Submodule.isClosed_orthogonal _

theorem isClosed_gradeSpace (J B : HalfLine →L[ℂ] HalfLine) (j : ℕ) :
    IsClosed (gradeSpace J B j : Set HalfLine) := by
  unfold gradeSpace
  split_ifs
  · exact isClosed_gradeSpaceOne J
  · exact (isClosed_gradeSpaceOne J).inter (Submodule.isClosed_orthogonal _)

end CommutatorAndGrades

/-! ### Section 5: Graded Hilbert Space `ℰ`, Compressed `X`, `K_0`, and Doubled `K = K_0 ⊕ K_0` -/

section GradedOperator

/-- Ambient Hilbert sum `ℓ²(ℕ × ℕ, ℂ)` of countably many copies of the half-line `ℓ²(ℕ, ℂ)`. -/
abbrev GradedAmbient : Type :=
  lp (fun _ : ℕ × ℕ => ℂ) 2

/-- Coordinate slice `g : ℕ` extracting the `(g + 1)`-th half-line copy from `GradedAmbient`. -/
noncomputable def gradeSlice (g : ℕ) : GradedAmbient →L[ℂ] HalfLine :=
  LinearMap.mkContinuous
    { toFun := fun h =>
        ⟨fun k => h (g, k), by
          apply memℓp_two_of_summable_sq
          have hs : Summable (fun p : ℕ × ℕ => ‖h p‖ ^ 2) := by
            simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp h)
          exact hs.comp_injective fun k₁ k₂ hk => (Prod.mk.inj hk).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun h => by
      refine lp_norm_le_of_tsum_sq_le zero_le_one ?_
      rw [one_pow, one_mul]
      have hs : Summable (fun p : ℕ × ℕ => ‖h p‖ ^ 2) := by
        simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp h)
      rw [hs.tsum_prod]
      exact (((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp hs).2).le_tsum g
        (fun _ _ => tsum_nonneg fun _ => sq_nonneg _))

@[simp]
theorem gradeSlice_apply (g : ℕ) (h : GradedAmbient) (k : ℕ) :
    gradeSlice g h k = h (g, k) :=
  rfl

/-- Norm-squared decomposition `‖h‖^2 = ∑' g, ‖gradeSlice g h‖^2` on `GradedAmbient`. -/
theorem norm_sq_gradedAmbient_eq_tsum_slice (h : GradedAmbient) :
    ‖h‖ ^ 2 = ∑' g : ℕ, ‖gradeSlice g h‖ ^ 2 := by
  rw [lp_norm_sq_eq_tsum h]
  have hs : Summable (fun p : ℕ × ℕ => ‖h p‖ ^ 2) := by
    simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp h)
  rw [hs.tsum_prod]
  refine tsum_congr fun g => ?_
  exact (lp_norm_sq_eq_tsum (gradeSlice g h)).symm

/-- Closed graded subspace `ℰ = {h ∈ ℓ²(ℕ × ℕ, ℂ) | ∀ g, gradeSlice g h ∈ E_{g+1}}`. -/
noncomputable def gradedSubmodule (J B : HalfLine →L[ℂ] HalfLine) :
    Submodule ℂ GradedAmbient where
  carrier := {h : GradedAmbient | ∀ g : ℕ, gradeSlice g h ∈ gradeSpace J B (g + 1)}
  zero_mem' := fun g => by rw [map_zero]; exact (gradeSpace J B (g + 1)).zero_mem
  add_mem' := fun hx hy g => by rw [map_add]; exact (gradeSpace J B (g + 1)).add_mem (hx g) (hy g)
  smul_mem' := fun c _ hx g => by rw [map_smul]; exact (gradeSpace J B (g + 1)).smul_mem c (hx g)

theorem isClosed_gradedSubmodule (J B : HalfLine →L[ℂ] HalfLine) :
    IsClosed (gradedSubmodule J B : Set GradedAmbient) := by
  have heq : (gradedSubmodule J B : Set GradedAmbient) =
      ⋂ g : ℕ, (gradeSlice g) ⁻¹' (gradeSpace J B (g + 1) : Set HalfLine) := by
    ext h
    simp [gradedSubmodule]
  rw [heq]
  exact isClosed_iInter fun g => (isClosed_gradeSpace J B (g + 1)).preimage (gradeSlice g).continuous

/-- The complete complex Hilbert space `ℰ` carrying the multiplicity-lifted operator `X`. -/
abbrev GradedSpace (J B : HalfLine →L[ℂ] HalfLine) : Type :=
  ↥(gradedSubmodule J B)

instance instCompleteSpaceGradedSpace (J B : HalfLine →L[ℂ] HalfLine) :
    CompleteSpace (GradedSpace J B) :=
  (isClosed_gradedSubmodule J B).completeSpace_coe

/-- Coordinatewise application of `J` on every grade slice of `GradedAmbient`. -/
noncomputable def gradedApply (J : HalfLine →L[ℂ] HalfLine) :
    GradedAmbient →L[ℂ] GradedAmbient :=
  LinearMap.mkContinuous
    { toFun := fun h =>
        ⟨fun p => J (gradeSlice p.1 h) p.2, by
          apply memℓp_two_of_summable_sq
          have hs_g : Summable (fun g : ℕ => ‖gradeSlice g h‖ ^ 2) := by
            have hs : Summable (fun p : ℕ × ℕ => ‖h p‖ ^ 2) := by
              simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp h)
            have houter_h : Summable (fun g : ℕ => ∑' k : ℕ, ‖h (g, k)‖ ^ 2) :=
              ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp hs).2
            exact houter_h.congr fun g => (lp_norm_sq_eq_tsum (gradeSlice g h)).symm
          have hslice_summ : ∀ g : ℕ, Summable (fun k : ℕ => ‖J (gradeSlice g h) k‖ ^ 2) := fun g => by
            simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
              (lp.memℓp (J (gradeSlice g h)))
          have houter : Summable (fun g : ℕ => ∑' k : ℕ, ‖J (gradeSlice g h) k‖ ^ 2) := by
            refine Summable.of_nonneg_of_le (fun g => tsum_nonneg fun _ => sq_nonneg _)
              (fun g => ?_) (hs_g.mul_left (‖J‖ ^ 2))
            rw [← lp_norm_sq_eq_tsum (J (gradeSlice g h))]
            have hle := J.le_opNorm (gradeSlice g h)
            have hsq : ‖J (gradeSlice g h)‖ ^ 2 ≤ (‖J‖ * ‖gradeSlice g h‖) ^ 2 := by
              nlinarith [norm_nonneg (J (gradeSlice g h)), mul_nonneg (norm_nonneg J) (norm_nonneg (gradeSlice g h))]
            rwa [mul_pow] at hsq
          exact (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨hslice_summ, houter⟩⟩
      map_add' := fun x y => by
        ext ⟨g, k⟩
        change J (gradeSlice g (x + y)) k = J (gradeSlice g x) k + J (gradeSlice g y) k
        rw [map_add, map_add, lp.coeFn_add, Pi.add_apply]
      map_smul' := fun c x => by
        ext ⟨g, k⟩
        change J (gradeSlice g (c • x)) k = c * J (gradeSlice g x) k
        rw [map_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] }
    ‖J‖
    (fun h => by
      refine lp_norm_le_of_tsum_sq_le (norm_nonneg J) ?_
      have hs_h : Summable (fun p : ℕ × ℕ => ‖h p‖ ^ 2) := by
        simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp h)
      have hs_out : Summable (fun p : ℕ × ℕ => ‖J (gradeSlice p.1 h) p.2‖ ^ 2) := by
        have houter_h : Summable (fun g : ℕ => ∑' k : ℕ, ‖h (g, k)‖ ^ 2) :=
          ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp hs_h).2
        have hs_g : Summable (fun g : ℕ => ‖gradeSlice g h‖ ^ 2) :=
          houter_h.congr fun g => (lp_norm_sq_eq_tsum (gradeSlice g h)).symm
        have hslice_summ : ∀ g : ℕ, Summable (fun k : ℕ => ‖J (gradeSlice g h) k‖ ^ 2) := fun g => by
          simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
            (lp.memℓp (J (gradeSlice g h)))
        have houter : Summable (fun g : ℕ => ∑' k : ℕ, ‖J (gradeSlice g h) k‖ ^ 2) := by
          refine Summable.of_nonneg_of_le (fun g => tsum_nonneg fun _ => sq_nonneg _)
            (fun g => ?_) (hs_g.mul_left (‖J‖ ^ 2))
          rw [← lp_norm_sq_eq_tsum (J (gradeSlice g h))]
          have hle := J.le_opNorm (gradeSlice g h)
          have hsq : ‖J (gradeSlice g h)‖ ^ 2 ≤ (‖J‖ * ‖gradeSlice g h‖) ^ 2 := by
            nlinarith [norm_nonneg (J (gradeSlice g h)), mul_nonneg (norm_nonneg J) (norm_nonneg (gradeSlice g h))]
          rwa [mul_pow] at hsq
        exact (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨hslice_summ, houter⟩
      change ∑' p : ℕ × ℕ, ‖J (gradeSlice p.1 h) p.2‖ ^ 2 ≤ ‖J‖ ^ 2 * ∑' p : ℕ × ℕ, ‖h p‖ ^ 2
      rw [hs_out.tsum_prod, hs_h.tsum_prod, ← tsum_mul_left]
      have hsumm1 : Summable (fun g : ℕ => ∑' k : ℕ, ‖J (gradeSlice g h) k‖ ^ 2) :=
        ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp hs_out).2
      have hsumm2 : Summable (fun g : ℕ => ‖J‖ ^ 2 * ∑' k : ℕ, ‖h (g, k)‖ ^ 2) :=
        (((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp hs_h).2).mul_left (‖J‖ ^ 2)
      refine Summable.tsum_le_tsum (fun g => ?_) hsumm1 hsumm2
      have hsq_slice : ∑' k : ℕ, ‖h (g, k)‖ ^ 2 = ‖gradeSlice g h‖ ^ 2 :=
        (lp_norm_sq_eq_tsum (gradeSlice g h)).symm
      rw [← lp_norm_sq_eq_tsum (J (gradeSlice g h)), hsq_slice]
      have hle := J.le_opNorm (gradeSlice g h)
      have hsq : ‖J (gradeSlice g h)‖ ^ 2 ≤ (‖J‖ * ‖gradeSlice g h‖) ^ 2 := by
        nlinarith [norm_nonneg (J (gradeSlice g h)), mul_nonneg (norm_nonneg J) (norm_nonneg (gradeSlice g h))]
      rwa [mul_pow] at hsq)

@[simp]
theorem gradedApply_apply (J : HalfLine →L[ℂ] HalfLine) (h : GradedAmbient) (p : ℕ × ℕ) :
    gradedApply J h p = J (gradeSlice p.1 h) p.2 :=
  rfl

@[simp]
theorem gradeSlice_gradedApply (J : HalfLine →L[ℂ] HalfLine) (g : ℕ) (h : GradedAmbient) :
    gradeSlice g (gradedApply J h) = J (gradeSlice g h) := by
  ext k
  rfl

theorem norm_gradedApply_le (J : HalfLine →L[ℂ] HalfLine) :
    ‖gradedApply J‖ ≤ ‖J‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg J) _

theorem gradedApply_isSelfAdjoint {J : HalfLine →L[ℂ] HalfLine} (hJ : IsSelfAdjoint J) :
    IsSelfAdjoint (gradedApply J) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hJ ⊢
  intro x y
  let Ax : GradedAmbient := gradedApply J x
  let Ay : GradedAmbient := gradedApply J y
  change ⟪Ax, y⟫_ℂ = ⟪x, Ay⟫_ℂ
  rw [lp.inner_eq_tsum (𝕜 := ℂ), lp.inner_eq_tsum (𝕜 := ℂ)]
  have hs1 : Summable (fun p : ℕ × ℕ => ⟪Ax p, y p⟫_ℂ) := lp.summable_inner (𝕜 := ℂ) Ax y
  have hs2 : Summable (fun p : ℕ × ℕ => ⟪x p, Ay p⟫_ℂ) := lp.summable_inner (𝕜 := ℂ) x Ay
  rw [hs1.tsum_prod, hs2.tsum_prod]
  refine tsum_congr fun g => ?_
  have h1 : (∑' k : ℕ, ⟪Ax (g, k), y (g, k)⟫_ℂ) = ⟪J (gradeSlice g x), gradeSlice g y⟫_ℂ :=
    (lp.inner_eq_tsum (𝕜 := ℂ) (J (gradeSlice g x)) (gradeSlice g y)).symm
  have h2 : (∑' k : ℕ, ⟪x (g, k), Ay (g, k)⟫_ℂ) = ⟪gradeSlice g x, J (gradeSlice g y)⟫_ℂ :=
    (lp.inner_eq_tsum (𝕜 := ℂ) (gradeSlice g x) (J (gradeSlice g y))).symm
  rw [h1, h2]
  exact hJ (gradeSlice g x) (gradeSlice g y)

/-- Compression of coordinatewise `J` to the closed graded Hilbert space `ℰ`:
`X = ι† ∘L (gradedApply J) ∘L ι`, where `ι : ℰ →L[ℂ] GradedAmbient` is the inclusion. -/
noncomputable def gradedX (J B : HalfLine →L[ℂ] HalfLine) :
    GradedSpace J B →L[ℂ] GradedSpace J B :=
  let ι : GradedSpace J B →L[ℂ] GradedAmbient := (gradedSubmodule J B).subtypeL
  (ContinuousLinearMap.adjoint ι).comp ((gradedApply J).comp ι)

theorem norm_gradedX_le (J B : HalfLine →L[ℂ] HalfLine) :
    ‖gradedX J B‖ ≤ ‖J‖ := by
  let ι : GradedSpace J B →L[ℂ] GradedAmbient := (gradedSubmodule J B).subtypeL
  have hι : ‖ι‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp [ι]
  have hadj : ‖ContinuousLinearMap.adjoint ι‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact hι
  calc
    ‖gradedX J B‖ ≤ ‖ContinuousLinearMap.adjoint ι‖ * ‖(gradedApply J).comp ι‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖gradedApply J‖ * ‖ι‖) :=
      mul_le_mul hadj (ContinuousLinearMap.opNorm_comp_le _ _)
        (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
    _ ≤ 1 * (‖J‖ * 1) := by
      rw [one_mul, one_mul]
      exact mul_le_mul (norm_gradedApply_le J) hι
        (ContinuousLinearMap.opNorm_nonneg _) (norm_nonneg J)
    _ = ‖J‖ := by ring

theorem gradedX_isSelfAdjoint {J : HalfLine →L[ℂ] HalfLine} (hJ : IsSelfAdjoint J)
    (B : HalfLine →L[ℂ] HalfLine) :
    IsSelfAdjoint (gradedX J B) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, gradedX,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint,
    ← ContinuousLinearMap.star_eq_adjoint, (gradedApply_isSelfAdjoint hJ).star_eq,
    ContinuousLinearMap.comp_assoc]

/-- When `J` preserves every grade space `E_{g+1}`, `gradedX J B` acts as exact restriction. -/
theorem gradedX_coe_of_invariant {J B : HalfLine →L[ℂ] HalfLine}
    (hinv : ∀ g : ℕ, ∀ v ∈ gradeSpace J B (g + 1), J v ∈ gradeSpace J B (g + 1))
    (h : GradedSpace J B) :
    ((gradedX J B h : GradedSpace J B) : GradedAmbient) = gradedApply J h.1 := by
  have hmem : gradedApply J h.1 ∈ gradedSubmodule J B := fun g => by
    rw [gradeSlice_gradedApply]
    exact hinv g (gradeSlice g h.1) (h.2 g)
  let y : GradedSpace J B := ⟨gradedApply J h.1, hmem⟩
  have heq : gradedX J B h = y := by
    apply ext_inner_right ℂ
    intro z
    let ι : GradedSpace J B →L[ℂ] GradedAmbient := (gradedSubmodule J B).subtypeL
    change ⟪ContinuousLinearMap.adjoint ι (gradedApply J (ι h)), z⟫_ℂ = ⟪y, z⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl
  rw [heq]

/-- Half-spectrum compact operator `K_0 = X (I - 3X/4)⁻¹` on `GradedSpace J B`.
Uses `Ring.inverse` so the definition is total; when `‖J‖ < 1`, `I - 3X/4` is a unit. -/
noncomputable def gradedK0 (J B : HalfLine →L[ℂ] HalfLine) :
    GradedSpace J B →L[ℂ] GradedSpace J B :=
  (gradedX J B).comp (Ring.inverse (1 - ((3 / 4 : ℝ) : ℂ) • gradedX J B))

theorem isUnit_one_sub_three_fourths_gradedX {J B : HalfLine →L[ℂ] HalfLine} (hJ : ‖J‖ < 1) :
    IsUnit (1 - ((3 / 4 : ℝ) : ℂ) • gradedX J B) := by
  have hlt : ‖((3 / 4 : ℝ) : ℂ) • gradedX J B‖ < 1 := by
    have hsmul : ‖((3 / 4 : ℝ) : ℂ) • gradedX J B‖ ≤ ‖((3 / 4 : ℝ) : ℂ)‖ * ‖gradedX J B‖ :=
      ContinuousLinearMap.opNorm_smul_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)] at hsmul
    have hX := norm_gradedX_le J B
    linarith [norm_nonneg J]
  exact (Units.oneSub (R := GradedSpace J B →L[ℂ] GradedSpace J B) _ hlt).isUnit

theorem gradedK0_mul_denom {J B : HalfLine →L[ℂ] HalfLine} (hJ : ‖J‖ < 1) :
    (gradedK0 J B).comp (1 - ((3 / 4 : ℝ) : ℂ) • gradedX J B) = gradedX J B := by
  have hu := isUnit_one_sub_three_fourths_gradedX (B := B) hJ
  change gradedX J B * Ring.inverse (1 - ((3 / 4 : ℝ) : ℂ) • gradedX J B) *
      (1 - ((3 / 4 : ℝ) : ℂ) • gradedX J B) = gradedX J B
  rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]

theorem denom_mul_gradedK0 {J B : HalfLine →L[ℂ] HalfLine} (hJ : ‖J‖ < 1) :
    (1 - ((3 / 4 : ℝ) : ℂ) • gradedX J B).comp (gradedK0 J B) = gradedX J B := by
  have hu := isUnit_one_sub_three_fourths_gradedX (B := B) hJ
  have hcomm : (1 - ((3 / 4 : ℝ) : ℂ) • gradedX J B) * gradedX J B =
      gradedX J B * (1 - ((3 / 4 : ℝ) : ℂ) • gradedX J B) := by
    ext v
    simp [map_sub, map_smul]
  change (1 - ((3 / 4 : ℝ) : ℂ) • gradedX J B) *
      (gradedX J B * Ring.inverse (1 - ((3 / 4 : ℝ) : ℂ) • gradedX J B)) = gradedX J B
  rw [← mul_assoc, hcomm, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

/-- Doubled Hilbert space `ℰ ⊕₂ ℰ` (`WithLp 2`, inner product sum). -/
abbrev DoubledSpace (J B : HalfLine →L[ℂ] HalfLine) : Type :=
  WithLp 2 (GradedSpace J B × GradedSpace J B)

/-- Block-diagonal doubling `T ⊕ T` on `WithLp 2 (E × E)`. -/
noncomputable def doubleOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E) :=
  LinearMap.mkContinuous
    { toFun := fun p => WithLp.toLp 2 (T (WithLp.ofLp p).1, T (WithLp.ofLp p).2)
      map_add' := fun p q => by
        apply WithLp.ofLp_injective 2
        ext <;> simp [map_add]
      map_smul' := fun c p => by
        apply WithLp.ofLp_injective 2
        ext <;> simp [map_smul] }
    ‖T‖
    (fun p => by
      change ‖WithLp.toLp 2 (T (WithLp.ofLp p).1, T (WithLp.ofLp p).2)‖ ≤ ‖T‖ * ‖p‖
      have hsq : ‖WithLp.toLp 2 (T (WithLp.ofLp p).1, T (WithLp.ofLp p).2)‖ ^ 2 ≤
          (‖T‖ * ‖p‖) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2, mul_add]
        have h1 : ‖T p.fst‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖p.fst‖ ^ 2 := by
          have := T.le_opNorm p.fst
          nlinarith [norm_nonneg (T p.fst), mul_nonneg (norm_nonneg T) (norm_nonneg p.fst)]
        have h2 : ‖T p.snd‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖p.snd‖ ^ 2 := by
          have := T.le_opNorm p.snd
          nlinarith [norm_nonneg (T p.snd), mul_nonneg (norm_nonneg T) (norm_nonneg p.snd)]
        have hf1 : (WithLp.toLp 2 (T (WithLp.ofLp p).1, T (WithLp.ofLp p).2)).fst = T p.fst := rfl
        have hf2 : (WithLp.toLp 2 (T (WithLp.ofLp p).1, T (WithLp.ofLp p).2)).snd = T p.snd := rfl
        rw [hf1, hf2]
        linarith
      nlinarith [norm_nonneg (WithLp.toLp 2 (T (WithLp.ofLp p).1, T (WithLp.ofLp p).2)),
        mul_nonneg (norm_nonneg T) (norm_nonneg p)])

@[simp]
theorem doubleOp_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (p : WithLp 2 (E × E)) :
    WithLp.ofLp (doubleOp T p) = (T (WithLp.ofLp p).1, T (WithLp.ofLp p).2) :=
  rfl

/-- Intrinsic doubled compact operator `K(m) = K_0(m) ⊕ K_0(m)` for any raw moment sequence `m`. -/
noncomputable def primeJacobiCompactOp (m : ℕ → ℝ) :
    DoubledSpace (primeJacobiJ m) (primeJacobiB m) →L[ℂ] DoubledSpace (primeJacobiJ m) (primeJacobiB m) :=
  doubleOp (gradedK0 (primeJacobiJ m) (primeJacobiB m))

/-- The concrete intrinsic Hilbert space of the prime-side PrimeJacobi operator. -/
abbrev primeJacobiSpace : Type :=
  DoubledSpace (primeJacobiJ primeJacobiMoment) (primeJacobiB primeJacobiMoment)

/-- **The Concrete Intrinsic Prime-Side Jacobi Compact Resolvent Operator (PrimeJacobi §2.4).**
Constructed purely from finite von Mangoldt prime sums, `Complex.digamma`, continued-fraction
pivots with running trace budget, commutator averaging, and square-root-free closed grade
spaces — with zero `riemannZeta`, `LSeries`, `RiemannHypothesis`, or `CDIndex` dependencies. -/
noncomputable def primeJacobiCompact : primeJacobiSpace →L[ℂ] primeJacobiSpace :=
  primeJacobiCompactOp primeJacobiMoment

end GradedOperator

/-! ### Section 6: Strict `#hp_natural` Dependency Verification -/

#hp_natural primeJacobiG
#hp_natural primeJacobiMoment
#hp_natural cappedB
#hp_natural primeJacobiL0
#hp_natural primeJacobiJ
#hp_natural primeJacobiB
#hp_natural gradeSpace
#hp_natural gradedX
#hp_natural gradedK0
#hp_natural primeJacobiCompactOp
#hp_natural primeJacobiCompact

end HilbertPolya.PrimeJacobi
