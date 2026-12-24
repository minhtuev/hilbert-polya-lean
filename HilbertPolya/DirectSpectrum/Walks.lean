/-
Finite nearest-neighbour walks imply the exact row recurrence of PrimeJacobi.
a j labels the edge between j and j+1, starting with a 0.
-/
import HilbertPolya.PrimeJacobi.CompactOperator

/-!
# `HilbertPolya.DirectSpectrum.Walks`

First-return nearest-neighbor lattice walks and their Stieltjes continued-fraction recurrence.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace HilbertPolya.DirectSpectrum
open PrimeJacobi

noncomputable def walk (a : ℕ → ℝ) (j : ℕ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | n+1, 0 => a j * walk a j n 1
  | n+1, k+1 => a (j+k) * walk a j n k + a (j+k+1) * walk a j n (k+2)

variable (a : ℕ → ℝ) (j : ℕ)

lemma walk_start (k : ℕ) : walk a j 0 k = if k = 0 then 1 else 0 := by
  rw [walk]

lemma walk_floor (n : ℕ) : walk a j (n+1) 0 = a j * walk a j n 1 := by
  rw [walk]

lemma walk_up (n k : ℕ) :
    walk a j (n+1) (k+1) =
       a (j+k) * walk a j n k + a (j+k+1) * walk a j n (k+2) := by
  rw [walk]

lemma walk_other_parity (n k : ℕ) (h : (n+k)%2 = 1) : walk a j n k = 0 := by
  induction n generalizing k with
  | zero => simp [walk, show k ≠ 0 by omega]
  | succ n ih =>
    cases k with
    | zero => rw [walk,ih 1 (by omega),mul_zero]
    | succ k =>
      rw [walk,ih k (by omega),ih (k+2) (by omega),mul_zero,mul_zero,add_zero]

/-- Partition by the last departure from the floor. The remaining walk has
floor j+1 and arbitrary endpoint k steps higher. -/
theorem walk_depart (n k : ℕ) :
    walk a j (n+1) (k+1) =
      a j * ∑ i ∈ Finset.range (n+1), walk a j (n-i) 0 * walk a (j+1) i k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [walk]
    | succ k => simp [walk]
  | succ n ih =>
    have carry (m l : ℕ) (x : ℝ) : walk a j m 0 * (a l * x) =
        a l * (walk a j m 0 * x) := mul_left_comm _ _ _
    rw [Finset.sum_range_succ' _ (n+1)]
    simp only [Nat.add_sub_add_right,Nat.sub_zero]
    cases k with
    | zero =>
      rw [walk_up a j (n+1) 0, Nat.add_zero, ih 1]
      simp only [walk_start, if_true, mul_one, walk_floor a (j+1)]
      simp_rw [carry]
      rw [← Finset.mul_sum]
      ring
    | succ k =>
      rw [walk_up a j (n+1) (k+1), ih k, ih (k+2)]
      simp only [walk_start, Nat.succ_ne_zero, if_false, mul_zero, add_zero,
        walk_up a (j+1), show j+1+k = j+(k+1) by omega]
      simp_rw [mul_add, carry]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring

private lemma range_even (f : ℕ → ℝ) (h : ∀ i, f (2*i+1) = 0) (n : ℕ) :
    ∑ i ∈ Finset.range (2*n+1), f i = ∑ i ∈ Finset.range (n+1), f (2*i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, h n, add_zero, ih, Finset.sum_range_succ (n := n+1)]
    rw [show 2*n+1+1 = 2*(n+1) by omega]

noncomputable def walkRow (a : ℕ → ℝ) (j n : ℕ) : ℝ := walk a j (2*n) 0

lemma walkRow_zero : walkRow a j 0 = 1 := by simp [walkRow,walk]
lemma walkRow_one : walkRow a j 1 = (a j)^2 := by
  norm_num [walkRow,walk]
  <;> ring

theorem walkRow_recur (n : ℕ) :
    walkRow a j (n+1) =
      walkRow a j 1 * ∑ i ∈ Finset.range (n+1), walkRow a j (n-i) * walkRow a (j+1) i := by
  rw [walkRow_one]
  unfold walkRow
  rw [show 2*(n+1) = 2*n+1+1 by omega, walk_floor, walk_depart a j (2*n) 0]
  rw [range_even (fun i => walk a j (2*n-i) 0 * walk a (j+1) i 0)
    (fun i => by rw [walk_other_parity a (j+1) (2*i+1) 0 (by omega), mul_zero])]
  simp_rw [Nat.mul_sub]
  ring

lemma walkRow_step (ha : 0 < a j) : walkRow a (j+1) = cfStepRow (walkRow a j) :=
  cfStepRow_unique (walkRow_zero a j) (by rw [walkRow_one]; positivity) (walkRow_recur a j)

theorem pivot_of_walk {m : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hm : cfInitRow m = walkRow a 0) :
    cfPivot m j = (a j)^2 := by
  have h : cfRow m j = walkRow a j := by
    induction j with
    | zero => exact hm
    | succ k ih => rw [cfRow,ih,← walkRow_step a k (ha k)]
  rw [cfPivot, h, walkRow_one]

theorem cap_of_walk {m : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hm : cfInitRow m = walkRow a 0)
    (hs : ∀ N : ℕ, ∑ i ∈ Finset.range N, (a i)^2 ≤ cfBudget m) :
    cappedB m j = (a j)^2 := by
  have hp := fun i => pivot_of_walk a i ha hm
  have hpos : ∀ i, 0 ≤ cfPivot m i := fun i => by rw [hp]; positivity
  have hsum : ∀ N, ∑ i ∈ Finset.range N, cfPivot m i ≤ cfBudget m := by
    intro N
    simpa only [hp] using hs N
  exact (cappedB_eq_of_nonneg_of_sum_le hpos hsum j).trans (hp j)

#print axioms walkRow_recur
#print axioms cap_of_walk

end HilbertPolya.DirectSpectrum
