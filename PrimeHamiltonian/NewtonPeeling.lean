import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Newton Determinant Recurrence, Peeling & Binomial Translation (`PrimeHamiltonian`, Lemma 3.1)

This module formalizes the core algebraic engine of Section 3 (Lemma 3.1, Newton peeling) in
*A Banded Prime-Form Hilbert–Pólya Operator as a Spectral Corollary of the Riemann Hypothesis*:
1. The real Newton determinant recurrence
   `α_0 = 1`, `(n + 1) α_{n+1} = - ∑_{j=0}^n α_j m_{n-j}`.
2. Formal division by `(1 - q w)`, defined by `peelCoeff q a n = ∑_{j=0}^n q^{n-j} a_j`,
   satisfies the exact algebraic shift theorem:
   `peelCoeff q (newtonCoeff m) = newtonCoeff (fun k => m k - q ^ (k + 1))`.
3. The binomial translation operator `T_s` on polynomial/truncated-series coefficients
   satisfies the exact inversion identity `T_{-s} (T_s a) = a`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace PrimeHamiltonian.NewtonPeeling

/-- Real Newton determinant recurrence `α_0 = 1`, `(n+1) α_{n+1} = -∑_{j=0}^n α_j m_{n-j}`. -/
noncomputable def newtonCoeff (m : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
      -(((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ j : Fin (n + 1), newtonCoeff m j.val * m (n - j.val))

@[simp]
lemma newtonCoeff_zero (m : ℕ → ℝ) : newtonCoeff m 0 = 1 := by
  rw [newtonCoeff]

/-- The defining recurrence `(n + 1) * α_{n+1} = -∑_{j=0}^n α_j m_{n-j}`. -/
lemma newtonCoeff_succ_mul (m : ℕ → ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * newtonCoeff m (n + 1) =
      - ∑ j ∈ Finset.range (n + 1), newtonCoeff m j * m (n - j) := by
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [newtonCoeff]
  have hsum : (∑ j : Fin (n + 1), newtonCoeff m j.val * m (n - j.val)) =
      ∑ j ∈ Finset.range (n + 1), newtonCoeff m j * m (n - j) :=
    Fin.sum_univ_eq_sum_range (fun j => newtonCoeff m j * m (n - j)) (n + 1)
  rw [hsum]
  simp only [mul_neg, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- Formal quotient coefficients of `A(w) / (1 - q w)`: `C_n = ∑_{j=0}^n q^{n-j} A_j`. -/
def peelCoeff (q : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), q ^ (n - j) * a j

@[simp]
lemma peelCoeff_zero (q : ℝ) (a : ℕ → ℝ) : peelCoeff q a 0 = a 0 := by
  simp [peelCoeff]

/-- Step relation `C_{n+1} = q C_n + A_{n+1}` (equivalently `A(w) = (1 - q w) C(w)`). -/
lemma peelCoeff_succ (q : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    peelCoeff q a (n + 1) = q * peelCoeff q a n + a (n + 1) := by
  unfold peelCoeff
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : n + 1 - j = (n - j) + 1 := by omega
  rw [hsub, pow_succ', mul_assoc]

/-- Inversion relation `A_{n+1} = C_{n+1} - q C_n`. -/
lemma sub_q_mul_peelCoeff (q : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    peelCoeff q a (n + 1) - q * peelCoeff q a n = a (n + 1) := by
  linarith [peelCoeff_succ q a n]

/--
**Newton Peeling Shift Theorem (`PrimeHamiltonian`, Lemma 3.1 core):**
Dividing the Newton determinant series of `m` by `(1 - q w)` yields the exact Newton
determinant series of the peeled input sequence `k ↦ m k - q ^ (k + 1)`.
-/
theorem peelCoeff_newton_shift (q : ℝ) (m : ℕ → ℝ) (n : ℕ) :
    peelCoeff q (newtonCoeff m) n = newtonCoeff (fun k => m k - q ^ (k + 1)) n := by
  induction n using Nat.strong_induction_on with
  | ind N ih =>
    cases N with
    | zero => simp
    | succ n =>
      -- Show both sides satisfy the exact same `(n+1)`-scaled recurrence.
      have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hpos
      rw [newtonCoeff_succ_mul]
      set a : ℕ → ℝ := newtonCoeff m
      set c : ℕ → ℝ := peelCoeff q a
      -- By IH, for every `j ≤ n`, `newtonCoeff m' j = c j`.
      have hih_sum :
          ∑ j ∈ Finset.range (n + 1), newtonCoeff (fun k => m k - q ^ (k + 1)) j * (m (n - j) - q ^ (n - j + 1)) =
            ∑ j ∈ Finset.range (n + 1), c j * (m (n - j) - q ^ (n - j + 1)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hlt : j < n + 1 := Finset.mem_range.mp hj
        rw [ih j hlt]
      rw [hih_sum]
      -- Expand `(n + 1) c (n + 1) = (n + 1) q c n + (n + 1) a (n + 1)`
      have hstep : ((n + 1 : ℕ) : ℝ) * c (n + 1) =
          q * (((n : ℝ) * c n) + c n) + ((n + 1 : ℕ) : ℝ) * a (n + 1) := by
        have hc : c (n + 1) = q * c n + a (n + 1) := peelCoeff_succ q a n
        rw [hc]
        push_cast
        ring
      rw [hstep, newtonCoeff_succ_mul m n]
      -- Use IH on `n * c n`:
      have hncn : (n : ℝ) * c n =
          - ∑ j ∈ Finset.range n, c j * (m (n - 1 - j) - q ^ (n - 1 - j + 1)) := by
        cases n with
        | zero => simp
        | succ k =>
          have hk : k + 1 < k + 2 := by omega
          rw [ih (k + 1) hk]
          have hrec := newtonCoeff_succ_mul (fun r => m r - q ^ (r + 1)) k
          rw [hrec]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjlt : j < k + 2 := by
            have := Finset.mem_range.mp hj
            omega
          rw [ih j hjlt]
          simp
      rw [hncn]
      -- Now it suffices to prove the pure algebraic identity relating the two finite sums:
      -- `a j = c j - q c (j - 1)` for `j ≥ 1` and `a 0 = c 0`.
      have hsum_a :
          ∑ j ∈ Finset.range (n + 1), a j * m (n - j) =
            (∑ j ∈ Finset.range (n + 1), c j * m (n - j)) -
              q * ∑ j ∈ Finset.range n, c j * m (n - 1 - j) := by
        rw [Finset.sum_range_succ']
        have h1 : ∑ j ∈ Finset.range n, a (j + 1) * m (n - (j + 1)) =
            (∑ j ∈ Finset.range n, c (j + 1) * m (n - (j + 1))) -
              q * ∑ j ∈ Finset.range n, c j * m (n - 1 - j) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsub : n - (j + 1) = n - 1 - j := by omega
          rw [hsub, ← sub_q_mul_peelCoeff q a j]
          ring
        rw [h1, Finset.sum_range_succ' (fun j => c j * m (n - j)) n]
        have ha0 : a 0 = c 0 := by simp [a, c]
        rw [ha0]
        ring
      have hsum_q :
          ∑ j ∈ Finset.range (n + 1), c j * q ^ (n - j + 1) =
            q * c n + q * ∑ j ∈ Finset.range n, c j * q ^ (n - 1 - j + 1) := by
        rw [Finset.sum_range_succ, Nat.sub_self, zero_add, pow_one, add_comm]
        congr 1
        · ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjn : j < n := Finset.mem_range.mp hj
          have hexp : n - j + 1 = (n - 1 - j + 1) + 1 := by omega
          rw [hexp, pow_succ']
          ring
      have hsplit1 :
          ∑ j ∈ Finset.range (n + 1), c j * (m (n - j) - q ^ (n - j + 1)) =
            (∑ j ∈ Finset.range (n + 1), c j * m (n - j)) -
              ∑ j ∈ Finset.range (n + 1), c j * q ^ (n - j + 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => mul_sub _ _ _
      have hsplit2 :
          ∑ j ∈ Finset.range n, c j * (m (n - 1 - j) - q ^ (n - 1 - j + 1)) =
            (∑ j ∈ Finset.range n, c j * m (n - 1 - j)) -
              ∑ j ∈ Finset.range n, c j * q ^ (n - 1 - j + 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => mul_sub _ _ _
      rw [hsum_a, hsplit1, hsplit2, hsum_q]
      ring

/-- Binomial coefficient translation operator `T_s` on degree-`≤ N` coefficients:
`(T_s a)_k = ∑_{j=k}^N C(j, k) s^{j-k} a_j` (corresponding to `P(x + s)`). -/
def translateCoeff (N : ℕ) (s : ℝ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc k N, (Nat.choose j k : ℝ) * s ^ (j - k) * a j

/--
**Binomial Translation Group Law (`PrimeHamiltonian`, Section 3):**
`T_t (T_s a) = T_{s + t} a` on coefficients of degree `≤ N`.
-/
theorem translateCoeff_comp (N : ℕ) (s t : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    translateCoeff N t (translateCoeff N s a) k = translateCoeff N (s + t) a k := by
  unfold translateCoeff
  have h1 :
      ∑ r ∈ Finset.Icc k N, (Nat.choose r k : ℝ) * t ^ (r - k) *
          (∑ j ∈ Finset.Icc r N, (Nat.choose j r : ℝ) * s ^ (j - r) * a j) =
        ∑ r ∈ Finset.Icc k N, ∑ j ∈ Finset.Icc k N,
          if r ≤ j then
            (Nat.choose r k : ℝ) * t ^ (r - k) * ((Nat.choose j r : ℝ) * s ^ (j - r) * a j)
          else 0 := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mul_sum]
    have hkr : k ≤ r := (Finset.mem_Icc.mp hr).1
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_Icc, Finset.mem_filter]
    omega
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hkj : k ≤ j := (Finset.mem_Icc.mp hj).1
  have hjN : j ≤ N := (Finset.mem_Icc.mp hj).2
  have hfilter :
      (∑ r ∈ Finset.Icc k N,
        if r ≤ j then
          (Nat.choose r k : ℝ) * t ^ (r - k) * ((Nat.choose j r : ℝ) * s ^ (j - r) * a j)
        else 0) =
      ∑ r ∈ Finset.Icc k j,
        (Nat.choose j k : ℝ) * (Nat.choose (j - k) (r - k) : ℝ) *
          (t ^ (r - k) * s ^ ((j - k) - (r - k))) * a j := by
    rw [← Finset.sum_filter]
    have hset : Finset.filter (fun r => r ≤ j) (Finset.Icc k N) = Finset.Icc k j := by
      ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hset]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hkr : k ≤ r := (Finset.mem_Icc.mp hr).1
    have hrj : r ≤ j := (Finset.mem_Icc.mp hr).2
    have hchoose : Nat.choose j r * Nat.choose r k = Nat.choose j k * Nat.choose (j - k) (r - k) :=
      Nat.choose_mul (n := j) hkr
    have hchooseR : (Nat.choose j r : ℝ) * (Nat.choose r k : ℝ) =
        (Nat.choose j k : ℝ) * (Nat.choose (j - k) (r - k) : ℝ) := by
      exact_mod_cast hchoose
    have hexp : j - r = (j - k) - (r - k) := by omega
    rw [hexp]
    calc
      (Nat.choose r k : ℝ) * t ^ (r - k) * ((Nat.choose j r : ℝ) * s ^ ((j - k) - (r - k)) * a j)
          = ((Nat.choose j r : ℝ) * (Nat.choose r k : ℝ)) *
              (t ^ (r - k) * s ^ ((j - k) - (r - k))) * a j := by ring
      _ = (Nat.choose j k : ℝ) * (Nat.choose (j - k) (r - k) : ℝ) *
              (t ^ (r - k) * s ^ ((j - k) - (r - k))) * a j := by rw [hchooseR]
  rw [hfilter]
  -- Factor out `C(j, k)` and `a j`, and apply the binomial theorem to `(t + s)^(j - k)`:
  have hfactor :
      (∑ r ∈ Finset.Icc k j,
        (Nat.choose j k : ℝ) * (Nat.choose (j - k) (r - k) : ℝ) *
          (t ^ (r - k) * s ^ ((j - k) - (r - k))) * a j) =
      (Nat.choose j k : ℝ) *
        (∑ u ∈ Finset.range (j - k + 1),
          (Nat.choose (j - k) u : ℝ) * t ^ u * s ^ (j - k - u)) * a j := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_bij (fun r _ => r - k) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      simp only [Finset.mem_range]; omega
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [Finset.mem_Icc] at hr₁ hr₂; omega
    · intro u hu
      simp only [Finset.mem_range] at hu
      refine ⟨u + k, ?_, by omega⟩
      simp only [Finset.mem_Icc]; omega
    · intro r _
      ring
  rw [hfactor]
  have hbinom :
      ∑ u ∈ Finset.range (j - k + 1), (Nat.choose (j - k) u : ℝ) * t ^ u * s ^ (j - k - u) =
        (t + s) ^ (j - k) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [hbinom, add_comm t s]

/-- **Exact Inversion `T_{-s} (T_s a) = a` (`PrimeHamiltonian`, Section 3).** -/
theorem translateCoeff_neg_comp (N : ℕ) (s : ℝ) (a : ℕ → ℝ) {k : ℕ} (hk : k ≤ N) :
    translateCoeff N (-s) (translateCoeff N s a) k = a k := by
  rw [translateCoeff_comp N s (-s) a k, add_neg_cancel]
  unfold translateCoeff
  rw [Finset.sum_eq_single k]
  · simp
  · intro j hj hjk
    have hkj : k ≤ j := (Finset.mem_Icc.mp hj).1
    have hne : j - k ≠ 0 := by omega
    simp [zero_pow hne]
  · intro hkmem
    exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩) hkmem

#print axioms peelCoeff_newton_shift
#print axioms translateCoeff_comp
#print axioms translateCoeff_neg_comp

end PrimeHamiltonian.NewtonPeeling
