import PrimeHamiltonian.WaveTraceBridge
import PrimeHamiltonian.WaveTraceConverse
import HilbertPolya.DirectSpectrum.Levels
import HilbertPolya.Analytic.WeilExplicitFormula
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Stagewise Budget, Hausdorff–Bernstein Positivity & Quartet Obstruction (`PrimeHamiltonian`, §§3–5, 8)

This module formalizes four structural theorems from Sections 3, 4, 5, and 8 of
*A Banded Prime-Form Hilbert–Pólya Operator as a Spectral Corollary of the Riemann Hypothesis*:

1. **Exact Stagewise Trace-Norm Budget (`PrimeHamiltonian`, Prop. 5.1, eq. (5.1)):**
   For `stageV m = (16 m + 35) 2^{-m}` and `stageTau n = (32 n + 102) 2^{-n}`, proves the exact
   telescoping identity `stageTau n - stageTau (n + 1) = stageV n` and exact infinite sum
   `HasSum (fun k => stageV (n + k)) (stageTau n)`.
2. **Hausdorff Moment Equivalence & Bernstein Positivity (`PrimeHamiltonian`, Cor. 3.2):**
   With `hausdorffDiff m k ν = ∑_{j=0}^ν (-1)^j C(ν, j) m (k + j)` and the linear moment
   functional `evalMom m p = ∑_k p.coeff k * m k`, proves:
   - `evalMom m (X^k * (1 - X)^ν) = hausdorffDiff m k ν`;
   - If `∀ k ν, 0 ≤ hausdorffDiff m k ν`, then for every function `f : ℝ → ℝ` nonnegative on
     `[0, 1]` and every `n : ℕ`, the `n`-th Bernstein polynomial `B_n f` obeys
     `0 ≤ evalMom m (B_n f)`.
3. **Finite-Trace Quartet Obstruction (`PrimeHamiltonian`, Proposition 8.5):**
   For any finite horizon `K : ℕ`, any `K + 1` distinct positive real levels `t_0, ..., t_K > 0`,
   any strictly positive base weights `a_j > 0`, and ANY prescribed off-line quartet moment
   perturbation `q : Fin (K + 1) → ℝ`, there exists `ε > 0` and strictly positive perturbed
   weights `a'_j > 0` such that
   `∑_j a'_j * t_j^(k + 1) + ε * q k = ∑_j a_j * t_j^(k + 1)` for ALL `0 ≤ k ≤ K`.
   Thus no finite collection of exact trace identities can exclude an off-line zero quartet.
4. **Wired Conditional Equivalence Chain (`PrimeHamiltonian`, Theorem 8.4 core):**
   Connects an eventual global one-sided prime bound (sufficient for the window hypothesis `(P)`)
   through `PrimeRampWindow` → `RiemannHypothesis` → `C_c²(ℝ)` Weil explicit formula & Weil positivity.
   (See `PrimeHamiltonian.BandedPrimeRealization.conditional_chain_from_window` for the direct
   window version starting from `HilbertPolya.PrimeRampWindow`.)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology Polynomial
open scoped BigOperators

namespace PrimeHamiltonian.SpectralEquivalences

section StagewiseBudget

/-- Stagewise trace-norm step budget `v_m = (16 m + 35) 2^{-m}` (`PrimeHamiltonian`, §4.2, eq. (4.7)). -/
noncomputable def stageV (m : ℕ) : ℝ := (16 * (m : ℝ) + 35) * (1 / 2 : ℝ) ^ m

/-- Cumulative stagewise tail budget `τ_n = (32 n + 102) 2^{-n}` (`PrimeHamiltonian`, Prop. 5.1). -/
noncomputable def stageTau (n : ℕ) : ℝ := (32 * (n : ℝ) + 102) * (1 / 2 : ℝ) ^ n

lemma stageV_nonneg (m : ℕ) : 0 ≤ stageV m := by
  unfold stageV; positivity

/-- Exact telescoping identity `τ_n - τ_{n+1} = v_n`. -/
lemma stageTau_sub_succ (n : ℕ) : stageTau n - stageTau (n + 1) = stageV n := by
  unfold stageTau stageV
  rw [pow_succ]
  push_cast
  ring

/-- Exact partial sum `∑_{k < N} v_{n+k} = τ_n - τ_{n+N}`. -/
lemma stageV_partial_sum (n N : ℕ) :
    ∑ k ∈ Finset.range N, stageV (n + k) = stageTau n - stageTau (n + N) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h := stageTau_sub_succ (n + m)
    have heq : n + (m + 1) = n + m + 1 := by omega
    rw [heq]
    linarith

/-- Decay `τ_{n+N} → 0` as `N → ∞`. -/
lemma stageTau_tendsto_zero (n : ℕ) :
    Tendsto (fun N : ℕ => stageTau (n + N)) atTop (nhds 0) := by
  -- Use `((k : ℝ) ≤ (3/2)^k)` via `k * (1/2)^k ≤ (3/4)^k → 0`:
  have hbound : ∀ k : ℕ, (k : ℝ) * (1 / 2 : ℝ) ^ k ≤ 2 * (3 / 4 : ℝ) ^ k := by
    intro k
    have hlin : (k : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ k := by
      induction k with
      | zero => norm_num
      | succ m ih =>
        have hpos : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        rw [pow_succ]
        push_cast
        nlinarith
    calc
      (k : ℝ) * (1 / 2 : ℝ) ^ k ≤ (2 * (3 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hlin (by positivity)
      _ = 2 * ((3 / 2 : ℝ) * (1 / 2 : ℝ)) ^ k := by rw [mul_assoc, ← mul_pow]
      _ = 2 * (3 / 4 : ℝ) ^ k := by norm_num
  have hadd : Tendsto (fun N : ℕ => n + N) atTop atTop :=
    (tendsto_add_atTop_nat n).congr fun N => Nat.add_comm N n
  have h1 : Tendsto (fun N : ℕ => (3 / 4 : ℝ) ^ (n + N)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hadd
  have h2 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ (n + N)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hadd
  have hlim_rhs : Tendsto (fun N : ℕ => 64 * (3 / 4 : ℝ) ^ (n + N) + 102 * (1 / 2 : ℝ) ^ (n + N))
      atTop (nhds 0) := by
    have := (h1.const_mul 64).add (h2.const_mul 102)
    simpa only [mul_zero, add_zero] using this
  refine squeeze_zero (fun N => by unfold stageTau; positivity) (fun N => ?_) hlim_rhs
  unfold stageTau
  have hb := hbound (n + N)
  calc
    (32 * ((n + N : ℕ) : ℝ) + 102) * (1 / 2 : ℝ) ^ (n + N)
        = 32 * (((n + N : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + N)) + 102 * (1 / 2 : ℝ) ^ (n + N) := by ring
    _ ≤ 32 * (2 * (3 / 4 : ℝ) ^ (n + N)) + 102 * (1 / 2 : ℝ) ^ (n + N) := by linarith
    _ = 64 * (3 / 4 : ℝ) ^ (n + N) + 102 * (1 / 2 : ℝ) ^ (n + N) := by ring

/--
**Exact Stagewise Tail Budget Series (`PrimeHamiltonian`, Prop. 5.1, eq. (5.1)):**
For every `n : ℕ`, `∑'_{k=0}^∞ (16 (n + k) + 35) 2^{-(n + k)} = (32 n + 102) 2^{-n}`.
-/
theorem stageV_hasSum_stageTau (n : ℕ) :
    HasSum (fun k : ℕ => stageV (n + k)) (stageTau n) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => stageV_nonneg (n + k))]
  simp_rw [stageV_partial_sum n]
  simpa using tendsto_const_nhds.sub (stageTau_tendsto_zero n)

/-- Summability of the full stagewise step budget `v_m = (16 m + 35) 2^{-m}`. -/
theorem stageV_summable : Summable stageV := by
  have h := (stageV_hasSum_stageTau 0).summable
  simpa using h

end StagewiseBudget

section HausdorffBernstein

/-- Hausdorff finite difference `C_{k,ν} = ∑_{j=0}^ν (-1)^j C(ν, j) m_{k+j}` (`Cor. 3.2`). -/
def hausdorffDiff (m : ℕ → ℝ) (k ν : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (ν + 1), (-1 : ℝ) ^ j * (Nat.choose ν j : ℝ) * m (k + j)

/-- Linear moment functional `evalMom m p = ∑_{j} p.coeff j * m j` on `Polynomial ℝ`. -/
noncomputable def evalMom (m : ℕ → ℝ) : Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun p := p.sum fun j c => c * m j
  map_add' p q := Polynomial.sum_add_index p q (fun j c => c * m j) (fun _ => zero_mul _)
    (fun _ _ _ => add_mul _ _ _)
  map_smul' a p := by
    simp only [RingHom.id_apply, smul_eq_mul, Polynomial.sum_def, Finset.mul_sum]
    have hsub : (a • p).support ⊆ p.support := Polynomial.support_smul a p
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j _ => by simp; ring
    · intro j _ hj
      have h0 : (a • p).coeff j = 0 := by
        by_contra hne
        exact hj (Polynomial.mem_support_iff.mpr hne)
      rw [h0, zero_mul]

lemma evalMom_monomial (m : ℕ → ℝ) (k : ℕ) (c : ℝ) :
    evalMom m (Polynomial.monomial k c) = c * m k := by
  unfold evalMom
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Polynomial.sum_def]
  by_cases hc : c = 0
  · subst hc; simp
  · rw [Polynomial.support_monomial k hc, Finset.sum_singleton, Polynomial.coeff_monomial_same]

lemma evalMom_X_pow (m : ℕ → ℝ) (k : ℕ) :
    evalMom m (X ^ k) = m k := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, evalMom_monomial, one_mul]

/--
**Exact Hausdorff Difference Identity (`PrimeHamiltonian`, Cor. 3.2):**
`evalMom m (X^k * (1 - X)^ν) = hausdorffDiff m k ν`.
-/
theorem evalMom_hausdorff_poly (m : ℕ → ℝ) (k ν : ℕ) :
    evalMom m (X ^ k * (1 - X) ^ ν) = hausdorffDiff m k ν := by
  have hexp : (1 - X : Polynomial ℝ) ^ ν =
      ∑ j ∈ Finset.range (ν + 1), (Polynomial.C ((-1 : ℝ) ^ j * (Nat.choose ν j : ℝ))) * X ^ j := by
    have h1 : (1 - X : Polynomial ℝ) = (-X) + 1 := by ring
    rw [h1, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
    have hC1 : ((-1 : Polynomial ℝ) ^ j) = Polynomial.C ((-1 : ℝ) ^ j) := by
      rw [map_pow, map_neg, map_one]
    have hC2 : ((Nat.choose ν j : ℕ) : Polynomial ℝ) = Polynomial.C (Nat.choose ν j : ℝ) := by
      simp
    rw [hC1, hC2, map_mul]
    ring
  rw [hexp, Finset.mul_sum, map_sum]
  unfold hausdorffDiff
  refine Finset.sum_congr rfl fun j _ => ?_
  have hterm : X ^ k * (Polynomial.C ((-1 : ℝ) ^ j * (Nat.choose ν j : ℝ)) * X ^ j) =
      ((-1 : ℝ) ^ j * (Nat.choose ν j : ℝ)) • (X ^ (k + j) : Polynomial ℝ) := by
    rw [Polynomial.smul_eq_C_mul, pow_add]
    ring
  rw [hterm, map_smul, evalMom_X_pow, smul_eq_mul]

/-- The `n`-th Bernstein polynomial `B_n f(X) = ∑_{k=0}^n f(k/n) C(n, k) X^k (1 - X)^(n - k)`. -/
noncomputable def bernsteinPoly (n : ℕ) (f : ℝ → ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (f ((k : ℝ) / (n : ℝ)) * (Nat.choose n k : ℝ)) * (X ^ k * (1 - X) ^ (n - k))

/--
**Hausdorff ⇒ Bernstein Positivity (`PrimeHamiltonian`, Cor. 3.2):**
If all Hausdorff differences `hausdorffDiff m k ν ≥ 0`, then for EVERY function `f : ℝ → ℝ`
nonnegative on `[0, 1]` and EVERY `n ≥ 1`, `0 ≤ evalMom m (bernsteinPoly n f)`.
-/
theorem evalMom_bernsteinPoly_nonneg (m : ℕ → ℝ)
    (hHaus : ∀ k ν : ℕ, 0 ≤ hausdorffDiff m k ν)
    (f : ℝ → ℝ) (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t)
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ evalMom m (bernsteinPoly n f) := by
  unfold bernsteinPoly
  rw [map_sum]
  refine Finset.sum_nonneg fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht_mem : (k : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le, ?_⟩
    rw [div_le_one hn_pos]
    exact_mod_cast hkn
  have hsmul : Polynomial.C (f ((k : ℝ) / (n : ℝ)) * (Nat.choose n k : ℝ)) *
      (X ^ k * (1 - X) ^ (n - k)) =
      (f ((k : ℝ) / (n : ℝ)) * (Nat.choose n k : ℝ)) • (X ^ k * (1 - X) ^ (n - k)) := by
    rw [Polynomial.smul_eq_C_mul]
  rw [hsmul, map_smul, evalMom_hausdorff_poly, smul_eq_mul]
  exact mul_nonneg (mul_nonneg (hf _ ht_mem) (Nat.cast_nonneg _)) (hHaus k (n - k))

end HausdorffBernstein

section QuartetObstruction

/-- Scaled power-moment matrix `M_{k, j} = (t j) ^ (k + 1)` on `Fin n × Fin n`. -/
def momentMatrix {n : ℕ} (t : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun k j => (t j) ^ (k.val + 1)

/-- The transpose of `momentMatrix t` has trivial kernel whenever `t` is injective and nonvanishing. -/
lemma momentMatrix_transpose_mulVec_injective {n : ℕ} (t : Fin n → ℝ)
    (ht_inj : Function.Injective t) (ht_ne : ∀ j : Fin n, t j ≠ 0) :
    Function.Injective (momentMatrix t).transpose.mulVec := by
  intro c₁ c₂ heq
  suffices hker : ∀ c : Fin n → ℝ, (momentMatrix t).transpose.mulVec c = 0 → c = 0 by
    have hsub : (momentMatrix t).transpose.mulVec (c₁ - c₂) = 0 := by
      rw [Matrix.mulVec_sub, heq, sub_self]
    exact sub_eq_zero.mp (hker (c₁ - c₂) hsub)
  intro c hc
  -- Build the polynomial `P(X) = ∑_{k : Fin n} C (c k) * X ^ k.val` of degree `< n`:
  let P : Polynomial ℝ := ∑ k : Fin n, Polynomial.C (c k) * X ^ k.val
  have hP_eval : ∀ j : Fin n, P.eval (t j) = 0 := by
    intro j
    have hj := congrFun hc j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, momentMatrix, Pi.zero_apply] at hj
    have hmul : t j * P.eval (t j) = 0 := by
      dsimp only [P]
      have heval_sum : (∑ k : Fin n, Polynomial.C (c k) * X ^ k.val).eval (t j) =
          ∑ k : Fin n, (Polynomial.C (c k) * X ^ k.val).eval (t j) :=
        map_sum (Polynomial.evalRingHom (t j)) _ _
      rw [heval_sum, Finset.mul_sum]
      calc
        ∑ k : Fin n, t j * Polynomial.eval (t j) (Polynomial.C (c k) * X ^ k.val)
            = ∑ k : Fin n, (t j) ^ (k.val + 1) * c k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, pow_succ]
              ring
        _ = 0 := hj
    exact (mul_eq_zero.mp hmul).resolve_left (ht_ne j)
  -- `P` vanishes at `n` distinct points `{t j | j : Fin n}` while `P.natDegree < n` (if `P ≠ 0`):
  have hP_zero : P = 0 := by
    by_contra hP_ne
    have hdeg : P.natDegree < n := by
      have hle : P.natDegree ≤ n - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun k _ => ?_
        calc
          (Polynomial.C (c k) * X ^ k.val).natDegree
              ≤ (Polynomial.C (c k)).natDegree + (X ^ k.val).natDegree :=
                Polynomial.natDegree_mul_le
          _ ≤ 0 + k.val := by simp
          _ ≤ n - 1 := by omega
      have hn_pos : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · exfalso; apply hP_ne; simp [P]
        · exact hpos
      omega
    have hcard_roots : n ≤ P.roots.card := by
      let S : Finset ℝ := Finset.univ.image t
      have hS_card : S.card = n := by
        rw [Finset.card_image_of_injective _ ht_inj, Finset.card_fin]
      have hsub : S.val ⊆ P.roots := by
        intro r hr
        rw [Finset.mem_val, Finset.mem_image] at hr
        rcases hr with ⟨j, _, rfl⟩
        exact (Polynomial.mem_roots hP_ne).mpr (hP_eval j)
      have hnodup : S.val.Nodup := S.nodup
      have hle_mset : S.val ≤ P.roots := Multiset.le_iff_subset hnodup |>.mpr hsub
      calc
        n = S.card := hS_card.symm
        _ = S.val.card := rfl
        _ ≤ P.roots.card := Multiset.card_le_card hle_mset
    have hle_deg : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    omega
  -- Extract `c k = P.coeff k.val = 0`:
  funext k
  have hcoeff : P.coeff k.val = c k := by
    dsimp only [P]
    have hsum_coeff : (∑ r : Fin n, Polynomial.C (c r) * X ^ r.val).coeff k.val =
        ∑ r : Fin n, (Polynomial.C (c r) * X ^ r.val).coeff k.val :=
      map_sum (Polynomial.lcoeff ℝ k.val) _ _
    rw [hsum_coeff, Finset.sum_eq_single k]
    · simp
    · intro r _ hrk
      have hne : r.val ≠ k.val := fun h => hrk (Fin.ext h)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_univ k) hnot
  rw [← hcoeff, hP_zero, Polynomial.coeff_zero]
  rfl

/--
**Finite-Trace Quartet Obstruction (`PrimeHamiltonian`, Proposition 8.5):**
For ANY finite horizon `K : ℕ` (so `n = K + 1` trace moments `k = 0, ..., K`), ANY `n` distinct
positive real spectral levels `t : Fin n → ℝ` (`t j > 0`), ANY strictly positive base weights
`a : Fin n → ℝ` (`a j > 0`), and ANY prescribed off-line quartet moment vector `q : Fin n → ℝ`,
there exist `ε > 0` and strictly positive perturbed weights `a' : Fin n → ℝ` (`a' j > 0`) such
that ALL `K + 1` power-sum traces match identically:
`∀ k : Fin (K + 1), (∑ j, a' j * (t j)^(k + 1)) + ε * q k = ∑ j, a j * (t j)^(k + 1)`.
-/
theorem finite_trace_quartet_obstruction (K : ℕ) (t : Fin (K + 1) → ℝ)
    (ht_inj : Function.Injective t) (ht_pos : ∀ j, 0 < t j)
    (a : Fin (K + 1) → ℝ) (ha_pos : ∀ j, 0 < a j)
    (q : Fin (K + 1) → ℝ) :
    ∃ (ε : ℝ) (a' : Fin (K + 1) → ℝ),
      0 < ε ∧ (∀ j, 0 < a' j) ∧
      ∀ k : Fin (K + 1),
        (∑ j : Fin (K + 1), a' j * (t j) ^ (k.val + 1)) + ε * q k =
          ∑ j : Fin (K + 1), a j * (t j) ^ (k.val + 1) := by
  have ht_ne : ∀ j, t j ≠ 0 := fun j => (ht_pos j).ne'
  -- Step 1: `momentMatrix t` has nonzero determinant because its transpose is injective.
  have hdet_T : (momentMatrix t).transpose.det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hinj := momentMatrix_transpose_mulVec_injective t ht_inj ht_ne
    have hv0 : v = 0 := hinj (by rw [hv_ker, Matrix.mulVec_zero])
    exact hv_ne hv0
  have hdet : (momentMatrix t).det ≠ 0 := by
    rwa [Matrix.det_transpose] at hdet_T
  -- Step 2: Solve `(momentMatrix t) *ᵥ w = -q` explicitly via `(momentMatrix t)⁻¹`:
  let w : Fin (K + 1) → ℝ := (momentMatrix t)⁻¹.mulVec (-q)
  have hw_eq : (momentMatrix t).mulVec w = -q := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  -- Step 3: Choose `ε > 0` small enough that `0 < a j + ε * w j` for all `j`:
  let B : ℝ := 1 + ∑ j : Fin (K + 1), |w j|
  have hB_pos : 0 < B := by
    have : 0 ≤ ∑ j : Fin (K + 1), |w j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [B]; linarith
  let amin : ℝ := (Finset.univ : Finset (Fin (K + 1))).inf' Finset.univ_nonempty a
  have hamin_pos : 0 < amin := by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty a
    have : amin = a j₀ := hj₀
    rw [this]
    exact ha_pos j₀
  let ε : ℝ := amin / (2 * B)
  have hε_pos : 0 < ε := by positivity
  let a' : Fin (K + 1) → ℝ := fun j => a j + ε * w j
  refine ⟨ε, a', hε_pos, ?_, ?_⟩
  · intro j
    dsimp only [a']
    have haj : amin ≤ a j := Finset.inf'_le a (Finset.mem_univ j)
    have hwj_le : |w j| ≤ B := by
      have h1 : |w j| ≤ ∑ r : Fin (K + 1), |w r| :=
        Finset.single_le_sum (fun r _ => abs_nonneg (w r)) (Finset.mem_univ j)
      dsimp only [B]; linarith
    have hprod_le : ε * |w j| ≤ amin / 2 := by
      dsimp only [ε]
      calc
        amin / (2 * B) * |w j| ≤ amin / (2 * B) * B :=
          mul_le_mul_of_nonneg_left hwj_le (by positivity)
        _ = amin / 2 := by field_simp [hB_pos.ne']
    have hneg : -(amin / 2) ≤ ε * w j := by
      have h1 : |ε * w j| ≤ amin / 2 := by
        rw [abs_mul, abs_of_pos hε_pos]; exact hprod_le
      linarith [neg_abs_le (ε * w j)]
    linarith
  · intro k
    have hrow := congrFun hw_eq k
    simp only [Matrix.mulVec, dotProduct, momentMatrix, Pi.neg_apply] at hrow
    have hsum_w : ∑ j : Fin (K + 1), w j * (t j) ^ (k.val + 1) = -q k := by
      convert hrow using 1
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hexpand : ∑ j : Fin (K + 1), a' j * (t j) ^ (k.val + 1) =
        (∑ j : Fin (K + 1), a j * (t j) ^ (k.val + 1)) +
          ε * ∑ j : Fin (K + 1), w j * (t j) ^ (k.val + 1) := by
      dsimp only [a']
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hexpand, hsum_w]
    ring

end QuartetObstruction

section WiredConditionalChain

/--
**Wired Conditional Spectral Chain (`PrimeHamiltonian`, Theorem 8.4 core):**
An eventual global one-sided prime-sum bound (sufficient for the paper's window `(P)`) implies:
1. `HilbertPolya.PrimeRampWindow`;
2. `RiemannHypothesis`;
3. For every `C_c²(ℝ)` test function `f`, the exact Weil explicit formula and Weil positivity
   `0 ≤ (HilbertPolya.weilFormZetaFull f).re`.
-/
theorem conditional_chain_from_prime_bound
    (hP : ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      HilbertPolya.primeRampG x ≤ x ^ ((1 / 2 : ℝ) + ε)) :
    HilbertPolya.PrimeRampWindow ∧
      RiemannHypothesis ∧
      (∀ f : ℝ → ℂ, HilbertPolya.IsCc2Test f →
        (HilbertPolya.weilFormZetaFull f).re =
          ∑' r : ℝ, (HilbertPolya.zeroOrder ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) : ℝ) *
            ‖HilbertPolya.fourierEval f r‖ ^ 2 ∧
        0 ≤ (HilbertPolya.weilFormZetaFull f).re) := by
  have hW : HilbertPolya.PrimeRampWindow :=
    PrimeHamiltonian.WaveTraceBridge.primeRampWindow_of_one_sided_bound hP
  have hRH : RiemannHypothesis :=
    HilbertPolya.DirectSpectrum.rh_of_estimate
      (HilbertPolya.PrimeEstimate.estimate_of_window hW)
  refine ⟨hW, hRH, fun f hf =>
    ⟨HilbertPolya.weilExplicitFormula_of_isCc2_of_rh hRH hf,
     HilbertPolya.weilPositivity_of_rh hRH hf⟩⟩

end WiredConditionalChain

#print axioms stageV_hasSum_stageTau
#print axioms stageV_summable
#print axioms evalMom_hausdorff_poly
#print axioms evalMom_bernsteinPoly_nonneg
#print axioms finite_trace_quartet_obstruction
#print axioms conditional_chain_from_prime_bound

end PrimeHamiltonian.SpectralEquivalences
