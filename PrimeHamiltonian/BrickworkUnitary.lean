import PrimeHamiltonian.ConcreteBandedOperator
import Mathlib.Tactic

/-!
# Zero-Free Infinite `π/4`-Rotation Brickwork Unitary (`PrimeHamiltonian`, §4.2 & §7.4)

This module constructs the infinite-dimensional two-layer `π/4`-rotation brickwork unitary
`brickworkU = U_e U_o : HalfLine ≃ₗᵢ[ℂ] HalfLine` with **zero** `riemannZeta` / `Level` imports
(so every operator constructed via `brickworkConj` is eligible for `#hp_natural` verification):

1. `oddLayer` (`U_o`) applies disjoint `π/4` Givens rotations on `{2k, 2k+1}`;
2. `evenLayer` (`U_e`) fixes site `0` and applies disjoint `π/4` Givens rotations on `{2k+1, 2k+2}`;
3. `brickworkU := oddLayer.trans evenLayer` (`U = U_e U_o`) has exact support radius `≤ 2`
   (`brickworkU_support_radius_le_two`);
4. Conjugating ANY bounded diagonal operator `D = diagOp d ...` gives `brickworkConj D := U D U*`
   obeying:
   - **all-power radius-four confinement** (`brickworkConj_diag_all_power_confinement`);
   - **exact off-diagonal matrix entries** at `(0, 1)` (`brickworkConj_diag_entry_01`) and at EVERY
     interior odd-even pair `(2k + 1, 2k + 2)`:
     `⟪e_{2k+1}, (U D U*) e_{2k+2}⟫ = (1 / 4) * (d (2k) + d (2k + 1) - d (2k + 2) - d (2k + 3))`
     (`brickworkConj_diag_entry_odd_even`), which yields infinitely many nonzero off-diagonal
     entries for any positive antitone sequence `d n → 0` without assuming simplicity of eigenvalues;
   - **commuting spectral cuts with cut leakage `≥ 1/4 ≥ 1/8`** at every even cut `m = 2k + 2`
     (`brickworkConj_even_cut_leakage`, `brickworkConj_diag_comm_even_cut`);
   - **exact unitary reindexing** `lpReindex` along any bijection `e : ℕ ≃ I`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology
open scoped BigOperators InnerProductSpace ENNReal
open PrimeHamiltonian.LimitOperator
open PrimeHamiltonian.BandedAssembly
open PrimeHamiltonian.ConcreteBandedOperator
open ModularEndpoint.SpectralEndpoint

namespace PrimeHamiltonian.BrickworkUnitary

/-- Complex `π/4` rotation constant `1 / √2`. -/
noncomputable def cRotS : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

lemma cRotS_norm_sq : ‖cRotS‖ ^ 2 = (1 / 2 : ℝ) := by
  unfold cRotS
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma cRotS_mul_self : cRotS * cRotS = (1 / 2 : ℂ) := by
  unfold cRotS
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma cRotS_conj : (starRingEnd ℂ) cRotS = cRotS := by
  unfold cRotS
  simp

lemma inner_stdBasis_eq_coord_bw (i : ℕ) (v : HalfLine) :
    ⟪stdBasis i, v⟫_ℂ = v i := by
  unfold stdBasis
  rw [lp.inner_single_left]
  simp [RCLike.inner_apply]

private lemma pair_norm_sq_eq (a b : ℂ) :
    ‖cRotS * (a - b)‖ ^ 2 + ‖cRotS * (a + b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [norm_mul, norm_mul, mul_pow, mul_pow, cRotS_norm_sq, ← mul_add,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
  ring

private lemma summable_of_even_odd {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hev : Summable (fun k : ℕ => f (2 * k))) (hod : Summable (fun k : ℕ => f (2 * k + 1))) :
    Summable f := by
  have hpair : Summable (fun k : ℕ => f (2 * k) + f (2 * k + 1)) := hev.add hod
  have hrange : ∀ M : ℕ, ∑ n ∈ Finset.range (2 * M), f n = ∑ k ∈ Finset.range M, (f (2 * k) + f (2 * k + 1)) := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  refine summable_of_sum_le hf (c := ∑' k : ℕ, (f (2 * k) + f (2 * k + 1))) fun s => ?_
  let M : ℕ := s.sup id + 1
  have hsub : s ⊆ Finset.range (2 * M) := by
    intro n hn
    rw [Finset.mem_range]
    have hle : n ≤ s.sup id := Finset.le_sup (f := id) hn
    dsimp only [M]; omega
  calc
    ∑ n ∈ s, f n ≤ ∑ n ∈ Finset.range (2 * M), f n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf _
    _ = ∑ k ∈ Finset.range M, (f (2 * k) + f (2 * k + 1)) := hrange M
    _ ≤ ∑' k : ℕ, (f (2 * k) + f (2 * k + 1)) :=
      hpair.sum_le_tsum (Finset.range M) fun k _ => add_nonneg (hf _) (hf _)

lemma lp_norm_sq_tsum {ι : Type*} (v : lp (fun _ : ι => ℂ) 2) :
    ‖v‖ ^ 2 = ∑' i : ι, ‖v i‖ ^ 2 := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum h2 v
  simpa using h

lemma lp_summable_sq {ι : Type*} (v : lp (fun _ : ι => ℂ) 2) :
    Summable (fun i : ι => ‖v i‖ ^ 2) := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  simpa using (memℓp_gen_iff h2).mp (lp.memℓp v)

private lemma tsum_eq_tsum_pairs (f : ℕ → ℝ) (hf : Summable f) :
    (∑' n : ℕ, f n) = ∑' k : ℕ, (f (2 * k) + f (2 * k + 1)) := by
  have hev : Summable (fun k : ℕ => f (2 * k)) := hf.comp_injective fun a b h => by omega
  have hod : Summable (fun k : ℕ => f (2 * k + 1)) := hf.comp_injective fun a b h => by omega
  rw [← tsum_even_add_odd hev hod, ← hev.tsum_add hod]

private lemma pair_norm_sq_eq_inv (a b : ℂ) :
    ‖cRotS * (a + b)‖ ^ 2 + ‖cRotS * (-a + b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have h1 : -a + b = -(a - b) := by ring
  rw [h1, mul_neg, norm_neg, add_comm]
  exact pair_norm_sq_eq a b

private lemma oddLayerFun_memℓp (x : HalfLine) :
    Memℓp (fun n : ℕ =>
      if n % 2 = 0 then cRotS * (x n - x (n + 1)) else cRotS * (x (n - 1) + x n)) 2 := by
  have hx : Summable (fun n : ℕ => ‖x n‖ ^ 2) := lp_summable_sq x
  refine HilbertPolya.PrimeJacobi.memℓp_two_of_summable_sq ?_
  have hpair : Summable (fun k : ℕ => ‖x (2 * k)‖ ^ 2 + ‖x (2 * k + 1)‖ ^ 2) :=
    (hx.comp_injective fun a b h => by omega).add (hx.comp_injective fun a b h => by omega)
  have hbd : ∀ n : ℕ, ‖(if n % 2 = 0 then cRotS * (x n - x (n + 1))
      else cRotS * (x (n - 1) + x n))‖ ^ 2 ≤
      ‖x (2 * (n / 2))‖ ^ 2 + ‖x (2 * (n / 2) + 1)‖ ^ 2 := by
    intro n
    by_cases h : n % 2 = 0
    · have h0 : 2 * (n / 2) = n := by omega
      simp only [h, ↓reduceIte, h0]
      linarith [pair_norm_sq_eq (x n) (x (n + 1)), sq_nonneg ‖cRotS * (x n + x (n + 1))‖]
    · have h0 : 2 * (n / 2) = n - 1 := by omega
      have hsub : n - 1 + 1 = n := by omega
      simp only [h, ↓reduceIte, h0, hsub]
      linarith [pair_norm_sq_eq (x (n - 1)) (x n), sq_nonneg ‖cRotS * (x (n - 1) - x n)‖]
  have hdom : Summable (fun n : ℕ => ‖x (2 * (n / 2))‖ ^ 2 + ‖x (2 * (n / 2) + 1)‖ ^ 2) := by
    have hev : Summable (fun k : ℕ => ‖x (2 * ((2 * k) / 2))‖ ^ 2 + ‖x (2 * ((2 * k) / 2) + 1)‖ ^ 2) :=
      hpair.congr fun k => by rw [show (2 * k) / 2 = k by omega]
    have hod : Summable (fun k : ℕ => ‖x (2 * ((2 * k + 1) / 2))‖ ^ 2 + ‖x (2 * ((2 * k + 1) / 2) + 1)‖ ^ 2) :=
      hpair.congr fun k => by rw [show (2 * k + 1) / 2 = k by omega]
    exact summable_of_even_odd (fun _ => by positivity) hev hod
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hbd hdom

private lemma oddLayerInvFun_memℓp (x : HalfLine) :
    Memℓp (fun n : ℕ =>
      if n % 2 = 0 then cRotS * (x n + x (n + 1)) else cRotS * (-x (n - 1) + x n)) 2 := by
  have hx : Summable (fun n : ℕ => ‖x n‖ ^ 2) := lp_summable_sq x
  refine HilbertPolya.PrimeJacobi.memℓp_two_of_summable_sq ?_
  have hpair : Summable (fun k : ℕ => ‖x (2 * k)‖ ^ 2 + ‖x (2 * k + 1)‖ ^ 2) :=
    (hx.comp_injective fun a b h => by omega).add (hx.comp_injective fun a b h => by omega)
  have hbd : ∀ n : ℕ, ‖(if n % 2 = 0 then cRotS * (x n + x (n + 1))
      else cRotS * (-x (n - 1) + x n))‖ ^ 2 ≤
      ‖x (2 * (n / 2))‖ ^ 2 + ‖x (2 * (n / 2) + 1)‖ ^ 2 := by
    intro n
    by_cases h : n % 2 = 0
    · have h0 : 2 * (n / 2) = n := by omega
      simp only [h, ↓reduceIte, h0]
      linarith [pair_norm_sq_eq_inv (x n) (x (n + 1)), sq_nonneg ‖cRotS * (-x n + x (n + 1))‖]
    · have h0 : 2 * (n / 2) = n - 1 := by omega
      have hsub : n - 1 + 1 = n := by omega
      simp only [h, ↓reduceIte, h0, hsub]
      linarith [pair_norm_sq_eq_inv (x (n - 1)) (x n), sq_nonneg ‖cRotS * (x (n - 1) + x n)‖]
  have hev : Summable (fun k : ℕ => ‖x (2 * ((2 * k) / 2))‖ ^ 2 + ‖x (2 * ((2 * k) / 2) + 1)‖ ^ 2) :=
    hpair.congr fun k => by rw [show (2 * k) / 2 = k by omega]
  have hod : Summable (fun k : ℕ => ‖x (2 * ((2 * k + 1) / 2))‖ ^ 2 + ‖x (2 * ((2 * k + 1) / 2) + 1)‖ ^ 2) :=
    hpair.congr fun k => by rw [show (2 * k + 1) / 2 = k by omega]
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hbd (summable_of_even_odd (fun _ => by positivity) hev hod)

private noncomputable def oddLayerFun (x : HalfLine) : HalfLine :=
  ⟨fun n => if n % 2 = 0 then cRotS * (x n - x (n + 1)) else cRotS * (x (n - 1) + x n),
    oddLayerFun_memℓp x⟩

private noncomputable def oddLayerInvFun (x : HalfLine) : HalfLine :=
  ⟨fun n => if n % 2 = 0 then cRotS * (x n + x (n + 1)) else cRotS * (-x (n - 1) + x n),
    oddLayerInvFun_memℓp x⟩

private lemma oddLayerFun_apply (x : HalfLine) (n : ℕ) :
    oddLayerFun x n = if n % 2 = 0 then cRotS * (x n - x (n + 1)) else cRotS * (x (n - 1) + x n) := rfl

private lemma oddLayerInvFun_apply (x : HalfLine) (n : ℕ) :
    oddLayerInvFun x n = if n % 2 = 0 then cRotS * (x n + x (n + 1)) else cRotS * (-x (n - 1) + x n) := rfl

private lemma oddLayerFun_norm (x : HalfLine) : ‖oddLayerFun x‖ = ‖x‖ := by
  have heq_sq : ‖oddLayerFun x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [lp_norm_sq_tsum (oddLayerFun x), lp_norm_sq_tsum x,
      tsum_eq_tsum_pairs _ (lp_summable_sq (oddLayerFun x)),
      tsum_eq_tsum_pairs _ (lp_summable_sq x)]
    refine tsum_congr fun k => ?_
    have h0 : (2 * k) % 2 = 0 := by omega
    have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    rw [oddLayerFun_apply, oddLayerFun_apply]
    simp only [h0, h1, hsub, ↓reduceIte]
    exact pair_norm_sq_eq (x (2 * k)) (x (2 * k + 1))
  nlinarith [norm_nonneg (oddLayerFun x), norm_nonneg x]

/-- Infinite odd-layer `π/4` Givens unitary `U_o` on `HalfLine = ℓ²(ℕ, ℂ)` pairing `(2k, 2k+1)`. -/
noncomputable def oddLayer : HalfLine ≃ₗᵢ[ℂ] HalfLine :=
  LinearIsometryEquiv.mk
    { toFun := oddLayerFun
      invFun := oddLayerInvFun
      map_add' := fun x y => by
        ext n
        change (if n % 2 = 0 then cRotS * ((x n + y n) - (x (n + 1) + y (n + 1)))
          else cRotS * ((x (n - 1) + y (n - 1)) + (x n + y n))) =
          (if n % 2 = 0 then cRotS * (x n - x (n + 1)) else cRotS * (x (n - 1) + x n)) +
          (if n % 2 = 0 then cRotS * (y n - y (n + 1)) else cRotS * (y (n - 1) + y n))
        split_ifs <;> ring
      map_smul' := fun c x => by
        ext n
        change (if n % 2 = 0 then cRotS * (c * x n - c * x (n + 1))
          else cRotS * (c * x (n - 1) + c * x n)) =
          c * (if n % 2 = 0 then cRotS * (x n - x (n + 1)) else cRotS * (x (n - 1) + x n))
        split_ifs <;> ring
      left_inv := fun x => by
        ext n
        rw [oddLayerInvFun_apply]
        by_cases h : n % 2 = 0
        · have h1 : (n + 1) % 2 ≠ 0 := by omega
          have hsub : n + 1 - 1 = n := by omega
          simp only [h, ↓reduceIte, oddLayerFun_apply, h1, hsub]
          calc
            cRotS * (cRotS * (x n - x (n + 1)) + cRotS * (x n + x (n + 1)))
                = (cRotS * cRotS) * (2 * x n) := by ring
            _ = (1 / 2 : ℂ) * (2 * x n) := by rw [cRotS_mul_self]
            _ = x n := by ring
        · have h0 : (n - 1) % 2 = 0 := by omega
          have hadd : n - 1 + 1 = n := by omega
          simp only [h, ↓reduceIte, oddLayerFun_apply, h0, hadd]
          calc
            cRotS * (-(cRotS * (x (n - 1) - x n)) + cRotS * (x (n - 1) + x n))
                = (cRotS * cRotS) * (2 * x n) := by ring
            _ = (1 / 2 : ℂ) * (2 * x n) := by rw [cRotS_mul_self]
            _ = x n := by ring
      right_inv := fun x => by
        ext n
        rw [oddLayerFun_apply]
        by_cases h : n % 2 = 0
        · have h1 : (n + 1) % 2 ≠ 0 := by omega
          have hsub : n + 1 - 1 = n := by omega
          simp only [h, ↓reduceIte, oddLayerInvFun_apply, h1, hsub]
          calc
            cRotS * (cRotS * (x n + x (n + 1)) - cRotS * (-x n + x (n + 1)))
                = (cRotS * cRotS) * (2 * x n) := by ring
            _ = (1 / 2 : ℂ) * (2 * x n) := by rw [cRotS_mul_self]
            _ = x n := by ring
        · have h0 : (n - 1) % 2 = 0 := by omega
          have hadd : n - 1 + 1 = n := by omega
          simp only [h, ↓reduceIte, oddLayerInvFun_apply, h0, hadd]
          calc
            cRotS * (cRotS * (x (n - 1) + x n) + cRotS * (-x (n - 1) + x n))
                = (cRotS * cRotS) * (2 * x n) := by ring
            _ = (1 / 2 : ℂ) * (2 * x n) := by rw [cRotS_mul_self]
            _ = x n := by ring }
    oddLayerFun_norm

private lemma evenLayerFun_memℓp (x : HalfLine) :
    Memℓp (fun n : ℕ =>
      if n = 0 then x 0
      else if n % 2 = 1 then cRotS * (x n - x (n + 1))
      else cRotS * (x (n - 1) + x n)) 2 := by
  have hx : Summable (fun n : ℕ => ‖x n‖ ^ 2) := lp_summable_sq x
  refine HilbertPolya.PrimeJacobi.memℓp_two_of_summable_sq ?_
  rw [← summable_nat_add_iff 1]
  have hpair : Summable (fun k : ℕ => ‖x (2 * k + 1)‖ ^ 2 + ‖x (2 * k + 2)‖ ^ 2) :=
    (hx.comp_injective fun a b h => by omega).add (hx.comp_injective fun a b h => by omega)
  have hbd : ∀ m : ℕ, ‖(if m + 1 = 0 then x 0
      else if (m + 1) % 2 = 1 then cRotS * (x (m + 1) - x (m + 1 + 1))
      else cRotS * (x (m + 1 - 1) + x (m + 1)))‖ ^ 2 ≤
      ‖x (2 * (m / 2) + 1)‖ ^ 2 + ‖x (2 * (m / 2) + 2)‖ ^ 2 := by
    intro m
    have hne : m + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    by_cases h : (m + 1) % 2 = 1
    · have h0 : 2 * (m / 2) + 1 = m + 1 := by omega
      have h1 : 2 * (m / 2) + 2 = m + 1 + 1 := by omega
      simp only [h, ↓reduceIte, h1, h0]
      linarith [pair_norm_sq_eq (x (m + 1)) (x (m + 1 + 1)), sq_nonneg ‖cRotS * (x (m + 1) + x (m + 1 + 1))‖]
    · have h0 : 2 * (m / 2) + 1 = m + 1 - 1 := by omega
      have h1 : 2 * (m / 2) + 2 = m + 1 := by omega
      simp only [h, ↓reduceIte, h1, h0]
      linarith [pair_norm_sq_eq (x (m + 1 - 1)) (x (m + 1)), sq_nonneg ‖cRotS * (x (m + 1 - 1) - x (m + 1))‖]
  have hev : Summable (fun k : ℕ => ‖x (2 * ((2 * k) / 2) + 1)‖ ^ 2 + ‖x (2 * ((2 * k) / 2) + 2)‖ ^ 2) :=
    hpair.congr fun k => by rw [show (2 * k) / 2 = k by omega]
  have hod : Summable (fun k : ℕ => ‖x (2 * ((2 * k + 1) / 2) + 1)‖ ^ 2 + ‖x (2 * ((2 * k + 1) / 2) + 2)‖ ^ 2) :=
    hpair.congr fun k => by rw [show (2 * k + 1) / 2 = k by omega]
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hbd (summable_of_even_odd (fun _ => by positivity) hev hod)

private lemma evenLayerInvFun_memℓp (x : HalfLine) :
    Memℓp (fun n : ℕ =>
      if n = 0 then x 0
      else if n % 2 = 1 then cRotS * (x n + x (n + 1))
      else cRotS * (-x (n - 1) + x n)) 2 := by
  have hx : Summable (fun n : ℕ => ‖x n‖ ^ 2) := lp_summable_sq x
  refine HilbertPolya.PrimeJacobi.memℓp_two_of_summable_sq ?_
  rw [← summable_nat_add_iff 1]
  have hpair : Summable (fun k : ℕ => ‖x (2 * k + 1)‖ ^ 2 + ‖x (2 * k + 2)‖ ^ 2) :=
    (hx.comp_injective fun a b h => by omega).add (hx.comp_injective fun a b h => by omega)
  have hbd : ∀ m : ℕ, ‖(if m + 1 = 0 then x 0
      else if (m + 1) % 2 = 1 then cRotS * (x (m + 1) + x (m + 1 + 1))
      else cRotS * (-x (m + 1 - 1) + x (m + 1)))‖ ^ 2 ≤
      ‖x (2 * (m / 2) + 1)‖ ^ 2 + ‖x (2 * (m / 2) + 2)‖ ^ 2 := by
    intro m
    have hne : m + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    by_cases h : (m + 1) % 2 = 1
    · have h0 : 2 * (m / 2) + 1 = m + 1 := by omega
      have h1 : 2 * (m / 2) + 2 = m + 1 + 1 := by omega
      simp only [h, ↓reduceIte, h1, h0]
      linarith [pair_norm_sq_eq_inv (x (m + 1)) (x (m + 1 + 1)), sq_nonneg ‖cRotS * (-x (m + 1) + x (m + 1 + 1))‖]
    · have h0 : 2 * (m / 2) + 1 = m + 1 - 1 := by omega
      have h1 : 2 * (m / 2) + 2 = m + 1 := by omega
      simp only [h, ↓reduceIte, h1, h0]
      linarith [pair_norm_sq_eq_inv (x (m + 1 - 1)) (x (m + 1)), sq_nonneg ‖cRotS * (x (m + 1 - 1) + x (m + 1))‖]
  have hev : Summable (fun k : ℕ => ‖x (2 * ((2 * k) / 2) + 1)‖ ^ 2 + ‖x (2 * ((2 * k) / 2) + 2)‖ ^ 2) :=
    hpair.congr fun k => by rw [show (2 * k) / 2 = k by omega]
  have hod : Summable (fun k : ℕ => ‖x (2 * ((2 * k + 1) / 2) + 1)‖ ^ 2 + ‖x (2 * ((2 * k + 1) / 2) + 2)‖ ^ 2) :=
    hpair.congr fun k => by rw [show (2 * k + 1) / 2 = k by omega]
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hbd (summable_of_even_odd (fun _ => by positivity) hev hod)

private noncomputable def evenLayerFun (x : HalfLine) : HalfLine :=
  ⟨fun n =>
    if n = 0 then x 0
    else if n % 2 = 1 then cRotS * (x n - x (n + 1))
    else cRotS * (x (n - 1) + x n),
    evenLayerFun_memℓp x⟩

private noncomputable def evenLayerInvFun (x : HalfLine) : HalfLine :=
  ⟨fun n =>
    if n = 0 then x 0
    else if n % 2 = 1 then cRotS * (x n + x (n + 1))
    else cRotS * (-x (n - 1) + x n),
    evenLayerInvFun_memℓp x⟩

private lemma evenLayerFun_apply (x : HalfLine) (n : ℕ) :
    evenLayerFun x n =
      if n = 0 then x 0
      else if n % 2 = 1 then cRotS * (x n - x (n + 1))
      else cRotS * (x (n - 1) + x n) := rfl

private lemma evenLayerInvFun_apply (x : HalfLine) (n : ℕ) :
    evenLayerInvFun x n =
      if n = 0 then x 0
      else if n % 2 = 1 then cRotS * (x n + x (n + 1))
      else cRotS * (-x (n - 1) + x n) := rfl

private lemma evenLayerFun_norm (x : HalfLine) : ‖evenLayerFun x‖ = ‖x‖ := by
  have heq_sq : ‖evenLayerFun x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [lp_norm_sq_tsum (evenLayerFun x), lp_norm_sq_tsum x,
      (lp_summable_sq (evenLayerFun x)).tsum_eq_zero_add,
      (lp_summable_sq x).tsum_eq_zero_add]
    have hy0 : evenLayerFun x 0 = x 0 := rfl
    rw [hy0]
    congr 1
    rw [tsum_eq_tsum_pairs _ ((summable_nat_add_iff 1).mpr (lp_summable_sq (evenLayerFun x))),
      tsum_eq_tsum_pairs _ ((summable_nat_add_iff 1).mpr (lp_summable_sq x))]
    refine tsum_congr fun k => ?_
    have h1ne : 2 * k + 1 ≠ 0 := by omega
    have h1m : (2 * k + 1) % 2 = 1 := by omega
    have h2ne : 2 * k + 1 + 1 ≠ 0 := by omega
    have h2m : (2 * k + 1 + 1) % 2 ≠ 1 := by omega
    have hsub : 2 * k + 1 + 1 - 1 = 2 * k + 1 := by omega
    rw [evenLayerFun_apply, evenLayerFun_apply]
    simp only [h1ne, h1m, h2ne, h2m, hsub, ↓reduceIte]
    exact pair_norm_sq_eq (x (2 * k + 1)) (x (2 * k + 1 + 1))
  nlinarith [norm_nonneg (evenLayerFun x), norm_nonneg x]

/-- Infinite even-layer `π/4` Givens unitary `U_e` on `HalfLine = ℓ²(ℕ, ℂ)` fixing `0` and
pairing `(2k+1, 2k+2)`. -/
noncomputable def evenLayer : HalfLine ≃ₗᵢ[ℂ] HalfLine :=
  LinearIsometryEquiv.mk
    { toFun := evenLayerFun
      invFun := evenLayerInvFun
      map_add' := fun x y => by
        ext n
        change (if n = 0 then x 0 + y 0
          else if n % 2 = 1 then cRotS * ((x n + y n) - (x (n + 1) + y (n + 1)))
          else cRotS * ((x (n - 1) + y (n - 1)) + (x n + y n))) =
          (if n = 0 then x 0 else if n % 2 = 1 then cRotS * (x n - x (n + 1)) else cRotS * (x (n - 1) + x n)) +
          (if n = 0 then y 0 else if n % 2 = 1 then cRotS * (y n - y (n + 1)) else cRotS * (y (n - 1) + y n))
        split_ifs <;> ring
      map_smul' := fun c x => by
        ext n
        change (if n = 0 then c * x 0
          else if n % 2 = 1 then cRotS * (c * x n - c * x (n + 1))
          else cRotS * (c * x (n - 1) + c * x n)) =
          c * (if n = 0 then x 0 else if n % 2 = 1 then cRotS * (x n - x (n + 1)) else cRotS * (x (n - 1) + x n))
        split_ifs <;> ring
      left_inv := fun x => by
        ext n
        rw [evenLayerInvFun_apply]
        by_cases h0 : n = 0
        · subst h0; simp [evenLayerFun_apply]
        · by_cases h1 : n % 2 = 1
          · have hn1_0 : n + 1 ≠ 0 := by omega
            have hn1_m : (n + 1) % 2 ≠ 1 := by omega
            have hsub : n + 1 - 1 = n := by omega
            simp only [h0, h1, ↓reduceIte, evenLayerFun_apply, hn1_0, hn1_m, hsub]
            calc
              cRotS * (cRotS * (x n - x (n + 1)) + cRotS * (x n + x (n + 1)))
                  = (cRotS * cRotS) * (2 * x n) := by ring
              _ = (1 / 2 : ℂ) * (2 * x n) := by rw [cRotS_mul_self]
              _ = x n := by ring
          · have hnm_0 : n - 1 ≠ 0 := by omega
            have hnm_m : (n - 1) % 2 = 1 := by omega
            have hadd : n - 1 + 1 = n := by omega
            simp only [h0, h1, ↓reduceIte, evenLayerFun_apply, hnm_0, hnm_m, hadd]
            calc
              cRotS * (-(cRotS * (x (n - 1) - x n)) + cRotS * (x (n - 1) + x n))
                  = (cRotS * cRotS) * (2 * x n) := by ring
              _ = (1 / 2 : ℂ) * (2 * x n) := by rw [cRotS_mul_self]
              _ = x n := by ring
      right_inv := fun x => by
        ext n
        rw [evenLayerFun_apply]
        by_cases h0 : n = 0
        · subst h0; simp [evenLayerInvFun_apply]
        · by_cases h1 : n % 2 = 1
          · have hn1_0 : n + 1 ≠ 0 := by omega
            have hn1_m : (n + 1) % 2 ≠ 1 := by omega
            have hsub : n + 1 - 1 = n := by omega
            simp only [h0, h1, ↓reduceIte, evenLayerInvFun_apply, hn1_0, hn1_m, hsub]
            calc
              cRotS * (cRotS * (x n + x (n + 1)) - cRotS * (-x n + x (n + 1)))
                  = (cRotS * cRotS) * (2 * x n) := by ring
              _ = (1 / 2 : ℂ) * (2 * x n) := by rw [cRotS_mul_self]
              _ = x n := by ring
          · have hnm_0 : n - 1 ≠ 0 := by omega
            have hnm_m : (n - 1) % 2 = 1 := by omega
            have hadd : n - 1 + 1 = n := by omega
            simp only [h0, h1, ↓reduceIte, evenLayerInvFun_apply, hnm_0, hnm_m, hadd]
            calc
              cRotS * (cRotS * (x (n - 1) + x n) + cRotS * (-x (n - 1) + x n))
                  = (cRotS * cRotS) * (2 * x n) := by ring
              _ = (1 / 2 : ℂ) * (2 * x n) := by rw [cRotS_mul_self]
              _ = x n := by ring }
    evenLayerFun_norm

/-- Infinite two-layer `π/4`-rotation brickwork unitary `U = U_e U_o` on `HalfLine = ℓ²(ℕ, ℂ)`
(`PrimeHamiltonian`, §4.2 & §7.4). -/
noncomputable def brickworkU : HalfLine ≃ₗᵢ[ℂ] HalfLine :=
  oddLayer.trans evenLayer

/-- Conjugation `U D U*` on `HalfLine →L[ℂ] HalfLine` by the infinite brickwork unitary `U`. -/
noncomputable def brickworkConj (D : HalfLine →L[ℂ] HalfLine) : HalfLine →L[ℂ] HalfLine :=
  (brickworkU.toContinuousLinearEquiv : HalfLine →L[ℂ] HalfLine).comp
    (D.comp (brickworkU.symm.toContinuousLinearEquiv : HalfLine →L[ℂ] HalfLine))

lemma brickworkConj_apply (D : HalfLine →L[ℂ] HalfLine) (x : HalfLine) :
    brickworkConj D x = brickworkU (D (brickworkU.symm x)) := rfl

lemma brickworkConj_sub (D₁ D₂ : HalfLine →L[ℂ] HalfLine) :
    brickworkConj D₁ - brickworkConj D₂ = brickworkConj (D₁ - D₂) := by
  apply ContinuousLinearMap.ext; intro x
  simp only [sub_apply, brickworkConj_apply, map_sub]

lemma brickworkConj_norm (D : HalfLine →L[ℂ] HalfLine) :
    ‖brickworkConj D‖ = ‖D‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D) fun x => ?_
    rw [brickworkConj_apply, brickworkU.norm_map, ← brickworkU.symm.norm_map x]
    exact D.le_opNorm (brickworkU.symm x)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have h := (brickworkConj D).le_opNorm (brickworkU x)
    rw [brickworkConj_apply, brickworkU.symm_apply_apply, brickworkU.norm_map, brickworkU.norm_map] at h
    exact h

lemma brickworkConj_pow (D : HalfLine →L[ℂ] HalfLine) (k : ℕ) :
    brickworkConj D ^ k = brickworkConj (D ^ k) := by
  induction k with
  | zero =>
    apply ContinuousLinearMap.ext
    intro x
    simp [brickworkConj_apply]
  | succ k ih =>
    rw [pow_succ', pow_succ', ih]
    apply ContinuousLinearMap.ext
    intro x
    change brickworkU (D (brickworkU.symm (brickworkU ((D ^ k) (brickworkU.symm x))))) =
      brickworkU (D ((D ^ k) (brickworkU.symm x)))
    rw [brickworkU.symm_apply_apply]

lemma oddLayer_apply (x : HalfLine) (n : ℕ) :
    oddLayer x n = if n % 2 = 0 then cRotS * (x n - x (n + 1)) else cRotS * (x (n - 1) + x n) := rfl

lemma oddLayer_symm_apply (x : HalfLine) (n : ℕ) :
    oddLayer.symm x n = if n % 2 = 0 then cRotS * (x n + x (n + 1)) else cRotS * (-x (n - 1) + x n) := rfl

lemma evenLayer_apply (x : HalfLine) (n : ℕ) :
    evenLayer x n =
      if n = 0 then x 0
      else if n % 2 = 1 then cRotS * (x n - x (n + 1))
      else cRotS * (x (n - 1) + x n) := rfl

lemma evenLayer_symm_apply (x : HalfLine) (n : ℕ) :
    evenLayer.symm x n =
      if n = 0 then x 0
      else if n % 2 = 1 then cRotS * (x n + x (n + 1))
      else cRotS * (-x (n - 1) + x n) := rfl

lemma oddLayer_support (x : HalfLine) (i : ℕ)
    (hx : ∀ m : ℕ, Int.natAbs ((m : ℤ) - (i : ℤ)) ≤ 1 → x m = 0) :
    oddLayer x i = 0 := by
  rw [oddLayer_apply]
  have hi0 : x i = 0 := hx i (by simp)
  have hi1 : x (i + 1) = 0 := hx (i + 1) (by omega)
  have him : x (i - 1) = 0 := hx (i - 1) (by omega)
  split_ifs <;> simp [hi0, hi1, him]

lemma evenLayer_support (x : HalfLine) (i : ℕ)
    (hx : ∀ m : ℕ, Int.natAbs ((m : ℤ) - (i : ℤ)) ≤ 1 → x m = 0) :
    evenLayer x i = 0 := by
  rw [evenLayer_apply]
  have hi0 : x i = 0 := hx i (by simp)
  have hi1 : x (i + 1) = 0 := hx (i + 1) (by omega)
  have him : x (i - 1) = 0 := hx (i - 1) (by omega)
  split_ifs with h0
  · subst h0; exact hi0
  · simp [hi0, hi1]
  · simp [hi0, him]

lemma oddLayer_symm_support (x : HalfLine) (i : ℕ)
    (hx : ∀ m : ℕ, Int.natAbs ((m : ℤ) - (i : ℤ)) ≤ 1 → x m = 0) :
    oddLayer.symm x i = 0 := by
  rw [oddLayer_symm_apply]
  have hi0 : x i = 0 := hx i (by simp)
  have hi1 : x (i + 1) = 0 := hx (i + 1) (by omega)
  have him : x (i - 1) = 0 := hx (i - 1) (by omega)
  split_ifs <;> simp [hi0, hi1, him]

lemma evenLayer_symm_support (x : HalfLine) (i : ℕ)
    (hx : ∀ m : ℕ, Int.natAbs ((m : ℤ) - (i : ℤ)) ≤ 1 → x m = 0) :
    evenLayer.symm x i = 0 := by
  rw [evenLayer_symm_apply]
  have hi0 : x i = 0 := hx i (by simp)
  have hi1 : x (i + 1) = 0 := hx (i + 1) (by omega)
  have him : x (i - 1) = 0 := hx (i - 1) (by omega)
  split_ifs with h0
  · subst h0; exact hi0
  · simp [hi0, hi1]
  · simp [hi0, him]

/-- **Exact Support Radius `≤ 2` for `brickworkU` and `brickworkU.symm`:**
`(brickworkU (stdBasis j)) i = 0` and `(brickworkU.symm (stdBasis j)) i = 0` whenever `|i - j| > 2`. -/
theorem brickworkU_support_radius_le_two (i j : ℕ)
    (hij : 2 < Int.natAbs ((i : ℤ) - (j : ℤ))) :
    brickworkU (stdBasis j) i = 0 ∧ brickworkU.symm (stdBasis j) i = 0 := by
  constructor
  · change evenLayer (oddLayer (stdBasis j)) i = 0
    refine evenLayer_support _ i fun m hm => ?_
    refine oddLayer_support _ m fun r hr => ?_
    have hrj : r ≠ j := by omega
    exact lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 j (1 : ℂ) hrj
  · change oddLayer.symm (evenLayer.symm (stdBasis j)) i = 0
    refine oddLayer_symm_support _ i fun m hm => ?_
    refine evenLayer_symm_support _ m fun r hr => ?_
    have hrj : r ≠ j := by omega
    exact lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 j (1 : ℂ) hrj

/-- **All-Power Radius-Four Confinement of `brickworkConj (diagOp d)`:**
Conjugating ANY bounded diagonal operator `D` on `HalfLine` by `brickworkU` yields an operator
satisfying `⟪e_i, (U D U*)^k e_j⟫ = 0` for ALL `k : ℕ` and ALL `|i - j| > 4`. -/
theorem brickworkConj_diag_all_power_confinement (d : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hd : ∀ n, ‖d n‖ ≤ M) :
    ∀ k i j : ℕ, 4 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ⟪stdBasis i, (brickworkConj (diagOp d M hM hd) ^ k) (stdBasis j)⟫_ℂ = 0 := by
  intro k i j hij
  rw [brickworkConj_pow, brickworkConj_apply]
  have hdiag_pow : ∀ (r : ℕ) (x : HalfLine) (m : ℕ), (diagOp d M hM hd ^ r) x m = (d m) ^ r * x m := by
    intro r
    induction r with
    | zero => intro x m; simp
    | succ r ih =>
      intro x m
      rw [pow_succ']
      change diagOp d M hM hd ((diagOp d M hM hd ^ r) x) m = _
      rw [diagOp_apply, ih, pow_succ']
      ring
  have hinner : ⟪stdBasis i, brickworkU ((diagOp d M hM hd ^ k) (brickworkU.symm (stdBasis j)))⟫_ℂ =
      ⟪brickworkU.symm (stdBasis i), (diagOp d M hM hd ^ k) (brickworkU.symm (stdBasis j))⟫_ℂ := by
    rw [← brickworkU.symm.inner_map_map, brickworkU.symm_apply_apply]
  rw [hinner, lp.inner_eq_tsum (𝕜 := ℂ)]
  have hzero : (fun m : ℕ => ⟪brickworkU.symm (stdBasis i) m,
      ((diagOp d M hM hd ^ k) (brickworkU.symm (stdBasis j))) m⟫_ℂ) = fun _ => (0 : ℂ) := by
    funext m
    rw [hdiag_pow k]
    by_cases hmi : 2 < Int.natAbs ((m : ℤ) - (i : ℤ))
    · have h1 := (brickworkU_support_radius_le_two m i hmi).2
      rw [h1, inner_zero_left]
    · have hmj : 2 < Int.natAbs ((m : ℤ) - (j : ℤ)) := by omega
      have h2 := (brickworkU_support_radius_le_two m j hmj).2
      rw [h2, mul_zero, inner_zero_right]
  rw [hzero, tsum_zero]

/-- **Exact Non-Diagonal Cut Leakage `≥ 1/4 ≥ 1/8` Across EVERY Even Cut `m = 2k + 2`:**
At every even cut `m = 2k + 2` (`k : ℕ`), `oddLayer` commutes with `coordProj m`, so the
conjugated spectral projection `E_m := brickworkConj (coordProj m)` obeys
`⟪stdBasis (2k + 2), E_{2k + 2} (stdBasis (2k + 1))⟫_ℂ = 1 / 2`, giving squared cut leakage
`‖⟪e_{2k+2}, E_{2k+2} e_{2k+1}⟫‖² = 1 / 4 ≥ 1 / 8` and proving `E_{2k+2}` does NOT commute
with `coordProj (2k + 2)`. -/
theorem brickworkConj_even_cut_leakage (k : ℕ) :
    let m : ℕ := 2 * k + 2
    let E : HalfLine →L[ℂ] HalfLine := brickworkConj (coordProj m)
    ⟪stdBasis m, E (stdBasis (m - 1))⟫_ℂ = (1 / 2 : ℂ) ∧
      (1 / 8 : ℝ) ≤ ‖⟪stdBasis m, E (stdBasis (m - 1))⟫_ℂ‖ ^ 2 ∧
      E * coordProj m ≠ coordProj m * E := by
  intro m E
  have hodd_comm : ∀ x : HalfLine,
      oddLayer (coordProj m (oddLayer.symm x)) = coordProj m x := by
    intro x
    apply oddLayer.symm.injective
    rw [oddLayer.symm_apply_apply]
    ext n
    by_cases hn : n < m
    · have hpair_lt : ∀ r : ℕ, r < m → (if r % 2 = 0 then r + 1 < m else r - 1 < m) := by
        intro r hr; dsimp only [m] at hr ⊢; split_ifs <;> omega
      by_cases hp : n % 2 = 0
      · have hn1 : n + 1 < m := by simpa [hp] using hpair_lt n hn
        change (if n < m then (if n % 2 = 0 then cRotS * (x n + x (n + 1)) else _) else 0) =
          if n % 2 = 0 then cRotS * ((if n < m then x n else 0) + (if n + 1 < m then x (n + 1) else 0)) else _
        simp [hn, hn1, hp]
      · have hnm : n - 1 < m := by simpa [hp] using hpair_lt n hn
        change (if n < m then (if n % 2 = 0 then _ else cRotS * (-x (n - 1) + x n)) else 0) =
          if n % 2 = 0 then _ else cRotS * (-(if n - 1 < m then x (n - 1) else 0) + (if n < m then x n else 0))
        simp [hn, hnm, hp]
    · by_cases hp : n % 2 = 0
      · have hn1 : ¬ (n + 1 < m) := by dsimp only [m] at hn ⊢; omega
        change (if n < m then _ else 0) =
          if n % 2 = 0 then cRotS * ((if n < m then x n else 0) + (if n + 1 < m then x (n + 1) else 0)) else _
        simp [hn, hn1, hp]
      · have hnm : ¬ (n - 1 < m) := by dsimp only [m] at hn ⊢; omega
        change (if n < m then _ else 0) =
          if n % 2 = 0 then _ else cRotS * (-(if n - 1 < m then x (n - 1) else 0) + (if n < m then x n else 0))
        simp [hn, hnm, hp]
  have hE_eq : ∀ x : HalfLine, E x = evenLayer (coordProj m (evenLayer.symm x)) := by
    intro x
    change evenLayer (oddLayer (coordProj m (oddLayer.symm (evenLayer.symm x)))) = _
    rw [hodd_comm]
  have hentry : ⟪stdBasis m, E (stdBasis (m - 1))⟫_ℂ = (1 / 2 : ℂ) := by
    rw [inner_stdBasis_eq_coord_bw, hE_eq]
    have hm0 : m ≠ 0 := by dsimp only [m]; omega
    have hm_even : m % 2 ≠ 1 := by dsimp only [m]; omega
    have hm1_lt : m - 1 < m := by dsimp only [m]; omega
    have hm1_0 : m - 1 ≠ 0 := by dsimp only [m]; omega
    have hm1_odd : (m - 1) % 2 = 1 := by dsimp only [m]; omega
    have hm1_add : m - 1 + 1 = m := by dsimp only [m]; omega
    have hm_ne : m ≠ m - 1 := by dsimp only [m]; omega
    rw [evenLayer_apply]
    simp only [hm0, hm_even, ↓reduceIte]
    have hproj1 : coordProj m (evenLayer.symm (stdBasis (m - 1))) (m - 1) =
        evenLayer.symm (stdBasis (m - 1)) (m - 1) := by
      change (if m - 1 < m then evenLayer.symm (stdBasis (m - 1)) (m - 1) else 0) = _
      simp [hm1_lt]
    have hproj2 : coordProj m (evenLayer.symm (stdBasis (m - 1))) m = 0 := by
      change (if m < m then evenLayer.symm (stdBasis (m - 1)) m else 0) = 0
      simp
    rw [hproj1, hproj2, add_zero]
    have hsymm : evenLayer.symm (stdBasis (m - 1)) (m - 1) = cRotS := by
      rw [evenLayer_symm_apply]
      simp only [hm1_0, hm1_odd, hm1_add, ↓reduceIte, stdBasis, lp.single_apply_self]
      rw [lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 (m - 1) (1 : ℂ) hm_ne]
      ring
    rw [hsymm, cRotS_mul_self]
  refine ⟨hentry, ?_, ?_⟩
  · rw [hentry]
    norm_num
  · intro hcomm
    have hact := congrArg (fun T : HalfLine →L[ℂ] HalfLine => ⟪stdBasis m, T (stdBasis (m - 1))⟫_ℂ) hcomm
    have hlhs : (E * coordProj m) (stdBasis (m - 1)) = E (stdBasis (m - 1)) := by
      change E (coordProj m (stdBasis (m - 1))) = E (stdBasis (m - 1))
      congr 1
      ext r
      change (if r < m then (stdBasis (m - 1)) r else 0) = (stdBasis (m - 1)) r
      by_cases hr : r = m - 1
      · subst hr
        have hlt : m - 1 < m := by dsimp only [m]; omega
        simp [hlt]
      · simp [stdBasis, lp.single_apply, hr]
    have hrhs : ⟪stdBasis m, (coordProj m * E) (stdBasis (m - 1))⟫_ℂ = 0 := by
      rw [inner_stdBasis_eq_coord_bw]
      change (if m < m then E (stdBasis (m - 1)) m else 0) = 0
      simp
    rw [hlhs, hentry, hrhs] at hact
    norm_num at hact

/-- **Generic Spectral-Projection Commutation for Any Brickwork-Conjugated Diagonal Operator:**
For EVERY bounded diagonal operator `D = diagOp d M hM hd` and every cut `m : ℕ`, the spectral
projection `brickworkConj (coordProj m)` commutes with `brickworkConj D`. -/
theorem brickworkConj_diag_comm_cut (d : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hd : ∀ n, ‖d n‖ ≤ M) (m : ℕ) :
    brickworkConj (coordProj m) * brickworkConj (diagOp d M hM hd) =
      brickworkConj (diagOp d M hM hd) * brickworkConj (coordProj m) := by
  apply ContinuousLinearMap.ext; intro x
  rw [ContinuousLinearMap.mul_apply_eq_comp, ContinuousLinearMap.mul_apply_eq_comp,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    brickworkConj_apply, brickworkConj_apply, brickworkConj_apply, brickworkConj_apply,
    brickworkU.symm_apply_apply, brickworkU.symm_apply_apply]
  congr 1
  ext n
  change (if n < m then d n * (brickworkU.symm x) n else 0) =
    d n * (if n < m then (brickworkU.symm x) n else 0)
  split_ifs <;> ring

/-- **Exact Off-Diagonal Matrix Entry `(0, 1)` of `brickworkConj (diagOp d)`:**
`⟪e_0, (U D U*) e_1⟫ = (cRotS / 2) * (d 0 - d 1)`. -/
theorem brickworkConj_diag_entry_01 (d : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M) (hd : ∀ n, ‖d n‖ ≤ M) :
    ⟪stdBasis 0, brickworkConj (diagOp d M hM hd) (stdBasis 1)⟫_ℂ =
      (cRotS / 2) * (d 0 - d 1) := by
  rw [brickworkConj_apply]
  have hinner : ⟪stdBasis 0, brickworkU (diagOp d M hM hd (brickworkU.symm (stdBasis 1)))⟫_ℂ =
      ⟪brickworkU.symm (stdBasis 0), diagOp d M hM hd (brickworkU.symm (stdBasis 1))⟫_ℂ := by
    rw [← brickworkU.symm.inner_map_map, brickworkU.symm_apply_apply]
  rw [hinner, lp.inner_eq_tsum (𝕜 := ℂ)]
  have he0 : ∀ r : ℕ, evenLayer.symm (stdBasis 0) r = if r = 0 then (1 : ℂ) else 0 := by
    intro r
    rw [evenLayer_symm_apply]
    by_cases hr0 : r = 0
    · subst hr0; simp [stdBasis, lp.single_apply]
    · have hr1 : r + 1 ≠ 0 := by omega
      by_cases hrm : r % 2 = 1
      · simp only [hr0, hrm, ↓reduceIte, stdBasis]
        rw [lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 0 (1 : ℂ) hr0,
          lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 0 (1 : ℂ) hr1]
        ring
      · have hrm1 : r - 1 ≠ 0 := by omega
        simp only [hr0, hrm, ↓reduceIte, stdBasis]
        rw [lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 0 (1 : ℂ) hrm1,
          lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 0 (1 : ℂ) hr0]
        ring
  have hu0 : ∀ m : ℕ, brickworkU.symm (stdBasis 0) m =
      if m = 0 then cRotS else if m = 1 then -cRotS else 0 := by
    intro m
    change oddLayer.symm (evenLayer.symm (stdBasis 0)) m = _
    rw [oddLayer_symm_apply]
    by_cases hm0 : m = 0
    · subst hm0; simp [he0]
    · by_cases hm1 : m = 1
      · subst hm1; simp [he0]
      · have hmm1 : m - 1 ≠ 0 := by omega
        split_ifs <;> simp [hm0, hmm1, he0]
  have he1_0 : evenLayer.symm (stdBasis 1) 0 = 0 := by
    rw [evenLayer_symm_apply]; simp [stdBasis, lp.single_apply]
  have he1_1 : evenLayer.symm (stdBasis 1) 1 = cRotS := by
    rw [evenLayer_symm_apply]; simp [stdBasis, lp.single_apply]
  have hu1_0 : brickworkU.symm (stdBasis 1) 0 = (1 / 2 : ℂ) := by
    change oddLayer.symm (evenLayer.symm (stdBasis 1)) 0 = _
    rw [oddLayer_symm_apply]
    simp only [Nat.zero_mod, ↓reduceIte, he1_0, he1_1, zero_add]
    exact cRotS_mul_self
  have hu1_1 : brickworkU.symm (stdBasis 1) 1 = (1 / 2 : ℂ) := by
    change oddLayer.symm (evenLayer.symm (stdBasis 1)) 1 = _
    rw [oddLayer_symm_apply]
    simp only [Nat.one_mod, one_ne_zero, ↓reduceIte, he1_0, he1_1, neg_zero, zero_add]
    exact cRotS_mul_self
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    rw [diagOp_apply, diagOp_apply, hu0 0, hu0 1, hu1_0, hu1_1]
    simp only [↓reduceIte, one_ne_zero, RCLike.inner_apply, map_neg, cRotS_conj]
    ring
  · intro m hm
    have hm0 : m ≠ 0 := fun h => hm (by simp [h])
    have hm1 : m ≠ 1 := fun h => hm (by simp [h])
    rw [hu0 m]
    simp [hm0, hm1]

/-- **Exact Interior Off-Diagonal Entry `(2k + 1, 2k + 2)` of `brickworkConj (diagOp d)`:**
For every `k : ℕ`,
`⟪e_{2k+1}, (U D U*) e_{2k+2}⟫ = (1 / 4) * (d (2k) + d (2k + 1) - d (2k + 2) - d (2k + 3))`.
In particular, for ANY positive antitone sequence `d n → 0`, this off-diagonal entry is nonzero
for infinitely many `k`, proving genuine non-diagonality without assuming simple eigenvalues! -/
theorem brickworkConj_diag_entry_odd_even (d : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hd : ∀ n, ‖d n‖ ≤ M) (k : ℕ) :
    ⟪stdBasis (2 * k + 1), brickworkConj (diagOp d M hM hd) (stdBasis (2 * k + 2))⟫_ℂ =
      (1 / 4 : ℂ) * (d (2 * k) + d (2 * k + 1) - d (2 * k + 2) - d (2 * k + 3)) := by
  rw [brickworkConj_apply]
  have hinner : ⟪stdBasis (2 * k + 1),
      brickworkU (diagOp d M hM hd (brickworkU.symm (stdBasis (2 * k + 2))))⟫_ℂ =
      ⟪brickworkU.symm (stdBasis (2 * k + 1)),
        diagOp d M hM hd (brickworkU.symm (stdBasis (2 * k + 2)))⟫_ℂ := by
    rw [← brickworkU.symm.inner_map_map, brickworkU.symm_apply_apply]
  rw [hinner, lp.inner_eq_tsum (𝕜 := ℂ)]
  have he1 : ∀ r : ℕ, evenLayer.symm (stdBasis (2 * k + 1)) r =
      if r = 2 * k + 1 then cRotS else if r = 2 * k + 2 then -cRotS else 0 := by
    intro r
    rw [evenLayer_symm_apply]
    by_cases hr0 : r = 0
    · subst hr0
      have hne1 : (0 : ℕ) ≠ 2 * k + 1 := by omega
      have hne2 : (0 : ℕ) ≠ 2 * k + 2 := by omega
      simp [hne1, hne2, stdBasis, lp.single_apply]
    · by_cases hr1 : r = 2 * k + 1
      · subst hr1
        have hodd : (2 * k + 1) % 2 = 1 := by omega
        have hne : 2 * k + 1 + 1 ≠ 2 * k + 1 := by omega
        simp only [hr0, hodd, ↓reduceIte, stdBasis, lp.single_apply_self]
        rw [lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 (2 * k + 1) (1 : ℂ) hne]
        ring
      · by_cases hr2 : r = 2 * k + 2
        · subst hr2
          have hev : (2 * k + 2) % 2 ≠ 1 := by omega
          have hsub : 2 * k + 2 - 1 = 2 * k + 1 := by omega
          simp only [hr0, hev, hr1, hsub, ↓reduceIte, stdBasis, lp.single_apply_self]
          rw [lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 (2 * k + 1) (1 : ℂ) (by omega)]
          ring
        · simp only [hr0, hr1, hr2, ↓reduceIte]
          by_cases hmod : r % 2 = 1
          · have hrp : r + 1 ≠ 2 * k + 1 := by omega
            simp only [hmod, ↓reduceIte, stdBasis]
            rw [lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 (2 * k + 1) (1 : ℂ) hr1,
              lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 (2 * k + 1) (1 : ℂ) hrp]
            ring
          · have hrm : r - 1 ≠ 2 * k + 1 := by omega
            simp only [hmod, ↓reduceIte, stdBasis]
            rw [lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 (2 * k + 1) (1 : ℂ) hrm,
              lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 (2 * k + 1) (1 : ℂ) hr1]
            ring
  have he2 : ∀ r : ℕ, evenLayer.symm (stdBasis (2 * k + 2)) r =
      if r = 2 * k + 1 then cRotS else if r = 2 * k + 2 then cRotS else 0 := by
    intro r
    rw [evenLayer_symm_apply]
    by_cases hr0 : r = 0
    · subst hr0
      have hne1 : (0 : ℕ) ≠ 2 * k + 1 := by omega
      have hne2 : (0 : ℕ) ≠ 2 * k + 2 := by omega
      simp [hne1, hne2, stdBasis, lp.single_apply]
    · by_cases hr1 : r = 2 * k + 1
      · subst hr1
        have hodd : (2 * k + 1) % 2 = 1 := by omega
        have hadd : 2 * k + 1 + 1 = 2 * k + 2 := by omega
        simp only [hr0, hodd, hadd, ↓reduceIte, stdBasis, lp.single_apply_self]
        rw [lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 (2 * k + 2) (1 : ℂ) (by omega)]
        ring
      · by_cases hr2 : r = 2 * k + 2
        · subst hr2
          have hev : (2 * k + 2) % 2 ≠ 1 := by omega
          have hsub : 2 * k + 2 - 1 = 2 * k + 1 := by omega
          simp only [hr0, hev, hr1, hsub, ↓reduceIte, stdBasis, lp.single_apply_self]
          rw [lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 (2 * k + 2) (1 : ℂ) (by omega)]
          ring
        · simp only [hr0, hr1, hr2, ↓reduceIte]
          by_cases hmod : r % 2 = 1
          · have hrp : r + 1 ≠ 2 * k + 2 := by omega
            simp only [hmod, ↓reduceIte, stdBasis]
            rw [lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 (2 * k + 2) (1 : ℂ) hr2,
              lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 (2 * k + 2) (1 : ℂ) hrp]
            ring
          · have hrm : r - 1 ≠ 2 * k + 2 := by omega
            simp only [hmod, ↓reduceIte, stdBasis]
            rw [lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 (2 * k + 2) (1 : ℂ) hrm,
              lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 (2 * k + 2) (1 : ℂ) hr2]
            ring
  have hu1 : ∀ m : ℕ, brickworkU.symm (stdBasis (2 * k + 1)) m =
      if m = 2 * k then (1 / 2 : ℂ)
      else if m = 2 * k + 1 then (1 / 2 : ℂ)
      else if m = 2 * k + 2 then -(1 / 2 : ℂ)
      else if m = 2 * k + 3 then (1 / 2 : ℂ)
      else 0 := by
    intro m
    change oddLayer.symm (evenLayer.symm (stdBasis (2 * k + 1))) m = _
    rw [oddLayer_symm_apply]
    by_cases h0 : m = 2 * k
    · subst h0
      have hm : (2 * k) % 2 = 0 := by omega
      simp only [hm, ↓reduceIte, he1]
      have hne1 : 2 * k ≠ 2 * k + 1 := by omega
      have hne2 : 2 * k ≠ 2 * k + 2 := by omega
      simp only [hne1, hne2, ↓reduceIte, zero_add]
      exact cRotS_mul_self
    · by_cases h1 : m = 2 * k + 1
      · subst h1
        have hm : (2 * k + 1) % 2 ≠ 0 := by omega
        have hsub : 2 * k + 1 - 1 = 2 * k := by omega
        simp only [hm, h0, hsub, ↓reduceIte, he1]
        have hne1 : 2 * k ≠ 2 * k + 1 := by omega
        have hne2 : 2 * k ≠ 2 * k + 2 := by omega
        simp only [hne1, hne2, ↓reduceIte, neg_zero, zero_add]
        exact cRotS_mul_self
      · by_cases h2 : m = 2 * k + 2
        · subst h2
          have hm : (2 * k + 2) % 2 = 0 := by omega
          simp only [hm, h0, h1, ↓reduceIte, he1]
          have hne1 : 2 * k + 2 ≠ 2 * k + 1 := by omega
          have hne2 : 2 * k + 2 + 1 ≠ 2 * k + 1 := by omega
          have hne3 : 2 * k + 2 + 1 ≠ 2 * k + 2 := by omega
          simp only [hne1, hne2, hne3, ↓reduceIte, add_zero, mul_neg]
          rw [cRotS_mul_self]
        · by_cases h3 : m = 2 * k + 3
          · subst h3
            have hm : (2 * k + 3) % 2 ≠ 0 := by omega
            have hsub : 2 * k + 3 - 1 = 2 * k + 2 := by omega
            simp only [hm, h0, h1, h2, hsub, ↓reduceIte, he1]
            have hne1 : 2 * k + 2 ≠ 2 * k + 1 := by omega
            have hne2 : 2 * k + 3 ≠ 2 * k + 1 := by omega
            have hne3 : 2 * k + 3 ≠ 2 * k + 2 := by omega
            simp only [hne1, hne2, hne3, ↓reduceIte, neg_neg, add_zero]
            exact cRotS_mul_self
          · simp only [h0, h1, h2, h3, ↓reduceIte]
            by_cases hm : m % 2 = 0
            · have ha : m ≠ 2 * k + 1 := by omega
              have hb : m ≠ 2 * k + 2 := by omega
              have hc : m + 1 ≠ 2 * k + 1 := by omega
              have hd' : m + 1 ≠ 2 * k + 2 := by omega
              simp only [hm, ↓reduceIte, he1, ha, hb, hc, hd', add_zero, mul_zero]
            · have ha : m - 1 ≠ 2 * k + 1 := by omega
              have hb : m - 1 ≠ 2 * k + 2 := by omega
              have hc : m ≠ 2 * k + 1 := by omega
              have hd' : m ≠ 2 * k + 2 := by omega
              simp only [hm, ↓reduceIte, he1, ha, hb, hc, hd', neg_zero, add_zero, mul_zero]
  have hu2 : ∀ m : ℕ, brickworkU.symm (stdBasis (2 * k + 2)) m =
      if m = 2 * k then (1 / 2 : ℂ)
      else if m = 2 * k + 1 then (1 / 2 : ℂ)
      else if m = 2 * k + 2 then (1 / 2 : ℂ)
      else if m = 2 * k + 3 then -(1 / 2 : ℂ)
      else 0 := by
    intro m
    change oddLayer.symm (evenLayer.symm (stdBasis (2 * k + 2))) m = _
    rw [oddLayer_symm_apply]
    by_cases h0 : m = 2 * k
    · subst h0
      have hm : (2 * k) % 2 = 0 := by omega
      simp only [hm, ↓reduceIte, he2]
      have hne1 : 2 * k ≠ 2 * k + 1 := by omega
      have hne2 : 2 * k ≠ 2 * k + 2 := by omega
      simp only [hne1, hne2, ↓reduceIte, zero_add]
      exact cRotS_mul_self
    · by_cases h1 : m = 2 * k + 1
      · subst h1
        have hm : (2 * k + 1) % 2 ≠ 0 := by omega
        have hsub : 2 * k + 1 - 1 = 2 * k := by omega
        simp only [hm, h0, hsub, ↓reduceIte, he2]
        have hne1 : 2 * k ≠ 2 * k + 1 := by omega
        have hne2 : 2 * k ≠ 2 * k + 2 := by omega
        simp only [hne1, hne2, ↓reduceIte, neg_zero, zero_add]
        exact cRotS_mul_self
      · by_cases h2 : m = 2 * k + 2
        · subst h2
          have hm : (2 * k + 2) % 2 = 0 := by omega
          simp only [hm, h0, h1, ↓reduceIte, he2]
          have hne1 : 2 * k + 2 ≠ 2 * k + 1 := by omega
          have hne2 : 2 * k + 2 + 1 ≠ 2 * k + 1 := by omega
          have hne3 : 2 * k + 2 + 1 ≠ 2 * k + 2 := by omega
          simp only [hne1, hne2, hne3, ↓reduceIte, add_zero]
          exact cRotS_mul_self
        · by_cases h3 : m = 2 * k + 3
          · subst h3
            have hm : (2 * k + 3) % 2 ≠ 0 := by omega
            have hsub : 2 * k + 3 - 1 = 2 * k + 2 := by omega
            simp only [hm, h0, h1, h2, hsub, ↓reduceIte, he2]
            have hne1 : 2 * k + 2 ≠ 2 * k + 1 := by omega
            have hne2 : 2 * k + 3 ≠ 2 * k + 1 := by omega
            have hne3 : 2 * k + 3 ≠ 2 * k + 2 := by omega
            simp only [hne1, hne2, hne3, ↓reduceIte, add_zero, mul_neg]
            rw [cRotS_mul_self]
          · simp only [h0, h1, h2, h3, ↓reduceIte]
            by_cases hm : m % 2 = 0
            · have ha : m ≠ 2 * k + 1 := by omega
              have hb : m ≠ 2 * k + 2 := by omega
              have hc : m + 1 ≠ 2 * k + 1 := by omega
              have hd' : m + 1 ≠ 2 * k + 2 := by omega
              simp only [hm, ↓reduceIte, he2, ha, hb, hc, hd', add_zero, mul_zero]
            · have ha : m - 1 ≠ 2 * k + 1 := by omega
              have hb : m - 1 ≠ 2 * k + 2 := by omega
              have hc : m ≠ 2 * k + 1 := by omega
              have hd' : m ≠ 2 * k + 2 := by omega
              simp only [hm, ↓reduceIte, he2, ha, hb, hc, hd', neg_zero, add_zero, mul_zero]
  let S : Finset ℕ := {2 * k, 2 * k + 1, 2 * k + 2, 2 * k + 3}
  rw [tsum_eq_sum (s := S)]
  · have hS0 : (2 * k) ∉ ({2 * k + 1, 2 * k + 2, 2 * k + 3} : Finset ℕ) := by simp; omega
    have hS1 : (2 * k + 1) ∉ ({2 * k + 2, 2 * k + 3} : Finset ℕ) := by simp; omega
    have hS2 : (2 * k + 2) ≠ (2 * k + 3) := by omega
    simp only [S, Finset.sum_insert hS0, Finset.sum_insert hS1, Finset.sum_pair hS2]
    rw [diagOp_apply, diagOp_apply, diagOp_apply, diagOp_apply,
      hu1 (2 * k), hu1 (2 * k + 1), hu1 (2 * k + 2), hu1 (2 * k + 3),
      hu2 (2 * k), hu2 (2 * k + 1), hu2 (2 * k + 2), hu2 (2 * k + 3)]
    have h10 : 2 * k + 1 ≠ 2 * k := by omega
    have h20 : 2 * k + 2 ≠ 2 * k := by omega
    have h21 : 2 * k + 2 ≠ 2 * k + 1 := by omega
    have h30 : 2 * k + 3 ≠ 2 * k := by omega
    have h31 : 2 * k + 3 ≠ 2 * k + 1 := by omega
    have h32 : 2 * k + 3 ≠ 2 * k + 2 := by omega
    simp only [h10, h20, h21, h30, h31, h32, ↓reduceIte, RCLike.inner_apply, map_neg, map_div₀,
      map_one, map_ofNat]
    ring
  · intro m hm
    have h0 : m ≠ 2 * k := fun h => hm (by simp [S, h])
    have h1 : m ≠ 2 * k + 1 := fun h => hm (by simp [S, h])
    have h2 : m ≠ 2 * k + 2 := fun h => hm (by simp [S, h])
    have h3 : m ≠ 2 * k + 3 := fun h => hm (by simp [S, h])
    rw [hu1 m]
    simp [h0, h1, h2, h3]

/-- Unitary reindexing `HalfLine ≃ₗᵢ[ℂ] ℓ²(I, ℂ)` along any bijection `e : ℕ ≃ I`. -/
noncomputable def lpReindex {I : Type} (e : ℕ ≃ I) :
    HalfLine ≃ₗᵢ[ℂ] lp (fun _ : I => ℂ) 2 :=
  LinearIsometryEquiv.mk
    { toFun := fun x => ⟨fun i => x (e.symm i), by
        refine HilbertPolya.PrimeJacobi.memℓp_two_of_summable_sq ?_
        exact (Equiv.summable_iff e.symm).mpr (lp_summable_sq x)⟩
      invFun := fun y => ⟨fun n => y (e n), by
        refine HilbertPolya.PrimeJacobi.memℓp_two_of_summable_sq ?_
        exact (Equiv.summable_iff e).mpr (lp_summable_sq y)⟩
      map_add' := fun _ _ => by ext i; rfl
      map_smul' := fun _ _ => by ext i; rfl
      left_inv := fun x => by ext n; change x (e.symm (e n)) = x n; rw [e.symm_apply_apply]
      right_inv := fun y => by ext i; change y (e (e.symm i)) = y i; rw [e.apply_symm_apply] }
    (fun x => by
      let y : lp (fun _ : I => ℂ) 2 := ⟨fun i => x (e.symm i), by
        refine HilbertPolya.PrimeJacobi.memℓp_two_of_summable_sq ?_
        exact (Equiv.summable_iff e.symm).mpr (lp_summable_sq x)⟩
      have heq_sq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [lp_norm_sq_tsum y, lp_norm_sq_tsum x]
        exact Equiv.tsum_eq e.symm (fun n => ‖x n‖ ^ 2)
      change ‖y‖ = ‖x‖
      nlinarith [norm_nonneg y, norm_nonneg x])

lemma lpReindex_apply {I : Type} (e : ℕ ≃ I) (x : HalfLine) (i : I) :
    lpReindex e x i = x (e.symm i) := rfl

#hp_natural oddLayer
#hp_natural evenLayer
#hp_natural brickworkU
#hp_natural brickworkConj
#print axioms brickworkU_support_radius_le_two
#print axioms brickworkConj_diag_all_power_confinement
#print axioms brickworkConj_even_cut_leakage
#print axioms brickworkConj_diag_comm_cut
#print axioms brickworkConj_diag_entry_01
#print axioms brickworkConj_diag_entry_odd_even

end PrimeHamiltonian.BrickworkUnitary
