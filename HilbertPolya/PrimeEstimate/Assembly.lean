import HilbertPolya.PrimeEstimate.CrossingIdentity
import HilbertPolya.PrimeEstimate.ThetaODE
import HilbertPolya.PrimeEstimate.LaplaceIdentity
import HilbertPolya.PrimeEstimate.SignedCertified
import HilbertPolya.PrimeEstimate.ThetaTransform

/-!
# `HilbertPolya.PrimeEstimate.Assembly`

Assembly of the critical-line deduction from the one-sided prime-sum estimate.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology MeasureTheory
open scoped BigOperators ArithmeticFunction.vonMangoldt

namespace HilbertPolya.PrimeEstimate

/-- Assumption `(P)` (PrimeJacobi §1.3, rescaled `ε ↦ ε/9`) projected onto the explicit finite prime sum.
This is the left side of the chained equalities `Gz_eq` after unfolding `Formalism.Gz` and `Formalism.Sz`
in the upstream formalization. -/
def PrimeSumEstimate : Prop :=
  ∃ cap : ℝ, 0 < cap ∧
    ∀ ε : ℝ, 0 < ε → ε < cap → ∀ y : ℝ, ∃ Y : ℝ, y ≤ Y ∧
    ∀ x : ℝ, Y ≤ x → x ≤ Y ^ ((3 : ℝ) / 2) →
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * (x / (n : ℝ) - 1)) - x * Real.log x +
          (1 + Real.eulerMascheroniConstant) * x ≤ x ^ ((1 : ℝ)/2 + 9*ε)

theorem window_of_estimate (h : PrimeSumEstimate) : PrimeRampWindow := by
  obtain ⟨cap, hcap, he⟩ := h
  exact ⟨cap, hcap, fun ε he₁ he₂ y _ => he ε he₁ he₂ y⟩

theorem estimate_of_window (h : PrimeRampWindow) : PrimeSumEstimate := by
  obtain ⟨cap, hcap, he⟩ := h
  refine ⟨cap, hcap, ?_⟩
  intro ε he₁ he₂ y
  obtain ⟨Y, hY, hsum⟩ := he ε he₁ he₂ (max y 1) (le_max_right _ _)
  exact ⟨Y, (le_max_left _ _).trans hY, hsum⟩

#hp_natural PrimeSumEstimate
#hp_natural window_of_estimate
#hp_natural estimate_of_window

/-- Abstract the *two* numbered equalities of the external `Gz_eq`.
The arithmetic source itself is deliberately kept out of these imports.
Applying this theorem to `Gz_eq` and `RHBridge.window` leaves no choice
of an exponent, a character, a normalization, or a cutoff. -/
theorem estimate_of_comparison {A D : ℝ → ℝ}
    (hG : ∀ x : ℝ, primeRampG x = A x ∧ A x = D x)
    (hw : ∃ cap : ℝ, 0 < cap ∧
      ∀ ε : ℝ, 0 < ε → ε < cap → ∀ y : ℝ, ∃ Y : ℝ, y ≤ Y ∧
      ∀ x : ℝ, Y ≤ x → x ≤ Y ^ ((3 : ℝ) / 2) →
        D x ≤ x ^ ((1 : ℝ) / 2 + 9 * ε)) : PrimeSumEstimate := by
  obtain ⟨cap, hc, hw⟩ := hw
  refine ⟨cap, hc, ?_⟩
  intro ε he hu y
  obtain ⟨Y, hY, hp⟩ := hw ε he hu y
  refine ⟨Y, hY, ?_⟩
  intro x hx hl
  exact le_trans (le_of_eq ((hG x).1.trans (hG x).2)) (hp x hx hl)

#hp_natural estimate_of_comparison
#print axioms estimate_of_comparison

/-- The Euler-region integral uses only positive r. On this set the
indicator in primeRampLog has value one. -/
theorem euler_half {s : ℂ} (hs : 1 < s.re) :
    s * (s - 1) * xiEntire s *
      (∫ r in Ioi (0 : ℝ), (primeRampLog r : ℂ) * Complex.exp (-s * (r : ℂ))) =
      PrimeEstimateTransform.primeAuxA s * xiEntire s - deriv xiEntire s := by
  have hi : (∫ r in Ioi (0:ℝ), (primeRampLog r : ℂ) * Complex.exp (-s * (r:ℂ))) =
      PrimeEstimateLaplace.rampLaplace s := by
    unfold PrimeEstimateLaplace.rampLaplace
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr0 : 0 ≤ r := le_of_lt (show (0 : ℝ) < r from hr)
    simp only [primeRampLog, hr0, ↓reduceIte, primeRampG, primeRampSz, PrimeEstimateLaplace.rampG]
  rw [hi]
  exact PrimeEstimateLaplace.xiEntire_laplace_identity hs

/-- No extra arithmetic assertion is hidden in the signed estimate. -/
theorem signed_theta :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, |signedValue thetaKtilde t| ≤ B :=
  PrimeEstimateSigned.eventually_abs_signedConv_le

/-- One sequence of cutoffs works on every compact set. -/
theorem approximation_of_window (hw : PrimeRampWindow) :
    ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧
      ∀ K ⊆ {s : ℂ | (1/2:ℝ) < s.re}, IsCompact K →
        TendstoUniformlyOn (fun n s => xiEntire s * PrimeEstimateTransform.approxP (u n) s)
          (deriv xiEntire) atTop K := by
  have hh := PrimeEstimateTransform.hid_of_crossing_identity signed_theta
    (fun _ hs => euler_half hs)
    (fun _ hu _ hz => theta_crossing_identity signed_theta hu hz)
  have hc : Continuous (fun s : ℂ => 2 * s * (s-1)) := by fun_prop
  exact exists_theta_uniform hw signed_theta
    (U := xiEntire) (V := deriv xiEntire) (P := PrimeEstimateTransform.approxP) hc.continuousOn hh

/-- The concrete Hamiltonian and resolvent have been fixed in the
arithmetic library before entering the comparison. -/
theorem joint_of_window (hw : PrimeRampWindow) :
    IsHilbertPolyaCompact weilCDResolvent ∧
    IsHilbertPolyaUnboundedStrip weilCDHamiltonian ∧
    (∀ x : CDHilbert weilFormZetaFull,
      weilCDHamiltonian
        ⟨weilCDHamiltonian ⟨weilCDResolvent x, cdResolvent_mem_cdHamiltonianDomain _ x⟩,
          cdHamiltonian_cdResolvent_mem_cdHamiltonianDomain _ x⟩ +
        ((1 / 4 : ℝ) : ℂ) • weilCDResolvent x = x) ∧
    (∀ f : ℝ → ℂ, IsCc2Test f → 0 ≤ (weilFormZetaFull f).re) := by
  obtain ⟨u, _, hu⟩ := approximation_of_window hw
  exact tierA_realization_of_primeEstimate_approx
    (P := fun n => PrimeEstimateTransform.approxP (u n))
    (fun n => PrimeEstimateTransform.differentiableOn_approxP (u n)) hu

/-- The compact target with its sole explicit arithmetic input. The
open declaration in Challenge.lean is not used by this theorem. -/
theorem exists_hilbertPolyaCompact_of_primeSumEstimate (h : PrimeSumEstimate) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (K : E →L[ℂ] E), IsHilbertPolyaCompact K :=
  ⟨CDHilbert weilFormZetaFull, inferInstance, inferInstance, inferInstance,
    weilCDResolvent, (joint_of_window (window_of_estimate h)).1⟩

/-- Local test of the linking expression. The sum on the left uses
the exact spelling x / n from the external Sz. The right side and the
intermediate function are universally quantified. No extra declarations
from the external project are imported in this module. -/
theorem compact_from_comparison {A D : ℝ → ℝ}
    (hG : ∀ x : ℝ, (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * (x / n - 1)) -
      x * Real.log x + (1 + Real.eulerMascheroniConstant) * x = A x ∧ A x = D x)
    (hwindow : ∃ cap : ℝ, 0 < cap ∧
      ∀ ε : ℝ, 0 < ε → ε < cap → ∀ y : ℝ, ∃ Y : ℝ, y ≤ Y ∧
      ∀ x : ℝ, Y ≤ x → x ≤ Y ^ ((3 : ℝ) / 2) →
        D x ≤ x ^ ((1 : ℝ) / 2 + 9 * ε)) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (K : E →L[ℂ] E), IsHilbertPolyaCompact K :=
  exists_hilbertPolyaCompact_of_primeSumEstimate (estimate_of_comparison hG hwindow)

#print axioms compact_from_comparison

#hp_natural HilbertPolya.weilCDResolvent
#hp_natural HilbertPolya.weilCDHamiltonian
#print axioms joint_of_window
#print axioms exists_hilbertPolyaCompact_of_primeSumEstimate

end HilbertPolya.PrimeEstimate
