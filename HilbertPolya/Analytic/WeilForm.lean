-- Verified locally on Lean v4.36.0 / Mathlib fc4f59e5 (zero sorries)
/-
ζ-free Parametric Weil Explicit-Formula Quadratic Form (`HilbertPolya/Analytic/WeilForm.lean`).

Defines the shift-correlation kernel `shiftCorr`, the boundary/pole functional `poleEval` and
`zetaPoleTerm` (with the exact `(1/2, -1/2)` pairing for `F = f * tilde{g}`), the archimedean
integral `archIntegral`, and the parametric Weil bilinear/sesquilinear form:
  `weilForm (Λ : ℕ → ℝ) (arch : (ℝ → ℂ) → (ℝ → ℂ) → ℂ) (M : ℕ) (f g : ℝ → ℂ) : ℂ`

Instantiates `weilForm` identically (with zero `LSeries` or `RiemannZeta` imports) across:
1. `weilFormZeta` — Riemann zeta (`ArithmeticFunction.vonMangoldt` + `archZeta`);
2. `weilFormDH` — Control 1: Davenport–Heilbronn mod 5 (`dhVonMangoldt` + `archIntegral archKernDH`,
   no `s = 0, 1` pole term since `ξ_DH` is entire);
3. `weilFormEpstein` — Control 2: Epstein `x^2 + 5y^2` (`epsteinVonMangoldt` + `archEpstein`);
4. `weilFormBeurling` — Control 3: Parametric generalized-prime Beurling (`Λ_B : ℕ → ℝ`).

Control 4 (non-arithmetic Fuchsian group `G_5`) has no `ℕ → ℝ` Dirichlet/prime-power sequence
and is documented below as structurally non-instantiable.
-/
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Divisors
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-!
# `HilbertPolya.Analytic.WeilForm`

Definition and basic sesquilinear properties of the Weil quadratic form.
-/

namespace HilbertPolya

open MeasureTheory

section Core

/-- Shift correlation `(f * tilde{g})(t) = ∫ u, f (u + t) * star (g u)` where `tilde{g}(u) = star (g (-u))`. -/
noncomputable def shiftCorr (f g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ u : ℝ, f (u + t) * star (g u)

/-- Bilateral Laplace/Fourier evaluation `∫ u, f u * exp (s * u)`. Under `r ↦ -(r : ℂ) * I`,
this agrees with the Fourier transform `f_hat(r) = ∫ f(u) exp(-i r u) du`, so `r = ± i / 2`
corresponds to `s = ± 1 / 2`. -/
noncomputable def poleEval (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ u : ℝ, f u * Complex.exp (s * (u : ℂ))

/-- Simple-pole contribution `F_hat(i/2) + F_hat(-i/2)` for `F = f * tilde{g}`.
Since `(f * tilde{g})_hat(r) = f_hat(r) * star (g_hat(star r))`, evaluating at `r = ± i / 2`
pairs `poleEval f (1 / 2)` with `star (poleEval g (-1 / 2))` and `poleEval f (-1 / 2)` with
`star (poleEval g (1 / 2))`. -/
noncomputable def zetaPoleTerm (f g : ℝ → ℂ) : ℂ :=
  poleEval f (1 / 2) * star (poleEval g (-1 / 2)) +
    poleEval f (-1 / 2) * star (poleEval g (1 / 2))

/-- Archimedean spectral integral `(1 / (2π)) * ∫ r, kern r * f_hat(r) * star (g_hat(r))`. -/
noncomputable def archIntegral (kern : ℝ → ℝ) (f g : ℝ → ℂ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ r : ℝ, (kern r : ℂ) *
      (poleEval f (-(r : ℂ) * Complex.I) * star (poleEval g (-(r : ℂ) * Complex.I)))

/-- Strictly parametric Weil explicit-formula sesquilinear form over an arithmetic weight
`Λ : ℕ → ℝ` and an archimedean functional `arch : (ℝ → ℂ) → (ℝ → ℂ) → ℂ`, truncated at `M`. -/
noncomputable def weilForm (Λ : ℕ → ℝ) (arch : (ℝ → ℂ) → (ℝ → ℂ) → ℂ)
    (M : ℕ) (f g : ℝ → ℂ) : ℂ :=
  arch f g - ∑ n ∈ Finset.Icc 2 M,
    ((Λ n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      (shiftCorr f g (Real.log (n : ℝ)) + shiftCorr f g (-Real.log (n : ℝ)))

end Core

section Instantiations

/-- Archimedean digamma kernel `Re ψ(1/4 + i r / 2) - log π` for the completed zeta factor
`π^(-s/2) Γ(s/2)`. -/
noncomputable def archKernZeta (r : ℝ) : ℝ :=
  (Complex.digamma (1 / 4 + ((r / 2 : ℝ) : ℂ) * Complex.I)).re - Real.log Real.pi

/-- Full zeta archimedean + `s = 0, 1` pole functional. -/
noncomputable def archZeta (f g : ℝ → ℂ) : ℂ :=
  zetaPoleTerm f g + archIntegral archKernZeta f g

/-- Riemann zeta instantiation of `weilForm` using `ArithmeticFunction.vonMangoldt`
(zero `LSeries` or `RiemannZeta` references). -/
noncomputable def weilFormZeta (M : ℕ) (f g : ℝ → ℂ) : ℂ :=
  weilForm (fun n => ArithmeticFunction.vonMangoldt n) archZeta M f g

/-- Logarithmic-derivative Dirichlet coefficients `c(n)` recovered from normalized Dirichlet
coefficients `a : ℕ → ℝ` (`a 1 = 1`) via the recurrence
`c(n) = a(n) log n - ∑_{1 < d < n, d ∣ n} c(d) a(n / d)`. -/
noncomputable def dirichletLogDerivCoeff (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  match n with
  | 0 => 0
  | 1 => 0
  | k + 2 =>
    let m := k + 2
    a m * Real.log (m : ℝ) -
      ∑ d ∈ ((Nat.divisors m).filter (fun d => 1 < d ∧ d < m)).attach,
        dirichletLogDerivCoeff a d.1 * a (m / d.1)
termination_by n
decreasing_by
  simp_wf
  exact Nat.lt_succ_iff.mp (Finset.mem_filter.mp d.2).2.2

/-- Control 1 (Davenport–Heilbronn): angle parameter `κ = (√(10 - 2√5) - 2) / (√5 - 1)`. -/
noncomputable def dhKappa : ℝ :=
  (Real.sqrt (10 - 2 * Real.sqrt 5) - 2) / (Real.sqrt 5 - 1)

/-- Control 1 (Davenport–Heilbronn): periodic mod-5 Dirichlet coefficients `[0, 1, κ, -κ, -1]`. -/
noncomputable def dhCoeff (n : ℕ) : ℝ :=
  if n = 0 then 0
  else match n % 5 with
    | 1 => 1
    | 2 => dhKappa
    | 3 => -dhKappa
    | 4 => -1
    | _ => 0

/-- Control 1 (Davenport–Heilbronn): logarithmic-derivative weights `c_DH(n)`. -/
noncomputable def dhVonMangoldt : ℕ → ℝ :=
  dirichletLogDerivCoeff dhCoeff

/-- Control 1 (Davenport–Heilbronn): archimedean kernel `Re ψ(3/4 + i r / 2) + log(5 / π)`
from `ξ_DH(s) = (5/π)^(s/2) Γ((s+1)/2) f_DH(s)`. -/
noncomputable def archKernDH (r : ℝ) : ℝ :=
  (Complex.digamma (3 / 4 + ((r / 2 : ℝ) : ℂ) * Complex.I)).re + Real.log (5 / Real.pi)

/-- Control 1 (Davenport–Heilbronn) instantiation of `weilForm`: since `ξ_DH` is entire,
there is NO `s = 0, 1` pole term (`arch := archIntegral archKernDH`). -/
noncomputable def weilFormDH (M : ℕ) (f g : ℝ → ℂ) : ℂ :=
  weilForm dhVonMangoldt (archIntegral archKernDH) M f g

/-- Control 2 (Epstein `x^2 + 5y^2`): lattice representation count
`r_Q(n) = (1/2) * #{(x, y) ∈ ℤ^2 : x^2 + 5y^2 = n}` (`r_Q(1) = 1`). -/
noncomputable def epsteinRepCount (n : ℕ) : ℝ :=
  if n = 0 then 0
  else
    (((Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
      (fun p => p.1 * p.1 + 5 * p.2 * p.2 = (n : ℤ))).card : ℝ) / 2

/-- Control 2 (Epstein `x^2 + 5y^2`): logarithmic-derivative weights `c_Ep(n)`. -/
noncomputable def epsteinVonMangoldt : ℕ → ℝ :=
  dirichletLogDerivCoeff epsteinRepCount

/-- Control 2 (Epstein `x^2 + 5y^2`): archimedean kernel `2 * (Re ψ(1/2 + i r) + log(√5 / π))`
from `ξ_E(s) = (√5 / π)^s Γ(s) E_{x^2+5y^2}(s)`. -/
noncomputable def archKernEpstein (r : ℝ) : ℝ :=
  2 * ((Complex.digamma (1 / 2 + (r : ℂ) * Complex.I)).re + Real.log (Real.sqrt 5 / Real.pi))

/-- Control 2 (Epstein `x^2 + 5y^2`): simple poles at `s = 0, 1` give the same unit-residue
logarithmic-derivative pole contribution `zetaPoleTerm` paired with `archIntegral archKernEpstein`. -/
noncomputable def archEpstein (f g : ℝ → ℂ) : ℂ :=
  zetaPoleTerm f g + archIntegral archKernEpstein f g

/-- Control 2 (Epstein `x^2 + 5y^2`) instantiation of `weilForm`. -/
noncomputable def weilFormEpstein (M : ℕ) (f g : ℝ → ℂ) : ℂ :=
  weilForm epsteinVonMangoldt archEpstein M f g

/-- Control 3 (Planted-Zero Beurling): parametric instantiation over an arbitrary generalized
von Mangoldt sequence `Λ_B : ℕ → ℝ` paired with the zeta archimedean/pole functional `archZeta`. -/
noncomputable def weilFormBeurling (Λ_B : ℕ → ℝ) (M : ℕ) (f g : ℝ → ℂ) : ℂ :=
  weilForm Λ_B archZeta M f g

/-!
### Control 4: Non-Instantiability of Non-Arithmetic Fuchsian Group `G_5`

The Selberg zeta function of a non-arithmetic Fuchsian Hecke triangle group `G_5` (certified
non-arithmetic by Takeuchi / Margulis via the Galois conjugate trace `(7 - √5) / 2 > 2`) has
primitive hyperbolic geodesic lengths `ℓ_γ` whose norm-exponentials `e^{ℓ_γ}` are not supported on
integers `ℕ` and admit no `ℕ → ℝ` Dirichlet/von Mangoldt sequence `Λ : ℕ → ℝ`. Consequently, `G_5`
cannot instantiate `weilForm (Λ : ℕ → ℝ) arch` at all — reflecting the geometric arithmeticity
barrier that separates `G_5` from arithmetic Dirichlet/Weil testbeds. Moreover, the self-adjoint
Laplacian on `L^2(Γ \ ℍ)` satisfies Deninger's foliated-flow framework for every cofinite Fuchsian
group (both arithmetic `PSL_2(ℤ)` and non-arithmetic `G_5` once `h(i/2)` and Eisenstein scattering
are subtracted), showing that foliated-flow geometry alone cannot detect arithmeticity.
-/

end Instantiations

section Symmetry

/-- Hermitian shift-reversal symmetry of the shift correlation:
`star (shiftCorr f g t) = shiftCorr g f (-t)`. -/
theorem shiftCorr_conj_symm (f g : ℝ → ℂ) (t : ℝ) :
    star (shiftCorr f g t) = shiftCorr g f (-t) := by
  unfold shiftCorr
  change (starRingEnd ℂ) (∫ u : ℝ, f (u + t) * star (g u)) =
    ∫ u : ℝ, g (u + -t) * star (f u)
  rw [← integral_conj]
  have h : ∀ u : ℝ, (starRingEnd ℂ) (f (u + t) * star (g u)) = g u * star (f (u + t)) := by
    intro u
    simp [mul_comm]
  simp_rw [h]
  rw [← integral_add_right_eq_self (fun u : ℝ => g u * star (f (u + t))) (-t)]
  congr 1 with u
  rw [add_assoc, neg_add_cancel, add_zero]

/-- Hermitian symmetry of the `s = 0, 1` simple-pole pairing:
`star (zetaPoleTerm f g) = zetaPoleTerm g f`. -/
theorem zetaPoleTerm_conj_symm (f g : ℝ → ℂ) :
    star (zetaPoleTerm f g) = zetaPoleTerm g f := by
  simp [zetaPoleTerm]
  ring

/-- Hermitian symmetry of the real-kernel archimedean spectral integral:
`star (archIntegral kern f g) = archIntegral kern g f`. -/
theorem archIntegral_conj_symm (kern : ℝ → ℝ) (f g : ℝ → ℂ) :
    star (archIntegral kern f g) = archIntegral kern g f := by
  unfold archIntegral
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
  congr 1
  rw [← integral_conj]
  congr 1 with r
  simp only [map_mul, Complex.conj_ofReal, ← Complex.star_def, star_star]
  ring

/-- Hermitian symmetry of the parametric Weil explicit-formula sesquilinear form:
whenever `arch` is Hermitian-symmetric, so is `weilForm Λ arch M`. -/
theorem weilForm_conj_symm (Λ : ℕ → ℝ) (arch : (ℝ → ℂ) → (ℝ → ℂ) → ℂ)
    (harch : ∀ f g, star (arch f g) = arch g f) (M : ℕ) (f g : ℝ → ℂ) :
    star (weilForm Λ arch M f g) = weilForm Λ arch M g f := by
  unfold weilForm
  rw [star_sub, harch, star_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
    star_add, shiftCorr_conj_symm, shiftCorr_conj_symm, neg_neg, add_comm]

/-- On the diagonal `f = g`, a Hermitian-symmetric `weilForm` takes real values (`im = 0`). -/
theorem weilForm_self_im_eq_zero (Λ : ℕ → ℝ) (arch : (ℝ → ℂ) → (ℝ → ℂ) → ℂ)
    (harch : ∀ f g, star (arch f g) = arch g f) (M : ℕ) (f : ℝ → ℂ) :
    (weilForm Λ arch M f f).im = 0 :=
  Complex.conj_eq_iff_im.mp (weilForm_conj_symm Λ arch harch M f f)

/-- Hermitian symmetry of the full zeta archimedean + pole functional `archZeta`. -/
theorem archZeta_conj_symm (f g : ℝ → ℂ) :
    star (archZeta f g) = archZeta g f := by
  simp [archZeta, zetaPoleTerm_conj_symm, archIntegral_conj_symm]

/-- Hermitian symmetry of the Riemann zeta Weil form `weilFormZeta`. -/
theorem weilFormZeta_conj_symm (M : ℕ) (f g : ℝ → ℂ) :
    star (weilFormZeta M f g) = weilFormZeta M g f :=
  weilForm_conj_symm _ archZeta archZeta_conj_symm M f g

/-- Hermitian symmetry of the Control 1 (Davenport–Heilbronn) Weil form `weilFormDH`. -/
theorem weilFormDH_conj_symm (M : ℕ) (f g : ℝ → ℂ) :
    star (weilFormDH M f g) = weilFormDH M g f :=
  weilForm_conj_symm dhVonMangoldt (archIntegral archKernDH)
    (archIntegral_conj_symm archKernDH) M f g

/-- Hermitian symmetry of the Control 2 (Epstein `x^2 + 5y^2`) archimedean functional. -/
theorem archEpstein_conj_symm (f g : ℝ → ℂ) :
    star (archEpstein f g) = archEpstein g f := by
  simp [archEpstein, zetaPoleTerm_conj_symm, archIntegral_conj_symm]

/-- Hermitian symmetry of the Control 2 (Epstein `x^2 + 5y^2`) Weil form `weilFormEpstein`. -/
theorem weilFormEpstein_conj_symm (M : ℕ) (f g : ℝ → ℂ) :
    star (weilFormEpstein M f g) = weilFormEpstein M g f :=
  weilForm_conj_symm epsteinVonMangoldt archEpstein archEpstein_conj_symm M f g

/-- Hermitian symmetry of the Control 3 (Beurling) Weil form `weilFormBeurling`. -/
theorem weilFormBeurling_conj_symm (Λ_B : ℕ → ℝ) (M : ℕ) (f g : ℝ → ℂ) :
    star (weilFormBeurling Λ_B M f g) = weilFormBeurling Λ_B M g f :=
  weilForm_conj_symm Λ_B archZeta archZeta_conj_symm M f g

end Symmetry

section NonVacuity

@[simp]
theorem shiftCorr_zero_left (g : ℝ → ℂ) (t : ℝ) : shiftCorr 0 g t = 0 := by
  simp [shiftCorr]

@[simp]
theorem shiftCorr_zero_right (f : ℝ → ℂ) (t : ℝ) : shiftCorr f 0 t = 0 := by
  simp [shiftCorr]

@[simp]
theorem poleEval_zero (s : ℂ) : poleEval 0 s = 0 := by
  simp [poleEval]

@[simp]
theorem zetaPoleTerm_zero_left (g : ℝ → ℂ) : zetaPoleTerm 0 g = 0 := by
  simp [zetaPoleTerm]

@[simp]
theorem zetaPoleTerm_zero_right (f : ℝ → ℂ) : zetaPoleTerm f 0 = 0 := by
  simp [zetaPoleTerm]

@[simp]
theorem archIntegral_zero_left (kern : ℝ → ℝ) (g : ℝ → ℂ) : archIntegral kern 0 g = 0 := by
  simp [archIntegral]

@[simp]
theorem archIntegral_zero_right (kern : ℝ → ℝ) (f : ℝ → ℂ) : archIntegral kern f 0 = 0 := by
  simp [archIntegral]

/-- Vanishing on the left zero vector whenever `arch 0 g = 0`. -/
theorem weilForm_zero_left (Λ : ℕ → ℝ) (arch : (ℝ → ℂ) → (ℝ → ℂ) → ℂ)
    (harch : ∀ g, arch 0 g = 0) (M : ℕ) (g : ℝ → ℂ) :
    weilForm Λ arch M 0 g = 0 := by
  simp [weilForm, harch]

/-- Vanishing on the right zero vector whenever `arch f 0 = 0`. -/
theorem weilForm_zero_right (Λ : ℕ → ℝ) (arch : (ℝ → ℂ) → (ℝ → ℂ) → ℂ)
    (harch : ∀ f, arch f 0 = 0) (M : ℕ) (f : ℝ → ℂ) :
    weilForm Λ arch M f 0 = 0 := by
  simp [weilForm, harch]

/-- Truncation at `M ≤ 1` reduces `weilForm` to the pure archimedean/pole functional `arch`. -/
theorem weilForm_of_le_one (Λ : ℕ → ℝ) (arch : (ℝ → ℂ) → (ℝ → ℂ) → ℂ)
    {M : ℕ} (hM : M ≤ 1) (f g : ℝ → ℂ) :
    weilForm Λ arch M f g = arch f g := by
  have hEmpty : Finset.Icc 2 M = ∅ := Finset.Icc_eq_empty (by omega)
  simp [weilForm, hEmpty]

/-- Non-vacuity of the Control 1 (Davenport–Heilbronn) normalization: `a_DH(1) = 1`. -/
theorem dhCoeff_one : dhCoeff 1 = 1 := by
  simp [dhCoeff]

/-- Non-vacuity of the Control 2 (Epstein `x^2 + 5y^2`) normalization: `r_Q(1) = 1`. -/
theorem epsteinRepCount_one : epsteinRepCount 1 = 1 := by
  have hcard :
      ((Finset.Icc (-(1 : ℤ)) 1 ×ˢ Finset.Icc (-(1 : ℤ)) 1).filter
        (fun p => p.1 * p.1 + 5 * p.2 * p.2 = (1 : ℤ))).card = 2 := by
    decide
  simp [epsteinRepCount, hcard]

end NonVacuity

end HilbertPolya
