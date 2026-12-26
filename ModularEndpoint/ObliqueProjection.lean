import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Kato's Oblique Riesz-Projection Rank Invariance (`ModularEndpoint`, Proposition 6.3)

This module formalizes Kato's oblique-projection intertwining theorem used in
*An Intrinsic Modular Hilbert–Pólya Operator as a Spectral Corollary of the Riemann Hypothesis*
(Hexagon `2612.07064v1`, Proposition 6.3).

For any two continuous linear idempotents `P, Q : E →L[ℂ] E` on a complex Banach space `E`,
the Kato intertwining operators
`W  := P * Q + (1 - P) * (1 - Q)` and
`W' := Q * P + (1 - Q) * (1 - P)`
satisfy `W * Q = P * W` and `W' * W = W * W' = 1 - (P - Q) ^ 2`.
Whenever `‖P - Q‖ < 1`, `1 - (P - Q) ^ 2` is invertible in the Banach algebra `E →L[ℂ] E`,
`W` is invertible with explicit two-sided inverse `W⁻¹`, and `W` restricts to a linear
isomorphism `range Q ≃ₗ[ℂ] range P`, hence `finrank (range P) = finrank (range Q)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ModularEndpoint.ObliqueProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Kato's forward intertwining operator `W = P Q + (1 - P)(1 - Q)`. -/
def katoW (P Q : E →L[ℂ] E) : E →L[ℂ] E :=
  P * Q + (1 - P) * (1 - Q)

/-- Kato's reverse intertwining operator `W' = Q P + (1 - Q)(1 - P)`. -/
def katoW' (P Q : E →L[ℂ] E) : E →L[ℂ] E :=
  Q * P + (1 - Q) * (1 - P)

/-- Intertwining identity `W Q = P W` for idempotents `P, Q`. -/
lemma katoW_intertwine {P Q : E →L[ℂ] E} (hP : P * P = P) (hQ : Q * Q = Q) :
    katoW P Q * Q = P * katoW P Q := by
  unfold katoW
  calc
    (P * Q + (1 - P) * (1 - Q)) * Q
        = P * (Q * Q) + (1 - P) * (Q - Q * Q) := by noncomm_ring
    _ = P * Q + (1 - P) * (Q - Q) := by rw [hQ]
    _ = P * Q := by noncomm_ring
    _ = (P * P) * Q + (P - P * P) * (1 - Q) := by rw [hP]; noncomm_ring
    _ = P * (P * Q + (1 - P) * (1 - Q)) := by noncomm_ring

/-- Reverse intertwining identity `W' P = Q W'` for idempotents `P, Q`. -/
lemma katoW'_intertwine {P Q : E →L[ℂ] E} (hP : P * P = P) (hQ : Q * Q = Q) :
    katoW' P Q * P = Q * katoW' P Q :=
  katoW_intertwine hQ hP

/-- Left product identity `W' W = 1 - (P - Q)^2` for idempotents `P, Q`. -/
lemma katoW'_mul_katoW {P Q : E →L[ℂ] E} (hP : P * P = P) (hQ : Q * Q = Q) :
    katoW' P Q * katoW P Q = 1 - (P - Q) * (P - Q) := by
  unfold katoW katoW'
  have h1mP : (1 - P) * (1 - P) = 1 - P := by
    calc (1 - P) * (1 - P) = 1 - 2 • P + P * P := by noncomm_ring
      _ = 1 - 2 • P + P := by rw [hP]
      _ = 1 - P := by noncomm_ring
  have h1mQ : (1 - Q) * (1 - Q) = 1 - Q := by
    calc (1 - Q) * (1 - Q) = 1 - 2 • Q + Q * Q := by noncomm_ring
      _ = 1 - 2 • Q + Q := by rw [hQ]
      _ = 1 - Q := by noncomm_ring
  have hQP : Q * P * (P * Q) = Q * P * Q := by
    calc Q * P * (P * Q) = Q * (P * P) * Q := by noncomm_ring
      _ = Q * P * Q := by rw [hP]
  have h1 : (Q * P + (1 - Q) * (1 - P)) * (P * Q + (1 - P) * (1 - Q)) =
      Q * P * (P * Q) + Q * (P - P * P) * (1 - Q) + (1 - Q) * (P - P * P) * Q +
      (1 - Q) * ((1 - P) * (1 - P)) * (1 - Q) := by
    noncomm_ring
  have h2 : (1 - Q) * (1 - P) * (1 - Q) = (1 - Q) * (1 - Q) - (1 - Q) * P * (1 - Q) := by
    noncomm_ring
  have hdiff : (P - Q) * (P - Q) = P * P - P * Q - Q * P + Q * Q := by noncomm_ring
  rw [h1, hQP, hP, h1mP, h2, h1mQ, hdiff, hP, hQ]
  noncomm_ring

/-- Right product identity `W W' = 1 - (P - Q)^2` for idempotents `P, Q`. -/
lemma katoW_mul_katoW' {P Q : E →L[ℂ] E} (hP : P * P = P) (hQ : Q * Q = Q) :
    katoW P Q * katoW' P Q = 1 - (P - Q) * (P - Q) := by
  have h := katoW'_mul_katoW hQ hP
  have hsq : (Q - P) * (Q - P) = (P - Q) * (P - Q) := by noncomm_ring
  rw [hsq] at h
  exact h

/-- Norm bound `‖(P - Q)^2‖ < 1` when `‖P - Q‖ < 1`. -/
lemma norm_diff_sq_lt_one {P Q : E →L[ℂ] E} (h : ‖P - Q‖ < 1) :
    ‖(P - Q) * (P - Q)‖ < 1 := by
  have hle : ‖(P - Q) * (P - Q)‖ ≤ ‖P - Q‖ * ‖P - Q‖ :=
    ContinuousLinearMap.opNorm_comp_le (P - Q) (P - Q)
  have hnonneg : 0 ≤ ‖P - Q‖ := norm_nonneg _
  nlinarith

variable [CompleteSpace E]

/--
When `‖P - Q‖ < 1` on a complete normed space `E`, Kato's intertwining operator `katoW P Q`
is a unit in `E →L[ℂ] E`.
-/
noncomputable def katoUnit {P Q : E →L[ℂ] E} (hP : P * P = P) (hQ : Q * Q = Q)
    (h : ‖P - Q‖ < 1) : (E →L[ℂ] E)ˣ :=
  let u : (E →L[ℂ] E)ˣ := Units.oneSub ((P - Q) * (P - Q)) (norm_diff_sq_lt_one h)
  { val := katoW P Q
    inv := (↑u⁻¹ : E →L[ℂ] E) * katoW' P Q
    val_inv := by
      have hu : (u : E →L[ℂ] E) = 1 - (P - Q) * (P - Q) := rfl
      have hcomm : katoW P Q * (u : E →L[ℂ] E) = (u : E →L[ℂ] E) * katoW P Q := by
        rw [hu, ← katoW'_mul_katoW hP hQ, ← mul_assoc, katoW_mul_katoW' hP hQ, katoW'_mul_katoW hP hQ]
      have hcomm_inv : katoW P Q * (↑u⁻¹ : E →L[ℂ] E) = (↑u⁻¹ : E →L[ℂ] E) * katoW P Q := by
        have h1 : (↑u⁻¹ : E →L[ℂ] E) * (katoW P Q * (u : E →L[ℂ] E)) * (↑u⁻¹ : E →L[ℂ] E) =
            (↑u⁻¹ : E →L[ℂ] E) * ((u : E →L[ℂ] E) * katoW P Q) * (↑u⁻¹ : E →L[ℂ] E) := by
          rw [hcomm]
        calc
          katoW P Q * (↑u⁻¹ : E →L[ℂ] E)
              = (↑u⁻¹ : E →L[ℂ] E) * (u : E →L[ℂ] E) * katoW P Q * (↑u⁻¹ : E →L[ℂ] E) := by
                rw [Units.inv_mul, one_mul]
          _ = (↑u⁻¹ : E →L[ℂ] E) * ((u : E →L[ℂ] E) * katoW P Q) * (↑u⁻¹ : E →L[ℂ] E) := by
                simp only [mul_assoc]
          _ = (↑u⁻¹ : E →L[ℂ] E) * (katoW P Q * (u : E →L[ℂ] E)) * (↑u⁻¹ : E →L[ℂ] E) := by
                rw [h1]
          _ = (↑u⁻¹ : E →L[ℂ] E) * katoW P Q * ((u : E →L[ℂ] E) * (↑u⁻¹ : E →L[ℂ] E)) := by
                simp only [mul_assoc]
          _ = (↑u⁻¹ : E →L[ℂ] E) * katoW P Q := by
                rw [Units.mul_inv, mul_one]
      calc
        katoW P Q * ((↑u⁻¹ : E →L[ℂ] E) * katoW' P Q)
            = (katoW P Q * (↑u⁻¹ : E →L[ℂ] E)) * katoW' P Q := by rw [mul_assoc]
        _ = ((↑u⁻¹ : E →L[ℂ] E) * katoW P Q) * katoW' P Q := by rw [hcomm_inv]
        _ = (↑u⁻¹ : E →L[ℂ] E) * (katoW P Q * katoW' P Q) := by rw [mul_assoc]
        _ = (↑u⁻¹ : E →L[ℂ] E) * (u : E →L[ℂ] E) := by rw [katoW_mul_katoW' hP hQ, ← hu]
        _ = 1 := Units.inv_mul u
    inv_val := by
      have hu : (u : E →L[ℂ] E) = 1 - (P - Q) * (P - Q) := rfl
      calc
        ((↑u⁻¹ : E →L[ℂ] E) * katoW' P Q) * katoW P Q
            = (↑u⁻¹ : E →L[ℂ] E) * (katoW' P Q * katoW P Q) := by rw [mul_assoc]
        _ = (↑u⁻¹ : E →L[ℂ] E) * (u : E →L[ℂ] E) := by rw [katoW'_mul_katoW hP hQ, ← hu]
        _ = 1 := Units.inv_mul u }

/-- The inverse of `katoUnit` intertwines `P` back to `Q`: `W⁻¹ P = Q W⁻¹`. -/
lemma katoUnit_inv_intertwine {P Q : E →L[ℂ] E} (hP : P * P = P) (hQ : Q * Q = Q)
    (h : ‖P - Q‖ < 1) :
    (↑(katoUnit hP hQ h)⁻¹ : E →L[ℂ] E) * P = Q * (↑(katoUnit hP hQ h)⁻¹ : E →L[ℂ] E) := by
  set W : (E →L[ℂ] E)ˣ := katoUnit hP hQ h
  have hWQ : (W : E →L[ℂ] E) * Q = P * (W : E →L[ℂ] E) := katoW_intertwine hP hQ
  calc
    (↑W⁻¹ : E →L[ℂ] E) * P
        = (↑W⁻¹ : E →L[ℂ] E) * (P * (W : E →L[ℂ] E)) * (↑W⁻¹ : E →L[ℂ] E) := by
          simp only [mul_assoc, Units.mul_inv, mul_one]
    _ = (↑W⁻¹ : E →L[ℂ] E) * ((W : E →L[ℂ] E) * Q) * (↑W⁻¹ : E →L[ℂ] E) := by rw [hWQ]
    _ = ((↑W⁻¹ : E →L[ℂ] E) * (W : E →L[ℂ] E)) * Q * (↑W⁻¹ : E →L[ℂ] E) := by
          simp only [mul_assoc]
    _ = Q * (↑W⁻¹ : E →L[ℂ] E) := by rw [Units.inv_mul, one_mul]

/--
Explicit linear isomorphism `range Q ≃ₗ[ℂ] range P` induced by Kato's intertwining operator
whenever `P, Q` are continuous linear idempotents with `‖P - Q‖ < 1`.
-/
noncomputable def rangeEquiv {P Q : E →L[ℂ] E} (hP : P * P = P) (hQ : Q * Q = Q)
    (h : ‖P - Q‖ < 1) :
    LinearMap.range Q.toLinearMap ≃ₗ[ℂ] LinearMap.range P.toLinearMap :=
  let W : (E →L[ℂ] E)ˣ := katoUnit hP hQ h
  { toFun := fun x =>
      ⟨(W : E →L[ℂ] E) x.1, by
        rcases x.2 with ⟨z, hz⟩
        refine ⟨(W : E →L[ℂ] E) z, ?_⟩
        change (P * katoW P Q) z = katoW P Q x.1
        rw [← katoW_intertwine hP hQ]
        change katoW P Q (Q.toLinearMap z) = katoW P Q x.1
        rw [hz]⟩
    map_add' := fun x y => by ext; exact map_add (W : E →L[ℂ] E) x.1 y.1
    map_smul' := fun c x => by ext; exact map_smul (W : E →L[ℂ] E) c x.1
    invFun := fun y =>
      ⟨(↑W⁻¹ : E →L[ℂ] E) y.1, by
        rcases y.2 with ⟨z, hz⟩
        refine ⟨(↑W⁻¹ : E →L[ℂ] E) z, ?_⟩
        change (Q * (↑W⁻¹ : E →L[ℂ] E)) z = (↑W⁻¹ : E →L[ℂ] E) y.1
        rw [← katoUnit_inv_intertwine hP hQ h]
        change (↑W⁻¹ : E →L[ℂ] E) (P.toLinearMap z) = (↑W⁻¹ : E →L[ℂ] E) y.1
        rw [hz]⟩
    left_inv := fun x => by
      ext
      change ((↑W⁻¹ : E →L[ℂ] E) * (W : E →L[ℂ] E)) x.1 = x.1
      rw [Units.inv_mul]
      rfl
    right_inv := fun y => by
      ext
      change ((W : E →L[ℂ] E) * (↑W⁻¹ : E →L[ℂ] E)) y.1 = y.1
      rw [Units.mul_inv]
      rfl }

/--
**Kato's Oblique Riesz-Projection Rank Invariance (`ModularEndpoint`, Proposition 6.3).**

Any two continuous linear idempotents `P, Q` on a complex Banach space with `‖P - Q‖ < 1`
have ranges of identical `ℂ`-dimension (`finrank`).
-/
theorem finrank_range_eq_of_norm_sub_lt_one {P Q : E →L[ℂ] E}
    (hP : P * P = P) (hQ : Q * Q = Q) (h : ‖P - Q‖ < 1) :
    Module.finrank ℂ (LinearMap.range P.toLinearMap) =
      Module.finrank ℂ (LinearMap.range Q.toLinearMap) :=
  (rangeEquiv hP hQ h).symm.finrank_eq

#print axioms katoW_intertwine
#print axioms katoW'_mul_katoW
#print axioms finrank_range_eq_of_norm_sub_lt_one

end ModularEndpoint.ObliqueProjection
