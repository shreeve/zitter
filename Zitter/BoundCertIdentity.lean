/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertTurns

/-!
# An exact identity for the trial differential inequality
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

variable {σ δ w X : ℝ} {n m l : ℕ}


theorem PhaseTrace.field (t : PhaseTrace P Q H z (r / d)) (hr : 0 < r) (k : ℝ) :
    r * phaseField k 1 (debye z d) r (H (r / d)) *
        (P (r / d) ^ 2 + (z * Q (r / d)) ^ 2) =
      z * exp (-(r / d)) * (P (r / d) ^ 2 + (z * Q (r / d)) ^ 2) +
        2 * r * (z * Q (r / d)) ^ 2 + 2 * k * P (r / d) * (z * Q (r / d)) := by
  have j := t.double (k / r)
  rw [phaseField,debye]
  field_simp at j ⊢
  linarith only [j]

theorem PhaseTrace.deriv (t : PhaseTrace P Q H z (r / d))
    (p : HasDerivAt P (A (r / d)) (r / d)) (q : HasDerivAt Q (D (r / d)) (r / d)) :
    HasDerivAt (fun s => H (s / d)) (turn P Q A D z d r) r := by
  refine ((t.step p q).comp r ((hasDerivAt_id' r).div_const d)).congr_deriv ?_
  unfold turn
  ring

theorem defect_eq (hr : 0 < r) (hd : 0 < d) (P Q A D : ℝ → ℝ)
    (s : PhaseTrace P Q H z (r / d)) (σ k : ℝ) :
    r * (σ * (phaseField k 1 (debye z d) r (H (r / d)) -
      turn P Q A D z d r)) = z * (σ * defect k (z * d) (z ^ 2) P Q A D (r / d)) /
        (P (r / d) ^ 2 + (z * Q (r / d)) ^ 2) := by
  let J := P (r / d) ^ 2 + (z * Q (r / d)) ^ 2
  have i : 0 < J := s.size
  have t := s.field hr k
  rw [eq_div_iff i.ne',show ∀ a b : ℝ,
      r * (σ * (a - b)) * J = σ * (r * a * J) - r * σ * (b * J) by intros; ring]
  unfold J
  rw [t,turn,div_mul_cancel₀ _ i.ne',defect]
  field_simp

/-- These are all pointwise, finite expressions. The polynomials are
chosen by an untrusted search. The sign check includes the origin. -/
structure Envelope (k z d σ : ℝ) (P Q A D H : ℝ → ℝ) : Prop where
  upper : ∀ x, HasDerivAt P (A x) x
  lower : ∀ x, HasDerivAt Q (D x) x
  smoothA : Continuous A
  smoothD : Continuous D
  trace : ∀ x, 0 ≤ x → PhaseTrace P Q H z x
  initial : |H 0 - startAngle k| < π / 4
  sign : ∀ x, 0 ≤ x → 0 < σ * defect k (z * d) (z ^ 2) P Q A D x

end Zitter.BoundElectron.Parity
