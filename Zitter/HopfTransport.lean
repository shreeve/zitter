/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfAlignment

/-!
# Following a magnetic field line

Spin alignment also removes the two spin-down derivatives along the
slice. Projecting the Pauli equation gives a transport equation along N,
including the contribution from differentiating the frame.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

private theorem frame_equation (hψ : ContDiff ℝ 1 ψ)
    (zero : spatialAction q a ψ x = 0) :
    ∑ i, (spinFrame x * blockSpin i * spinFrame (-x)).mulVec
        (pauliMomentum q a (spinComponents ψ) i x) =
      (2:ℝ) • spinComponents ψ x + (spinFrame x).mulVec (spinComponents ψ x) := by
  have w (i : Fin 3) :
      (spinFrame x * blockSpin i * spinFrame (-x)).mulVec
        (pauliMomentum q a (spinComponents ψ) i x) =
        (spinFrame x).mulVec (lossDen x • (blockSpin i).mulVec (pauliMomentum q a ψ i x)) +
        (spinFrame x).mulVec ((blockSpin i * spinFrame (-x) * blockSpin i).mulVec (ψ x)) := by
    rw [frame_momentum hψ, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc _ (spinFrame (-x)), spinFrame_neg, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  have e : ∑ i, (blockSpin i).mulVec (pauliMomentum q a ψ i x) = 0 :=
    (spatial_pauli_iff _ _ _ _).mp zero
  simp only [w, Finset.sum_add_distrib, ← Matrix.mulVec_sum, ← Finset.smul_sum, e,
    smul_zero, Matrix.mulVec_zero, zero_add, ← Matrix.sum_mulVec, frame_contraction,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, spinComponents]

theorem slice_momentum_zero (hψ : ContDiff ℝ 1 ψ) (q : ℝ) (a : Pot) (j : Fin 4)
    (hz : ∀ y, ψ (slice t y) j = 0) (i : Fin 3) (y : Space) :
    pauliMomentum q a ψ i (slice t y) j = 0 := by
  let z := slice t y
  have w (r : ℝ) : ψ (z + r • basis i.succ) j = 0 := by
    have e := hz (fun k => (z + r • basis i.succ) k.succ)
    have b : (z + r • basis i.succ) 0 = t := by simp [z, slice, basis]
    rw [← b, slice_space] at e
    exact e
  have d := hasDerivAt_pi.mp (first_line (hψ.differentiable one_ne_zero) z i.succ) j
  have e := d.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
    (Eventually.of_forall w))
  change firstD ψ i.succ (slice t y) j = 0 at e
  simp [pauliMomentum, kineticColumn, hz, e]

private theorem aligned_row {u : Col} (x : Spacetime) (i : Fin 3) {j : Fin 4}
    (hj : j = 0 ∨ j = 2) (h₁ : u 1 = 0) (h₃ : u 3 = 0) :
    (spinFrame x * blockSpin i * spinFrame (-x)).mulVec u j =
      (lossAxis x i.succ : ℂ) * u j := by
  rcases hj with rfl | rfl <;> fin_cases i <;> apply Complex.ext <;>
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, spinFrame, blockSpin,
      Fin.sum_univ_four, h₁, h₃, lossAxis, Complex.mul_re, Complex.mul_im, sq] <;> ring

/-- The parallel kinetic derivative on either surviving component.
The constant 3 comes from differentiating the spinComponents, independent of g. -/
theorem hopf_parallel (hψ : ContDiff ℝ 1 ψ)
    (zero : ∀ y, spatialAction q a ψ (slice t y) = 0)
    (aligned : ∀ y, spinComponents ψ (slice t y) 1 = 0 ∧ spinComponents ψ (slice t y) 3 = 0)
    {j : Fin 4} (hj : j = 0 ∨ j = 2) (y : Space) :
    let x := slice t y
    ∑ i, (lossAxis x i.succ : ℂ) * pauliMomentum q a (spinComponents ψ) i x j =
      (3 - Complex.I * x 3) * spinComponents ψ x j := by
  intro x
  have h : ContDiff ℝ 1 (spinComponents ψ) := frame_spatial_smooth hψ
  have e := congrFun (frame_equation hψ (zero y)) j
  have b (i : Fin 3) := aligned_row (slice t y) i hj
    (slice_momentum_zero h q a 1 (fun z => (aligned z).1) i y)
    (slice_momentum_zero h q a 3 (fun z => (aligned z).2) i y)
  simp only [Finset.sum_apply, b, Pi.add_apply, Pi.smul_apply] at e
  rw [e]
  have p : (spinFrame x).mulVec (spinComponents ψ x) j =
      (1 - Complex.I * x 3) * spinComponents ψ x j := by
    have v : spinComponents ψ x 1 = 0 := (aligned y).1
    have w : spinComponents ψ x 3 = 0 := (aligned y).2
    generalize spinComponents ψ x = u at v w ⊢
    rcases hj with rfl | rfl <;> simp [Matrix.mulVec, dotProduct, spinFrame,
      Fin.sum_univ_four, v, w]
  dsimp [x] at p ⊢
  rw [p]
  ring

end Zitter.SelfField
