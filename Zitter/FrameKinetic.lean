/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ZeroModeSquare

/-!
# Differentiating the rotating frame

The frame is affine. The cross terms in the sum of its second
kinetic derivatives cancel by the original Pauli equation. This
gives four independent scalar equations at the chosen time.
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

private theorem frame_first (hψ : ContDiff ℝ 1 ψ) (i : Fin 3) (x : Spacetime) :
    firstD (spinComponents ψ) i.succ x = (spinFrame x).mulVec (firstD ψ i.succ x) +
      (-Complex.I) • (blockSpin i).mulVec (ψ x) := by
  have h := first_line (hψ.differentiable one_ne_zero) x i.succ
  have d := (mulVec_line (spinFrame x) h).add
    ((hasDerivAt_id' (0 : ℝ)).smul ((mulVec_line (blockSpin i) h).const_smul (-Complex.I)))
  have d' := first_line ((frame_spatial_smooth hψ).differentiable one_ne_zero) x i.succ
  simp only [spinFrame_shift, Matrix.add_mulVec, Matrix.smul_mulVec] at d'
  simpa only [Pi.smul_apply, zero_smul, add_zero, one_smul, zero_add] using d'.unique d

theorem frame_momentum (hψ : ContDiff ℝ 1 ψ) (q : ℝ) (a : Pot) (i : Fin 3) (x : Spacetime) :
    pauliMomentum q a (spinComponents ψ) i x =
      (spinFrame x).mulVec (pauliMomentum q a ψ i x) + (blockSpin i).mulVec (ψ x) := by
  simp only [pauliMomentum, kineticColumn, frame_first hψ, Matrix.mulVec_sub, Matrix.mulVec_smul,
    smul_add, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  unfold spinComponents
  abel

private theorem mom_add {u v : Spinor} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (q : ℝ) (a : Pot) (i : Fin 3) (x : Spacetime) :
    pauliMomentum q a (fun z => u z + v z) i x =
      pauliMomentum q a u i x + pauliMomentum q a v i x := by
  have d := (first_line ((hu.add hv).differentiable one_ne_zero) x i.succ).unique
    ((first_line (hu.differentiable one_ne_zero) x i.succ).add
      (first_line (hv.differentiable one_ne_zero) x i.succ))
  simp only [pauliMomentum, kineticColumn, d, smul_add]
  abel

private theorem frame_twice (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ)
    (q : ℝ) (i : Fin 3) (x : Spacetime) :
    pauliMomentum q a (pauliMomentum q a (spinComponents ψ) i) i x =
      (spinFrame x).mulVec (pauliMomentum q a (pauliMomentum q a ψ i) i x) +
      (2:ℝ) • (blockSpin i).mulVec (pauliMomentum q a ψ i x) := by
  have d := hψ.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
  have h : ContDiff ℝ 1 (pauliMomentum q a ψ i) := smooth_kineticColumn ha hψ q i.succ
  have e : pauliMomentum q a (spinComponents ψ) i = fun z =>
      spinComponents (pauliMomentum q a ψ i) z + (blockSpin i).mulVec (ψ z) :=
    funext (frame_momentum d q a i)
  have p : pauliMomentum q a (fun z => (blockSpin i).mulVec (ψ z)) i x =
      (blockSpin i).mulVec (pauliMomentum q a ψ i x) := by
    simp only [pauliMomentum, kineticColumn, mulVec_first _ d,
      Matrix.mulVec_sub, Matrix.mulVec_smul]
  rw [e, mom_add (frame_spatial_smooth h) (mulVec_smooth _ d), p, frame_momentum h,
    two_smul, add_assoc]

/-- After rotating spin the two down components see strictly positive
curvature for g > 0. Only the spatial equation on a single slice is used. -/
theorem frame_square (hq : q ≠ 0) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0) (y : Space) :
    let a := hopfPotential q g
    let x := slice t y
    ∑ i, pauliMomentum q a (pauliMomentum q a (spinComponents ψ) i) i x =
      (4*g / lossDen x ^ 2) • (blockSpin 2).mulVec (spinComponents ψ x) := by
  intro a x
  have ha : ContDiff ℝ 1 a := (hopfPotential_smooth hq g).of_le (by decide)
  have p := (spatial_pauli_iff _ _ _ _).mp (zero y)
  have b : 4*g / lossDen x ^ 3 * lossDen x = 4*g / lossDen x ^ 2 := by
    have r := lossDen_pos x
    field_simp
  have e := hopf_zero_square hq hψ zero y
  dsimp only at e
  simp only [frame_twice ha hψ, Finset.sum_add_distrib, ← Matrix.mulVec_sum,
    ← Finset.smul_sum]
  rw [show ∑ i, (blockSpin i).mulVec (pauliMomentum q a ψ i x) = 0 from p, smul_zero, add_zero,
    show ∑ i, pauliMomentum q a (pauliMomentum q a ψ i) i x = _ from e,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, frame_direction, Matrix.smul_mulVec,
    smul_smul, b, Matrix.mulVec_mulVec]

end Zitter.SelfField
