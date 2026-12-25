/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundStretched

/-!
# Cartesian Dirac residual at arbitrary angular index
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open CorrelationCircle SelfField
open scoped NNReal

variable {m E e v p q r : ℝ} {P Q V : ℝ → ℝ} {x : Position} {l : ℕ}

theorem beta_spinor (flip : Bool) (m a b : ℝ) (x : Position) :
    m • CorrelationCircle.B.mulVec (a • pole flip + Complex.I • b • slash x (pole flip)) =
      a • signedMass flip m • pole flip +
        Complex.I • b • -signedMass flip m • slash x (pole flip) := by
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_smul,
    smul_add,smul_comm m a,pole_upper,smul_comm m Complex.I,smul_comm m b,pole_lower]

theorem principal_residual (l : ℕ) (flip : Bool) (m E v p q : ℝ)
    (P Q : ℝ → ℝ) (hx : 0 < ‖x‖) :
    let u := pole flip
    let d := signedMass flip m
    let r := ‖x‖
    let n := (l : ℝ) + 1
    staticHamiltonian m 1 v 0 (spinor P Q u x) (jet P Q u x p q) - E • spinor P Q u x +
      (((l : ℝ) * lowerWave Q r) • u +
        ((l : ℝ) * largeWave P r / r ^ 2) • (Complex.I • slash x u)) =
      ((q - ((E - d - v) * P r - n * Q r / r)) / r) • u -
        ((p - (n * P r / r - (d + E - v) * Q r)) / r ^ 2) • (Complex.I • slash x u) := by
  dsimp only
  rw [staticHamiltonian,jet,sum_gradient,spinor,beta_spinor,staticAction,one_smul]
  simp only [PiLp.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero, smul_add,
    smul_smul (-Complex.I) Complex.I, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
    neg_smul, smul_neg, largeWave, lowerWave]
  simp only [smul_comm Complex.I (_ : ℝ)]
  generalize Complex.I • slash x (pole flip) = z
  match_scalars <;> field_simp <;> ring

theorem stretched_residual (l : ℕ) (flip : Bool) (m E v p q : ℝ)
    (P Q : ℝ → ℝ) (hx : 0 < ‖x‖) :
    let u := pole flip
    let d := signedMass flip m
    let r := ‖x‖
    let n := (l : ℝ) + 1
    staticHamiltonian m 1 v 0 (stretched l flip P Q x) (stretchedJet l flip P Q x p q) -
      E • stretched l flip P Q x =
      winding l x • (((q - ((E - d - v) * P r - n * Q r / r)) / r) • u -
        ((p - (n * P r / r - (d + E - v) * Q r)) / r ^ 2) • (Complex.I • slash x u)) := by
  dsimp only
  rw [← principal_residual l flip m E v p q P Q hx]
  simp only [staticHamiltonian,stretched,stretchedJet,Matrix.mulVec_add,
    Matrix.mulVec_smul,Finset.sum_add_distrib,staticAction,one_smul,PiLp.zero_apply,
    zero_smul,Finset.sum_const_zero,sub_zero,smul_add,smul_sub]
  have w := winding_action l flip hx (largeWave P ‖x‖) (lowerWave Q ‖x‖)
  simp only [Matrix.mulVec_smul] at w
  rw [← Finset.smul_sum, spinor, w]
  simp only [smul_add,smul_comm m (winding l x),smul_comm E (winding l x),
    smul_comm v (winding l x),smul_comm (-Complex.I) (winding l x)]
  abel

end Zitter.BoundElectron
