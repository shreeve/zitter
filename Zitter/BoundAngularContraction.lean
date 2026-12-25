/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundWindingActions

/-!
# Radial contraction and Clifford contraction of the Cartesian gradient
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open CorrelationCircle SelfField
open scoped NNReal

variable {m E e v p q r : ℝ} {P Q V : ℝ → ℝ} {x : Position} {l : ℕ}

theorem windingJet_radial (l : ℕ) (u : Column) (hx : 0 < ‖x‖) :
    radialAction x (fun i => windingJet l x i • u) = 0 := by
  have t (i : Fin 3) :
      x i • windingJet l x i • u = ((x i : ℂ) * windingJet l x i) • u := by
    rw [mul_smul]
    rfl
  simp only [radialAction,t,← Finset.sum_smul,winding_radial l hx,zero_smul]

theorem stretched_radial (l : ℕ) (flip : Bool) (P Q : ℝ → ℝ) (p q : ℝ) (hx : 0 < ‖x‖) :
    let r := ‖x‖
    let u := pole flip
    radialAction x (stretchedJet l flip P Q x p q) =
      winding l x • ((p - P r / r) • u +
        Complex.I • (((q - Q r / r) / r) • slash x u)) := by
  have d (F : Fin 3 → Column) (v : Column) :
      radialAction x (fun i => windingJet l x i • v + winding l x • F i) =
        winding l x • radialAction x F := by
    have y : (∑ i, x i • windingJet l x i • v) = 0 := windingJet_radial l v hx
    simp only [radialAction,smul_add,smul_comm (_ : ℝ) (winding l x),Finset.sum_add_distrib,
      y,zero_add,Finset.smul_sum]
  dsimp only
  unfold stretchedJet
  rw [d,jet,radial_gradient hx, lowerWave]
  rw [mul_div_cancel₀ _ hx.ne', show ‖x‖ * ((q - 2 * Q ‖x‖ / ‖x‖) / ‖x‖ ^ 2) +
    Q ‖x‖ / ‖x‖ ^ 2 = (q - Q ‖x‖ / ‖x‖) / ‖x‖ by field_simp; ring]

theorem slash_smul_complex (x : Position) (a : ℂ) (v : Column) :
    slash x (a • v) = a • slash x v := by
  simp only [slash,Matrix.mulVec_smul,smul_comm (_ : ℝ) a,Finset.smul_sum]

theorem stretched_contract (l : ℕ) (flip : Bool) (P Q : ℝ → ℝ) (p q : ℝ)
    (hx : 0 < ‖x‖) :
    let r := ‖x‖
    let u := pole flip
    let n := (l : ℝ) + 1
    slash x (∑ i, (A i).mulVec (stretchedJet l flip P Q x p q i)) =
      winding l x • ((p - n * P r / r) • u +
        Complex.I • (((q + n * Q r / r) / r) • slash x u)) := by
  have h := stretched_residual l flip 0 0 0 p q P Q hx
  have j : signedMass flip 0 = 0 := by simp [signedMass]
  simp only [staticHamiltonian,staticAction, PiLp.zero_apply,zero_smul,
    Finset.sum_const_zero,sub_zero,add_zero,one_smul,j,zero_mul,zero_sub,sub_neg_eq_add] at h
  have t := congrArg (fun w => Complex.I • w) h
  simp only [smul_smul Complex.I (-Complex.I), mul_neg, Complex.I_mul_I, neg_neg,one_smul] at t
  dsimp only
  rw [t,smul_comm Complex.I (winding l x),slash_smul_complex,smul_sub,
    smul_comm Complex.I (_ : ℝ),smul_comm Complex.I (_ : ℝ),
    smul_smul Complex.I Complex.I, Complex.I_mul_I,neg_one_smul,smul_neg,sub_neg_eq_add,
    add_comm,smul_comm (_ : ℝ) Complex.I,slash_linear,slash_square]
  simp only [← mul_smul,div_mul_cancel₀ _ (pow_ne_zero 2 hx.ne')]

end Zitter.BoundElectron
