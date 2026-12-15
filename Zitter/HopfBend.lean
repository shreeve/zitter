/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfReturn

/-!
# Curvature of the unit field lines

Let T = N/R. Along a unit field line the spatial acceleration
is 2(ZT - x)/R. Its norm is |ξ| and its derivative is -|ξ|² T.
This gives the curvature and the circle radius without a choice
of angular coordinate on the line.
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

open Real
variable {k : ℕ} {j : Fin 4} {u v z : ℂ}

variable {σ γ : ℝ → Spacetime} {s : ℝ}

/-- Spatial acceleration when the field line is traversed at unit speed. -/
def hopfBend (x : Spacetime) (i : Fin 3) : ℝ :=
  2 * (x 3 * hopfUnit x i.succ - x i.succ) / lossDen x

theorem hopfBend_examples :
    hopfBend 0 = 0 ∧ hopfBend (basis 1) 0 = -1 := by
  constructor
  · funext i
    simp [hopfBend]
  change 2 * ((0:ℝ) * hopfUnit (basis 1) 1 - 1) / lossDen (basis 1) = -1
  norm_num [basis, lossDen]

theorem hopfUnit_dot (x : Spacetime) :
    ∑ i : Fin 3, hopfUnit x i.succ * x i.succ = x 3 := by
  have d := lossDen_pos x
  rw [Fin.sum_univ_three]
  simp only [hopfUnit, Pi.smul_apply, smul_eq_mul, Fin.reduceSucc]
  field_simp
  simp [lossAxis, lossDen]
  ring

theorem hopfU_length (x : Spacetime) :
    ‖hopfU x‖ ^ 2 = 4 * (x 1^2 + x 2^2) / lossDen x ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hopfU]
  ring

theorem hopfU_vertical (x : Spacetime) :
    ‖hopfU x‖ ^ 2 = 2 * (1 - hopfUnit x 3) / lossDen x := by
  have d := lossDen_pos x
  rw [hopfU_length]
  simp only [hopfUnit, Pi.smul_apply, smul_eq_mul]
  field_simp
  simp [lossAxis, lossDen]
  ring

theorem hopfU_bound (x : Spacetime) :
    ‖hopfU x‖ ≤ 1 ∧ (‖hopfU x‖ = 1 ↔ hopfV x = 0) := by
  have h := hopf_coordinates x
  refine ⟨by nlinarith [sq_nonneg ‖hopfV x‖], ?_⟩
  rw [← norm_eq_zero (E := ℂ)]
  constructor <;> intro a <;> nlinarith [norm_nonneg (hopfU x)]

theorem hopfBend_orthogonal (x : Spacetime) :
    ∑ i : Fin 3, hopfUnit x i.succ * hopfBend x i = 0 := by
  have e (i : Fin 3) : hopfUnit x i.succ * hopfBend x i =
      2 / lossDen x * (x 3 * hopfUnit x i.succ ^ 2 - hopfUnit x i.succ * x i.succ) := by
    rw [hopfBend]
    ring
  simp only [e, ← Finset.mul_sum, Finset.sum_sub_distrib, hopfUnit_length, hopfUnit_dot,
    mul_one, sub_self, mul_zero]

theorem hopfBend_length (x : Spacetime) :
    ∑ i : Fin 3, hopfBend x i ^ 2 = ‖hopfU x‖ ^ 2 := by
  have e (i : Fin 3) : hopfBend x i ^ 2 = 4 / lossDen x ^ 2 *
      (x 3^2 * hopfUnit x i.succ ^ 2 - 2*x 3 * (hopfUnit x i.succ * x i.succ) +
        x i.succ ^ 2) := by
    rw [hopfBend]
    ring
  simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hopfUnit_length, hopfUnit_dot, hopfU_length]
  rw [Fin.sum_univ_three]
  simp only [Fin.reduceSucc]
  ring

theorem hopfBend_unit (x : Spacetime) (u v : ℝ) :
    (∑ i : Fin 3, (u * hopfUnit x i.succ + v * hopfBend x i)^2) =
      u^2 + v^2 * ‖hopfU x‖ ^ 2 := by
  have e (i : Fin 3) : (u * hopfUnit x i.succ + v * hopfBend x i)^2 =
      u^2 * hopfUnit x i.succ ^ 2 + 2*u*v * (hopfUnit x i.succ * hopfBend x i) +
        v^2 * hopfBend x i ^ 2 := by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hopfUnit_length,
    hopfBend_length, hopfBend_orthogonal, mul_zero, mul_one, add_zero]

end Zitter.SelfField
