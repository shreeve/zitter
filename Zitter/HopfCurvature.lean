/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfBend

/-!
# Tangent and curvature equations on a unit field line

Differentiation gives the plane curve equations globally,
including at zero curvature. Only after establishing those
identities do we distinguish the axis from circular lines.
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

variable (d : HasDerivAt σ (hopfUnit (σ s)) s)
include d

theorem hopfArc_den :
    HasDerivAt (fun r => lossDen (σ r)) (2 * σ s 3) s := by
  have e := hasDerivAt_pi.mp d
  have a := hopfUnit_dot (σ s)
  rw [Fin.sum_univ_three] at a
  simp only [Fin.reduceSucc] at a
  convert ((((e 1).pow 2).add ((e 2).pow 2)).add ((e 3).pow 2)).const_add 1 using 1
  · rfl
  linear_combination -2*a

theorem hopfArc_axis (i : Fin 3) :
    HasDerivAt (fun r => lossAxis (σ r) i.succ)
      (4 * σ s 3 * hopfUnit (σ s) i.succ - 2 * σ s i.succ) s := by
  have a := lossDen_pos (σ s)
  have e := hasDerivAt_pi.mp d
  have p : HasDerivAt (fun r => lossAxis (σ r) 1)
      (4 * σ s 3 * hopfUnit (σ s) 1 - 2 * σ s 1) s := by
    convert (((e 1).const_mul 2).mul (e 3)).sub ((e 2).const_mul 2) using 1
    · rfl
    simp only [hopfUnit, Pi.smul_apply, smul_eq_mul]
    field_simp
    simp [lossAxis, lossDen]
    ring
  have q : HasDerivAt (fun r => lossAxis (σ r) 2)
      (4 * σ s 3 * hopfUnit (σ s) 2 - 2 * σ s 2) s := by
    convert (((e 2).const_mul 2).mul (e 3)).add ((e 1).const_mul 2) using 1
    · rfl
    simp only [hopfUnit, Pi.smul_apply, smul_eq_mul]
    field_simp
    simp [lossAxis, lossDen]
    ring
  have r : HasDerivAt (fun r => lossAxis (σ r) 3)
      (4 * σ s 3 * hopfUnit (σ s) 3 - 2 * σ s 3) s := by
    convert ((((e 1).pow 2).const_sub 1).sub ((e 2).pow 2)).add ((e 3).pow 2) using 1
    · rfl
    simp only [hopfUnit, Pi.smul_apply, smul_eq_mul]
    field_simp
    simp [lossAxis, lossDen]
    ring
  fin_cases i
  · exact p
  · exact q
  exact r

theorem hopfUnit_deriv (i : Fin 3) :
    HasDerivAt (fun r => hopfUnit (σ r) i.succ) (hopfBend (σ s) i) s := by
  have h := lossDen_pos (σ s)
  have a := ((hopfArc_den d).inv h.ne').mul (hopfArc_axis d i)
  convert a using 1
  · rfl
  simp only [hopfBend, hopfUnit, Pi.smul_apply, smul_eq_mul, Pi.inv_apply]
  field_simp
  ring

theorem hopfBend_deriv (i : Fin 3) :
    HasDerivAt (fun r => hopfBend (σ r) i) (-(‖hopfU (σ s)‖^2) * hopfUnit (σ s) i.succ) s := by
  have h := lossDen_pos (σ s)
  have e := hasDerivAt_pi.mp d
  have a := ((((e 3).mul (hopfUnit_deriv d i)).sub (e i.succ)).const_mul 2).div
    (hopfArc_den d) h.ne'
  convert a using 1
  · rfl
  rw [hopfU_vertical]
  simp only [hopfBend, Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

theorem hopfCurvature_deriv :
    HasDerivAt (fun r => ‖hopfU (σ r)‖ ^ 2) 0 s := by
  have h := lossDen_pos (σ s)
  have p : HasDerivAt (fun r => hopfUnit (σ r) 3)
      (2 * (σ s 3 * hopfUnit (σ s) 3 - σ s 3) / lossDen (σ s)) s := hopfUnit_deriv d 2
  have a := ((p.const_sub 1).const_mul 2).div (hopfArc_den d) h.ne'
  simp only [hopfU_vertical]
  convert a using 1
  field_simp
  ring

omit d

theorem hopfArc_curvature (h : ∀ r, HasDerivAt σ (hopfUnit (σ r)) r) (s r : ℝ) :
    ‖hopfU (σ s)‖ ^ 2 = ‖hopfU (σ r)‖ ^ 2 :=
  is_const_of_deriv_eq_zero (fun t => (hopfCurvature_deriv (h t)).differentiableAt)
    (fun t => (hopfCurvature_deriv (h t)).deriv) s r

end Zitter.SelfField
