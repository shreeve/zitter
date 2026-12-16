/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfGap

/-!
# Stereographic coordinates for the Hopf circles

At fixed time a spatial point gives two complex numbers on the
unit three-sphere. Rotating both by the same phase gives one
field line. The line through the missing point is the z-axis.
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

/-- First complex coordinate on the sphere. -/
def hopfU (x : Spacetime) : ℂ := ⟨2 * x 1 / lossDen x, 2 * x 2 / lossDen x⟩

/-- Second complex coordinate, with real part tending to −1 at infinity. -/
def hopfV (x : Spacetime) : ℂ := ⟨(2 - lossDen x) / lossDen x, 2 * x 3 / lossDen x⟩

/-- Stereographic projection to the slice t. The inverse formulas
below exclude the missing pole (0,−1) by requiring 1 + re v ≠ 0. -/
def hopfPoint (t : ℝ) (u v : ℂ) : Spacetime :=
  ![t, u.re / (1 + v.re), u.im / (1 + v.re), v.im / (1 + v.re)]

theorem hopf_coordinates (x : Spacetime) :
    ‖hopfU x‖ ^ 2 + ‖hopfV x‖ ^ 2 = 1 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hopfU, hopfV]
  have p := lossDen_pos x
  field_simp
  unfold lossDen
  ring

theorem hopfPoint_inverse (x : Spacetime) :
    hopfPoint (x 0) (hopfU x) (hopfV x) = x := by
  have p := lossDen_pos x
  have b : 1 + (hopfV x).re = 2 / lossDen x := by
    change 1 + (2 - lossDen x) / lossDen x = _
    field_simp
    ring
  funext i
  unfold hopfPoint
  rw [b]
  fin_cases i <;> simp [hopfU, hopfV] <;> field_simp

theorem hopf_coordinate_examples :
    hopfU 0 = 0 ∧ hopfV 0 = 1 ∧ hopfU (basis 1) = 1 ∧ hopfV (basis 1) = 0 ∧
    hopfPoint 0 0 1 = 0 ∧ hopfPoint 0 1 0 = basis 1 ∧
    hopfV (hopfPoint 0 0 (-1)) ≠ -1 := by
  have z := hopfPoint_inverse 0
  have b := hopfPoint_inverse (basis 1)
  have a : hopfU 0 = 0 ∧ hopfV 0 = 1 ∧ hopfU (basis 1) = 1 ∧ hopfV (basis 1) = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Complex.ext <;> norm_num [hopfU, hopfV, lossDen, basis]
  obtain ⟨u,v,p,q⟩ := a
  rw [u,v] at z
  rw [p,q] at b
  exact ⟨u,v,p,q,z,b,by norm_num [hopfPoint, hopfV, lossDen, Complex.ext_iff]⟩

theorem hopfU_ne_zero (hx : x 1 ≠ 0) : hopfU x ≠ 0 := by
  intro h
  exact div_ne_zero (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hx) (lossDen_pos _).ne'
    (congrArg Complex.re h)

/-- A common phase turns twice as fast as the flow parameter. -/
def hopfTurn (s : ℝ) : ℂ := Complex.exp (2 * s * Complex.I)

/-- The closed field line through x, smooth whenever hopfU x ≠ 0. -/
def hopfOrbit (x : Spacetime) (s : ℝ) : Spacetime :=
  hopfPoint (x 0) (hopfTurn s * hopfU x) (hopfTurn s * hopfV x)

theorem hopfTurn_norm (s : ℝ) : ‖hopfTurn s‖ = 1 := by
  rw [hopfTurn, Complex.norm_exp]
  simp

theorem hopfTurn_zero : hopfTurn 0 = 1 := by simp [hopfTurn]

theorem hopfTurn_add_pi (s : ℝ) : hopfTurn (s + Real.pi) = hopfTurn s := by
  unfold hopfTurn
  rw [Complex.ofReal_add, mul_add, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem hopfOrbit_initial (x : Spacetime) : hopfOrbit x 0 = x := by
  simp only [hopfOrbit, hopfTurn_zero, one_mul, hopfPoint_inverse]

theorem hopfOrbit_periodic (x : Spacetime) : Function.Periodic (hopfOrbit x) Real.pi := by
  intro s
  simp only [hopfOrbit, hopfTurn_add_pi]

theorem hopfOrbit_time (x : Spacetime) (s : ℝ) : hopfOrbit x s 0 = x 0 := rfl

theorem hopfOrbit_examples :
    hopfOrbit (basis 1) 0 = basis 1 ∧ hopfOrbit (basis 1) (Real.pi/2) ≠ basis 1 := by
  refine ⟨hopfOrbit_initial _, ?_⟩
  have z : hopfTurn (Real.pi/2) = -1 := by
    unfold hopfTurn
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, show 2 * ((Real.pi : ℂ) / 2) = Real.pi by ring,
      Complex.exp_pi_mul_I]
  intro h
  have e := congrFun h 1
  rw [hopfOrbit, z, hopf_coordinate_examples.2.2.1, hopf_coordinate_examples.2.2.2.1] at e
  norm_num [hopfPoint, basis] at e

end Zitter.SelfField
