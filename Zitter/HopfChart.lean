/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LinearConverse

/-!
# Labelling the closed field lines

Off the third axis, the quotient η/ξ is unchanged by the common
phase rotation. Every complex number gives a representative on the
slice with ξ positive real. At ξ = 0 the totalized quotient is zero
and cannot be used as a label.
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

theorem hopfPoint_den_of_ne (hp : 1 + v.re ≠ 0)
    (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) (t : ℝ) :
    lossDen (hopfPoint t u v) = 2 / (1 + v.re) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
  simp [hopfPoint, lossDen]
  field_simp
  nlinarith

theorem hopfPoint_coordinates_of_ne (hp : 1 + v.re ≠ 0)
    (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) (t : ℝ) :
    hopfU (hopfPoint t u v) = u ∧ hopfV (hopfPoint t u v) = v := by
  constructor <;> apply Complex.ext <;>
    simp only [hopfU, hopfV, hopfPoint_den_of_ne hp h] <;>
    (try simp [hopfPoint]) <;> field_simp
  ring

theorem hopfPoint_den (hu : u ≠ 0) (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) (t : ℝ) :
    lossDen (hopfPoint t u v) = 2 / (1 + v.re) :=
  hopfPoint_den_of_ne (hopf_projection_positive hu h).ne' h t

theorem hopfPoint_coordinates (hu : u ≠ 0) (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) (t : ℝ) :
    hopfU (hopfPoint t u v) = u ∧ hopfV (hopfPoint t u v) = v :=
  hopfPoint_coordinates_of_ne (hopf_projection_positive hu h).ne' h t

theorem hopfOrbit_coordinates (hx : hopfU x ≠ 0) (s : ℝ) :
    hopfU (hopfOrbit x s) = hopfTurn s * hopfU x ∧
    hopfV (hopfOrbit x s) = hopfTurn s * hopfV x :=
  hopfPoint_coordinates (mul_ne_zero (show hopfTurn s ≠ 0 from Complex.exp_ne_zero _) hx)
    (by simpa only [norm_mul, hopfTurn_norm, one_mul] using hopf_coordinates x) _

/-- Stereographic coordinate of the base of the Hopf fibration.
Only points with nonzero first coordinate are in this chart. -/
def hopfRatio (x : Spacetime) : ℂ := hopfV x / hopfU x

theorem hopfRatio_orbit (hx : hopfU x ≠ 0) (s : ℝ) :
    hopfRatio (hopfOrbit x s) = hopfRatio x := by
  obtain ⟨a,b⟩ := hopfOrbit_coordinates hx s
  rw [hopfRatio, a, b, mul_div_mul_left _ _ (show hopfTurn s ≠ 0 from Complex.exp_ne_zero _)]
  rfl

/-- First homogeneous coordinate of the chosen representative. -/
def chartWeight (z : ℂ) : ℝ := (√(1 + ‖z‖ ^ 2))⁻¹

theorem chartWeight_pos (z : ℂ) : 0 < chartWeight z := by
  unfold chartWeight
  positivity

theorem chartWeight_sphere (z : ℂ) :
    ‖(chartWeight z : ℂ)‖ ^ 2 + ‖z * (chartWeight z : ℂ)‖ ^ 2 = 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (chartWeight_pos _),
    mul_pow, ← one_add_mul, chartWeight, inv_pow, sq_sqrt (by positivity)]
  exact mul_inv_cancel₀ (by positivity)

/-- A point of the fibre of z = η/ξ on the slice at time t. -/
def hopfChart (t : ℝ) (z : ℂ) : Spacetime :=
  hopfPoint t (chartWeight z) (z * (chartWeight z : ℂ))

theorem hopfChart_coordinates (t : ℝ) (z : ℂ) :
    hopfU (hopfChart t z) = chartWeight z ∧
    hopfV (hopfChart t z) = z * (chartWeight z : ℂ) :=
  hopfPoint_coordinates (Complex.ofReal_ne_zero.mpr (chartWeight_pos z).ne')
    (chartWeight_sphere z) _

theorem hopfChart_off_axis (t : ℝ) (z : ℂ) : hopfU (hopfChart t z) ≠ 0 := by
  rw [(hopfChart_coordinates t z).1]
  exact Complex.ofReal_ne_zero.mpr (chartWeight_pos z).ne'

theorem hopfChart_time (t : ℝ) (z : ℂ) : hopfChart t z 0 = t := rfl

theorem hopfRatio_chart (t : ℝ) (z : ℂ) : hopfRatio (hopfChart t z) = z := by
  obtain ⟨a,b⟩ := hopfChart_coordinates t z
  rw [hopfRatio, a, b, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (chartWeight_pos z).ne')]

theorem hopfChart_examples (t : ℝ) :
    chartWeight 0 = 1 ∧ chartWeight 1 ≠ 1 ∧ hopfRatio (slice t 0) = 0 ∧
    hopfRatio (hopfChart t 0) = 0 ∧ hopfChart t 0 ≠ slice t 0 ∧ hopfChart t 0 ≠ hopfChart t 1 := by
  refine ⟨by simp [chartWeight], ?_, ?_, hopfRatio_chart _ _, ?_, ?_⟩
  · intro h
    have p := chartWeight_sphere 1
    norm_num [h] at p
  · rw [hopfRatio, (origin_coordinates t).1, div_zero]
  · intro h
    exact hopfChart_off_axis t 0 ((congrArg hopfU h).trans (origin_coordinates t).1)
  intro h
  have p := congrArg hopfRatio h
  simp [hopfRatio_chart] at p

end Zitter.SelfField
