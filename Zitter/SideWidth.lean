/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SideChannel
import Zitter.TransverseWidth

/-!
# Zero spin projection with arbitrarily small positive thickness

A state aligned along x has zero projection along z. Increase
the prescribed magnetic field to confine it in z, leaving the
longitudinal envelope and mass fixed.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {b m k t : ℝ} {x : Spacetime} {y : Space}

theorem side_charge (b k t : ℝ) : chargeAt (sideWave b k) t =
    2 * k ^ 2 * ((∫ z : ℝ, exp (-√(1 + z ^ 2))) * √(π / b) * √(π / b)) := by
  rw [← profile_charge]
  simp only [profile, side_density, integral_const_mul]
  have h := transverse_integrals b (fun z => exp (-b * z ^ 2))
  rw [integral_gaussian b] at h
  exact congrArg (fun a => 2 * k ^ 2 * a) h

theorem side_width (hb : 0 < b) (k t : ℝ) :
    (∫ y : Space, y 2 ^ 2 * waveCurrent (sideWave b k (slice t y)) 0) =
      (1 / (2 * b)) * chargeAt (sideWave b k) t := by
  have h (y : Space) : y 2 ^ 2 * waveCurrent (sideWave b k (slice t y)) 0 =
      2 * k ^ 2 * (exp (-√(1 + y 0 ^ 2)) * exp (-b * y 1 ^ 2) *
        (y 2 ^ 2 * exp (-b * y 2 ^ 2))) := by
    rw [side_density]
    change y 2 ^ 2 * (2 * k ^ 2 * (exp (-√(1 + y 0 ^ 2)) * exp (-b * y 1 ^ 2) *
        exp (-b * y 2 ^ 2))) = _
    ring
  simp_rw [h]
  rw [integral_const_mul, transverse_integrals b (fun z => z ^ 2 * exp (-b * z ^ 2)),
    transverse_gaussian_width hb, integral_gaussian b, side_charge]
  ring

theorem side_normalization (hb : 0 < b) :
    ∃ k : ℝ, 0 < k ∧ (∀ t, chargeAt (sideWave b k) t = 1) ∧
      ∀ t, Integrable (fun y => y 2 ^ 2 * waveCurrent (sideWave b k (slice t y)) 0) ∧
        (∫ y, y 2 ^ 2 * waveCurrent (sideWave b k (slice t y)) 0) = 1 / (2 * b) := by
  let N := (∫ z : ℝ, exp (-√(1 + z ^ 2))) * √(π / b) * √(π / b)
  have p : 0 < N := by
    have h := polar_axis_positive
    unfold N
    positivity
  let k := (√(2 * N))⁻¹
  have h (t) : chargeAt (sideWave b k) t = 1 := by
    rw [side_charge]
    change 2 * k ^ 2 * N = 1
    unfold k
    rw [inv_pow, sq_sqrt (by positivity : 0 ≤ 2 * N)]
    field_simp
  refine ⟨k, by unfold k; positivity, h, fun t => ?_⟩
  have e := side_width hb k t
  rw [h t, mul_one] at e
  exact ⟨Integrable.of_integral_ne_zero (e.trans_ne (by positivity)), e⟩

end Zitter.SelfField
