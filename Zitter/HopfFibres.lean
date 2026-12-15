/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfChart

/-!
# Every closed line meets both the chart and the unit sphere

For ξ nonzero, two points on one time slice have equal quotients
exactly when a common phase carries one to the other. Rotating η
to the imaginary axis gives an intersection with the unit sphere
of physical space.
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

theorem hopfTurn_surjective (hz : ‖z‖ = 1) : ∃ s, hopfTurn s = z := by
  refine ⟨z.arg/2, ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  unfold hopfTurn
  rw [Complex.ofReal_div, Complex.ofReal_ofNat, show 2 * ((z.arg:ℂ)/2) = z.arg by ring, h]

theorem hopfRatio_iff_orbit {w : Spacetime} (hx : hopfU x ≠ 0) (ht : w 0 = x 0) :
    hopfU w ≠ 0 ∧ hopfRatio w = hopfRatio x ↔ ∃ s, hopfOrbit x s = w := by
  constructor
  · rintro ⟨hw,he⟩
    let a := hopfU w / hopfU x
    have p : a * hopfU x = hopfU w := div_mul_cancel₀ _ hx
    have q : a * hopfV x = hopfV w := by
      unfold hopfRatio at he
      unfold a
      rw [div_mul_eq_mul_div, div_eq_iff hx, mul_comm (hopfU w), ← (div_eq_div_iff hw hx).mp he]
    have k : ‖a‖ = 1 := by
      have e := hopf_coordinates w
      rw [← p, ← q, norm_mul, norm_mul, mul_pow, mul_pow, ← mul_add,
        hopf_coordinates, mul_one] at e
      nlinarith [norm_nonneg a]
    obtain ⟨s,hs⟩ := hopfTurn_surjective k
    refine ⟨s, ?_⟩
    rw [hopfOrbit, hs, p, q, ← ht, hopfPoint_inverse]
  rintro ⟨s,rfl⟩
  refine ⟨?_, hopfRatio_orbit hx s⟩
  rw [(hopfOrbit_coordinates hx s).1]
  exact mul_ne_zero (Complex.exp_ne_zero _) hx

theorem hopfChart_orbit (hx : hopfU x ≠ 0) (ht : x 0 = t) :
    ∃ s, hopfOrbit (hopfChart t (hopfRatio x)) s = x :=
  (hopfRatio_iff_orbit (hopfChart_off_axis _ _) ht).mp ⟨hx, (hopfRatio_chart _ _).symm⟩

private theorem turn_imaginary (z : ℂ) :
    ∃ s, (hopfTurn s * z).re = 0 := by
  let a := Complex.exp (↑z.arg * Complex.I)
  have p : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have e : a ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨s,hs⟩ := hopfTurn_surjective (z := Complex.I/a)
    (by rw [norm_div, Complex.norm_I, p, div_one])
  refine ⟨s, ?_⟩
  have k : hopfTurn s * z = Complex.I * (‖z‖ : ℂ) := by
    rw [hs, div_mul_eq_mul_div, div_eq_iff e, mul_assoc, show (‖z‖ : ℂ) * a = z from
      Complex.norm_mul_exp_arg_mul_I _]
  rw [k]
  simp

theorem hopfOrbit_unit_sphere (hx : hopfU x ≠ 0) :
    ∃ s, lossDen (hopfOrbit x s) = 2 := by
  obtain ⟨s,hs⟩ := turn_imaginary (hopfV x)
  refine ⟨s, ?_⟩
  have e : ‖hopfTurn s * hopfU x‖ ^ 2 + ‖hopfTurn s * hopfV x‖ ^ 2 = 1 := by
    simpa only [norm_mul, hopfTurn_norm, one_mul] using hopf_coordinates x
  have p : hopfTurn s ≠ 0 := Complex.exp_ne_zero _
  rw [hopfOrbit, hopfPoint_den (mul_ne_zero p hx) e, hs,
    add_zero, div_one]

end Zitter.SelfField
