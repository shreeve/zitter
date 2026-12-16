/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.VelocityMap

/-!
# A converse for the density of linear pairs

For two arbitrary linear forms, equality with the round profile
on a single slice forces unitarity. Only four evaluations of
the density are used in this direction.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

open Real
variable {a b c d : ℂ}

private theorem linear_polarization
    (p : ‖a‖ ^ 2 + ‖c‖ ^ 2 = 1) (q : ‖b‖ ^ 2 + ‖d‖ ^ 2 = 1)
    (r : ‖a + b‖ ^ 2 + ‖c + d‖ ^ 2 = 2)
    (s : ‖a * Complex.I + b‖ ^ 2 + ‖c * Complex.I + d‖ ^ 2 = 2) :
    !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply unitary_columns.mpr
  apply_fun (fun z : ℝ => (z : ℂ)) at p q r s
  simp only [Complex.ofReal_add, complex_sq_eq, Complex.ofReal_one, Complex.ofReal_ofNat,
    star_add, star_mul',
    show star Complex.I = -Complex.I by rw [Complex.star_def, Complex.conj_I]] at p q r s
  refine ⟨p, q, ?_⟩
  linear_combination (r - p - q + Complex.I * (s - p - q))/2 +
    ((star a*b + star c*d) - (star b*a + star d*c) +
      Complex.I * (star a*a + star c*c)) / 2 * Complex.I_mul_I

theorem hopfMix_round_iff (m t : ℝ) (a b c d : ℂ) :
    (∀ y, waveCurrent (hopfMix m a b c d (slice t y)) 0 =
      waveCurrent (lossClock m (slice t y)) 0) ↔
    !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  refine ⟨fun e => ?_, fun h y => unitary_density h m _⟩
  have h (y : Space) :
      ‖a * hopfU (slice t y) + b * hopfV (slice t y)‖ ^ 2 +
      ‖c * hopfU (slice t y) + d * hopfV (slice t y)‖ ^ 2 = 1 := by
    apply mul_right_cancel₀ (lossClock_density_pos m (slice t y)).ne'
    rw [one_mul]
    have k := e y
    rw [hopfMix_density] at k
    exact k
  have aux (a b c d z : ℂ) (hz : ‖z‖ ^ 2 = 1/2)
      (e : ‖a*z + b*z‖ ^ 2 + ‖c*z + d*z‖ ^ 2 = 1) :
      ‖a+b‖ ^ 2 + ‖c+d‖ ^ 2 = 2 := by
    rw [← add_mul, ← add_mul, norm_mul, norm_mul, mul_pow, mul_pow, hz] at e
    linarith
  obtain ⟨p,q,_⟩ := balancePoint_coordinates t
  apply linear_polarization
  · have k : hopfU (slice t ![1,0,0]) = 1 ∧ hopfV (slice t ![1,0,0]) = 0 := by
      constructor <;> apply Complex.ext <;> norm_num [hopfU, hopfV, slice, lossDen]
    simpa only [k.1, k.2, mul_one, mul_zero, add_zero] using h ![1,0,0]
  · obtain ⟨u,v⟩ := origin_coordinates t
    simpa only [u, v, mul_zero, zero_add, mul_one] using h 0
  · apply aux _ _ _ _ _ q
    simpa only [← p] using h balancePoint
  obtain ⟨u,v⟩ := quadraturePoint_coordinates t
  apply aux _ _ _ _ _ q
  simpa only [u, v, mul_assoc] using h quadraturePoint

theorem hopfMix_empty (m : ℝ) : hopfMix m 0 0 0 0 = 0 := by
  funext x i
  fin_cases i <;> simp [hopfMix_apply, hopfLinear, lossWave, lossSeed]


end Zitter.SelfField
