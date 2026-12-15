/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.DiagonalLocus

/-!
# A two-point density test for the radius of the null pattern

At strength five the contrast between an equatorial point
and a pole on the same sphere measures the square of the
projected radius. The scale of the spinor cancels.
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

open Polynomial
variable {p p' : Polynomial ℂ}

variable {ω s b : ℝ} {n : ℕ}

variable {γ : ℝ → Spacetime}

theorem diagonal_contrast (hu : u ≠ 0) (hz : z ≠ 0) {ε : ℂ} (he : ε = 1 ∨ ε = -1)
    (m t : ℝ) :
    let ψ := hopfMix m u 0 0 (ε / z * u)
    0 < waveCurrent (ψ (slice t ![0,0,1])) 0 ∧
    waveCurrent (ψ (slice t ![1,0,0])) 0 =
      ‖z‖^2 * waveCurrent (ψ (slice t ![0,0,1])) 0 := by
  have a : hopfU (slice t ![1,0,0]) = 1 ∧ hopfV (slice t ![1,0,0]) = 0 := by
    constructor <;> apply Complex.ext <;> norm_num [hopfU,hopfV,slice,lossDen]
  have b : hopfU (slice t ![0,0,1]) = 0 ∧ hopfV (slice t ![0,0,1]) = Complex.I := by
    constructor <;> apply Complex.ext <;> norm_num [hopfU,hopfV,slice,lossDen]
  have d : ‖ε‖ = 1 := by rcases he with rfl|rfl <;> simp
  have p := norm_pos_iff.mpr hu
  have r := norm_pos_iff.mpr hz
  have w := pi_pos
  simp only [hopfMix_density, hopfLinear, a.1,a.2,b.1,b.2, zero_mul, mul_zero, add_zero,
    zero_add, mul_one, norm_zero, norm_mul,norm_div,d,Complex.norm_I,lossClock_density]
  norm_num [lossDen,slice]
  constructor
  · positivity
  field_simp

theorem diagonal_density (h : ‖u‖ = ‖v‖) (m : ℝ) (w : Spacetime) :
    waveCurrent (hopfMix m u 0 0 v w) 0 = ‖u‖^2 * waveCurrent (lossClock m w) 0 := by
  simp only [hopfMix_density,hopfLinear,zero_mul,add_zero,zero_add,norm_mul,mul_pow,← h,
    ← mul_add,hopf_coordinates,mul_one]

theorem diagonal_round_iff (hu : u ≠ 0) (hz : z ≠ 0) {ε : ℂ} (he : ε = 1 ∨ ε = -1)
    (m t : ℝ) : RadialDensity (hopfMix m u 0 0 (ε / z * u)) t ↔ ‖z‖ = 1 := by
  constructor
  · intro r
    obtain ⟨p,d⟩ := diagonal_contrast hu hz he m t
    have b := r (slice t ![1,0,0]) (slice t ![0,0,1]) rfl rfl (by norm_num [slice,lossDen])
    rw [b] at d
    have k := (mul_right_cancel₀ p.ne' (d.symm.trans (one_mul _).symm))
    exact (sq_eq_one_iff.mp k).resolve_right (by linarith [norm_nonneg z])
  intro e
  have d : ‖ε‖ = 1 := by rcases he with rfl|rfl <;> simp
  have a : ‖u‖ = ‖ε / z * u‖ := by rw [norm_mul,norm_div,d,e,div_one,one_mul]
  intro x w _ _ b
  rw [diagonal_density a,diagonal_density a,lossClock_density,lossClock_density,b]

end Zitter.SelfField
