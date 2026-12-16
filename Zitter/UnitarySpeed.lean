/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.UnitaryMix

/-!
# Three current readings on the round profile

At the origin one can use three times the integrated dipole.
The other two points probe the real and imaginary superpositions
of the two sphere coordinates.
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

theorem unitary_current (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (m : ℝ) (x : Spacetime) (i : Fin 3) :
    waveCurrent (hopfMix m a b c d x) i.succ =
      -(Complex.exp (↑(2*m*x 0) * Complex.I) *
        (2 * star (hopfLinear a b x) * hopfLinear c d x)).re *
        waveCurrent (hopfMix m a b c d x) 0 * lossAxis x i.succ / lossDen x := by
  rw [unitary_density h, lossClock_density, hopfMix_apply, loss_current]
  have k (u v z : ℂ) : star (u / π) * (v / π) * z =
      (↑((π^2)⁻¹) : ℂ) * (z * (2 * star u * v)) / 2 := by
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  rw [k, Complex.div_ofNat_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem unitary_speed (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (m : ℝ) (x : Spacetime) :
    hopfSpeed (hopfMix m a b c d x) x =
      -(Complex.exp (↑(2*m*x 0) * Complex.I) *
        (2 * star (hopfLinear a b x) * hopfLinear c d x)).re := by
  have p : waveCurrent (hopfMix m a b c d x) 0 ≠ 0 := by
    rw [unitary_density h]
    exact (lossClock_density_pos _ _).ne'
  exact hopfSpeed_eq p (unitary_current h m x)

theorem origin_coordinates (t : ℝ) :
    hopfU (slice t 0) = 0 ∧ hopfV (slice t 0) = 1 := by
  constructor <;> apply Complex.ext <;> norm_num [hopfU, hopfV, lossDen, slice]

theorem unitary_origin (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ) (m t : ℝ) :
    hopfSpeed (hopfMix m a b c d (slice t 0)) (slice t 0) =
      -(Complex.exp (↑(2*m*t) * Complex.I) * (2 * star b * d)).re := by
  obtain ⟨u,v⟩ := origin_coordinates t
  rw [unitary_speed h]
  simp only [hopfLinear, u, v, mul_zero, zero_add, mul_one]
  rfl

theorem unitary_dipole (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ) (m t : ℝ) :
    3 * (∫ y, dipoleDensity (hopfMix m a b c d) t y) =
      hopfSpeed (hopfMix m a b c d (slice t 0)) (slice t 0) := by
  have e := unitary_charge h m t
  have hi := Integrable.of_integral_ne_zero (((profile_charge _ _).trans e).trans_ne one_ne_zero)
  have k (z : ℂ) : z * (2/3 * (star a * c + 2 * star b * d)) =
      z * (2 * star b * d) / 3 := by
    linear_combination (2/3*z) * (unitary_rows h).2.2
  rw [(hopf_dipole_overlap one_ne_zero (by norm_num : (5:ℝ) ≠ 0)
      (hopfMix_dirac one_ne_zero m a b c d) (hopfMix_smooth m a b c d)
      (fun _ => hopfMix_zero one_ne_zero m a b c d _) hi).2, hopfMix_integrated, k,
    Real.sign_of_pos (by norm_num : (0:ℝ) < 5), Complex.div_ofNat_re, unitary_origin h]
  ring

/-- A quarter turn of balancePoint about the third spatial axis. -/
def quadraturePoint : Space := ![0, √2 - 1, 0]

theorem quadraturePoint_distinct :
    quadraturePoint ≠ 0 ∧ quadraturePoint ≠ balancePoint := by
  have p : √2 - 1 ≠ 0 := by
    intro e
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  exact ⟨fun e => p (congrFun e 1), fun e => p (congrFun e 1)⟩

theorem quadraturePoint_coordinates (t : ℝ) :
    hopfU (slice t quadraturePoint) = Complex.I * hopfU (slice t balancePoint) ∧
    hopfV (slice t quadraturePoint) = hopfU (slice t balancePoint) := by
  rw [show hopfV (slice t quadraturePoint) = hopfV (slice t balancePoint) by
    apply Complex.ext <;> simp [hopfV, lossDen, slice, balancePoint, quadraturePoint]]
  refine ⟨?_, (balancePoint_coordinates t).1.symm⟩
  apply Complex.ext <;> simp [hopfU, lossDen, slice, balancePoint, quadraturePoint]


private theorem half_product (t : ℝ) :
    star (hopfU (slice t balancePoint)) * hopfU (slice t balancePoint) = (1:ℂ)/2 := by
  rw [← complex_sq_eq, (balancePoint_coordinates t).2.1]
  norm_num

theorem unitary_balance (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ) (m t : ℝ) :
    hopfSpeed (hopfMix m a b c d (slice t balancePoint)) (slice t balancePoint) =
      -(Complex.exp (↑(2*m*t) * Complex.I) * (star a * d + star b * c)).re := by
  rw [unitary_speed h, hopfLinear, hopfLinear, ← (balancePoint_coordinates t).1]
  have k (z : ℂ) (hz : star z * z = 1/2) :
      2 * star (a*z + b*z) * (c*z + d*z) = star a * d + star b * c := by
    simp only [star_add, star_mul']
    linear_combination 2 * (star a + star b) * (c + d) * hz + (unitary_rows h).2.2
  rw [k _ (half_product t)]
  rfl

theorem unitary_quadrature (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ) (m t : ℝ) :
    hopfSpeed (hopfMix m a b c d (slice t quadraturePoint)) (slice t quadraturePoint) =
      -(Complex.exp (↑(2*m*t) * Complex.I) * (Complex.I * (star b * c - star a * d))).re := by
  obtain ⟨p,q⟩ := quadraturePoint_coordinates t
  rw [unitary_speed h, hopfLinear, hopfLinear, p, q]
  have k (z : ℂ) (hz : star z * z = 1/2) :
      2 * star (a*(Complex.I*z) + b*z) * (c*(Complex.I*z) + d*z) =
        Complex.I * (star b * c - star a * d) := by
    simp only [star_add, star_mul',
      show star Complex.I = -Complex.I by rw [Complex.star_def, Complex.conj_I]]
    linear_combination 2 * (star a * (-Complex.I) + star b) * (c * Complex.I + d) * hz +
      (unitary_rows h).2.2 - star a * c * Complex.I_mul_I
  rw [k _ (half_product t)]
  rfl

end Zitter.SelfField
