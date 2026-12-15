/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SampleStability

/-!
# The spatial map behind the three measurements

Give each position its real unit vector under the Hopf map.
This uses the unrotated pair of sphere coordinates. Evaluating the
signed velocity anywhere takes just a dot product with the readings.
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

open scoped RealInnerProductSpace
private abbrev Triple := EuclideanSpace ℝ (Fin 3)

/-- Coordinates on the unit two-sphere, with axis order and signs
chosen so the three spatial probes give the three coordinate axes. -/
def hopfBloch (x : Spacetime) : Triple :=
  let u := hopfU x
  let v := hopfV x
  WithLp.toLp 2 ![‖v‖ ^ 2 - ‖u‖ ^ 2, 2 * (star u * v).re, -2 * (star u * v).im]

theorem hopfBloch_unit (x : Spacetime) : ‖hopfBloch x‖ ^ 2 = 1 := by
  have e (u v : ℂ) : (star u * v).re ^ 2 + (star u * v).im ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow, ← norm_star u, ← norm_mul, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    ring
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  rw [Fin.sum_univ_three]
  let u := hopfU x
  let v := hopfV x
  change (‖v‖^2 - ‖u‖^2) * (‖v‖^2 - ‖u‖^2) + 2 * (star u*v).re * (2 * (star u*v).re) +
    -2 * (star u*v).im * (-2 * (star u*v).im) = 1
  unfold u v
  linear_combination 4 * e (hopfU x) (hopfV x) +
    (‖hopfU x‖ ^ 2 + ‖hopfV x‖ ^ 2 + 1) * hopf_coordinates x

private theorem bloch_coefficients (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ) (u v : ℂ) :
    2 * star (a*u + b*v) * (c*u + d*v) =
      (2 * star b * d) * ↑(‖v‖ ^ 2 - ‖u‖ ^ 2) +
      (star a * d + star b * c) * ↑(2 * (star u * v).re) +
      (Complex.I * (star b * c - star a * d)) * ↑(-2 * (star u * v).im) := by
  have p (z : ℂ) : (↑(2*z.re) : ℂ) = z + star z := by
    apply Complex.ext <;> simp; ring
  have q (z : ℂ) : Complex.I * (↑(-2*z.im) : ℂ) = star z - z := by
    apply Complex.ext <;> simp; ring
  rw [mul_comm Complex.I, mul_assoc (star b * c - star a * d), p, q,
    Complex.ofReal_sub, complex_sq_eq, complex_sq_eq]
  simp only [star_add, star_mul', star_star]
  linear_combination 2 * star u * u * (unitary_rows h).2.2

theorem unitary_velocity_field (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (m : ℝ) (x : Spacetime) :
    hopfSpeed (hopfMix m a b c d x) x = ⟪speedTriple (hopfMix m a b c d) (x 0), hopfBloch x⟫ := by
  rw [unitary_speed h, hopfLinear, hopfLinear, bloch_coefficients h, PiLp.inner_apply]
  have aux (p u v w : ℂ) (X Y Z : ℝ) :
      -(p * (u * X + v * Y + w * Z)).re =
      X * -(p*u).re + Y * -(p*v).re + Z * -(p*w).re := by
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [aux, Fin.sum_univ_three]
  simp only [speedTriple, unitary_origin h, unitary_balance h, unitary_quadrature h]
  rfl

theorem unitary_dipole_bound (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ) (m t : ℝ) :
    |∫ y, dipoleDensity (hopfMix m a b c d) t y| ≤ 1/3 := by
  have p := unitary_readings_length h m t
  simp only [threeCorrelation, ← sq] at p
  rw [← unitary_dipole h] at p
  apply abs_le.mpr
  have e := sq_nonneg (hopfSpeed (hopfMix m a b c d (slice t balancePoint))
    (slice t balancePoint))
  have f := sq_nonneg (hopfSpeed (hopfMix m a b c d (slice t quadraturePoint))
    (slice t quadraturePoint))
  constructor <;> nlinarith


theorem unitary_spatial_current (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (m : ℝ) (x : Spacetime) (i : Fin 3) :
    waveCurrent (hopfMix m a b c d x) i.succ =
      ⟪speedTriple (hopfMix m a b c d) (x 0), hopfBloch x⟫ *
        waveCurrent (lossClock m x) 0 * lossAxis x i.succ / lossDen x := by
  rw [← unitary_velocity_field h, unitary_speed h, unitary_current h, unitary_density h]

theorem hopfBloch_probes (t : ℝ) :
    hopfBloch (slice t 0) = WithLp.toLp 2 ![1,0,0] ∧
    hopfBloch (slice t balancePoint) = WithLp.toLp 2 ![0,1,0] ∧
    hopfBloch (slice t quadraturePoint) = WithLp.toLp 2 ![0,0,1] := by
  obtain ⟨a,b⟩ := origin_coordinates t
  obtain ⟨p,q,_⟩ := balancePoint_coordinates t
  obtain ⟨u,v⟩ := quadraturePoint_coordinates t
  have k : star (hopfU (slice t balancePoint)) * hopfU (slice t balancePoint) = (1:ℂ)/2 := by
    rw [← complex_sq_eq, q]
    norm_num
  refine ⟨by simp [hopfBloch, a, b], ?_, ?_⟩
  · unfold hopfBloch
    rw [← p]
    dsimp only
    rw [k, q]
    norm_num
  unfold hopfBloch
  rw [u, v]
  dsimp only
  rw [star_mul', mul_assoc, k,
    show star Complex.I = -Complex.I by rw [Complex.star_def, Complex.conj_I],
    norm_mul, Complex.norm_I, one_mul, q]
  norm_num

end Zitter.SelfField
