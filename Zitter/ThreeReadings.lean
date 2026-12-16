/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.UnitarySpeed

/-!
# Correlation of three local readings

The complex amplitudes form a null vector with squared Hermitian
length two. The two real quadratures are consequently orthonormal.
A dot product between times removes the entire unknown unitary.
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

/-- Dot product of the triples of signed current readings. -/
def threeCorrelation (ψ : Spinor) (t r : ℝ) : ℝ :=
  let s := fun t y => hopfSpeed (ψ (slice t y)) (slice t y)
  s t 0 * s r 0 + s t balancePoint * s r balancePoint +
    s t quadraturePoint * s r quadraturePoint

private theorem complex_frame (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    let u := 2 * star b * d
    let v := star a * d + star b * c
    let w := Complex.I * (star b * c - star a * d)
    u ^ 2 + v ^ 2 + w ^ 2 = 0 ∧ star u * u + star v * v + star w * w = 2 := by
  obtain ⟨p,q,k⟩ := unitary_rows h
  obtain ⟨_,l,_⟩ := unitary_columns.mp h
  constructor
  · linear_combination 4 * star b * d * k + (star b * c - star a * d)^2 * Complex.I_mul_I
  simp only [star_add, star_mul', star_sub, star_star, star_ofNat,
    show star Complex.I = -Complex.I by rw [Complex.star_def, Complex.conj_I]]
  linear_combination 2 * star d * d * p + 2 * star b * b * q + 2 * l -
    (b * star c - a * star d) * (star b * c - star a * d) * Complex.I_mul_I

private theorem re_pair (p q u : ℂ) :
    2 * (p*u).re * (q*u).re = (p*q*u ^ 2 + p*star q*(star u * u)).re := by
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  ring

private theorem frame_inner (p q u v w : ℂ)
    (k : u ^ 2 + v ^ 2 + w ^ 2 = 0) (l : star u * u + star v * v + star w * w = 2) :
    -(p*u).re * -(q*u).re + -(p*v).re * -(q*v).re + -(p*w).re * -(q*w).re =
      (p*star q).re := by
  have e : (p*q*u ^ 2 + p*star q*(star u * u)) + (p*q*v ^ 2 + p*star q*(star v * v)) +
      (p*q*w ^ 2 + p*star q*(star w * w)) = p*star q + p*star q := by
    linear_combination p*q*k + p*star q*l
  have b := congrArg Complex.re e
  rw [Complex.add_re, Complex.add_re, Complex.add_re (p*star q) (p*star q),
    ← re_pair, ← re_pair, ← re_pair] at b
  linear_combination b/2

theorem unitary_correlation (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ) (m t r : ℝ) :
    threeCorrelation (hopfMix m a b c d) t r = cos (2*m*(t-r)) := by
  simp only [threeCorrelation, unitary_origin h, unitary_balance h, unitary_quadrature h]
  rw [frame_inner _ _ _ _ _ (complex_frame h).1 (complex_frame h).2,
    Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, ← Complex.exp_add, ← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  ring

theorem unitary_readings_length (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ) (m t : ℝ) :
    threeCorrelation (hopfMix m a b c d) t t = 1 := by
  rw [unitary_correlation h, sub_self, mul_zero, cos_zero]

theorem no_readings (t r : ℝ) : threeCorrelation 0 t r = 0 := by
  simp [threeCorrelation, hopfSpeed, waveCurrent]

end Zitter.SelfField
