/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LocalProbe

/-!
# Complex mixing of the two spatial patterns

A unitary choice of coefficient rows is precisely what preserves
the round profile on the full sphere. The row identities control
the overlap and the column identities give the density.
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

theorem unitary_rows (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    star a * a + star b * b = 1 ∧ star c * c + star d * d = 1 ∧
      star a * c + star b * d = 0 := by
  have k := Matrix.mem_unitaryGroup_iff.mp h
  have e (i j : Fin 2) := congrArg (fun p : Matrix (Fin 2) (Fin 2) ℂ => p i j) k
  exact ⟨by rw [mul_comm, mul_comm (star b)]
            simpa [Matrix.mul_apply, Fin.sum_univ_two] using e 0 0,
    by rw [mul_comm, mul_comm (star d)]
       simpa [Matrix.mul_apply, Fin.sum_univ_two] using e 1 1,
    by rw [mul_comm, mul_comm (star b)]
       simpa [Matrix.mul_apply, Fin.sum_univ_two] using e 1 0⟩

theorem unitary_columns :
    !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ ↔
    star a * a + star c * c = 1 ∧ star b * b + star d * d = 1 ∧
      star a * b + star c * d = 0 := by
  rw [Matrix.mem_unitaryGroup_iff, mul_eq_one_comm]
  constructor
  · intro h
    have e (i j : Fin 2) := congrArg (fun p : Matrix (Fin 2) (Fin 2) ℂ => p i j) h
    exact ⟨by simpa [Matrix.mul_apply, Fin.sum_univ_two] using e 0 0,
      by simpa [Matrix.mul_apply, Fin.sum_univ_two] using e 1 1,
      by simpa [Matrix.mul_apply, Fin.sum_univ_two] using e 0 1⟩
  rintro ⟨p,q,r⟩
  have s : star b * a + star d * c = 0 := by
    simpa only [star_add, star_mul, star_star, star_zero] using congrArg star r
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using p
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using r
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using s
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using q

theorem complex_sq_eq (z : ℂ) : (↑(‖z‖ ^ 2) : ℂ) = star z * z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]

theorem unitary_preserves_pair (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ) (u v : ℂ) :
    ‖a*u + b*v‖ ^ 2 + ‖c*u + d*v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  obtain ⟨p,q,r⟩ := unitary_columns.mp h
  have s : star b * a + star d * c = 0 := by
    simpa only [star_add, star_mul, star_star, star_zero] using congrArg star r
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, complex_sq_eq, star_add, star_mul']
  linear_combination star u * u * p + star v * v * q + star u * v * r + star v * u * s

theorem unitary_rotation (θ : ℝ) :
    !![(cos θ : ℂ), sin θ; -(sin θ : ℂ), cos θ] ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have h := congrArg (fun r : ℝ => (r:ℂ)) (sin_sq_add_cos_sq θ)
  simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] at h
  rw [unitary_columns]
  simp only [Complex.star_def, Complex.conj_ofReal, map_neg]
  exact ⟨by linear_combination h, by linear_combination h, by ring⟩

theorem unitary_density (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (m : ℝ) (x : Spacetime) :
    waveCurrent (hopfMix m a b c d x) 0 = waveCurrent (lossClock m x) 0 := by
  rw [hopfMix_density, hopfLinear, hopfLinear, unitary_preserves_pair h, hopf_coordinates,
    one_mul]

theorem unitary_charge (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ) (m t : ℝ) :
    chargeAt (hopfMix m a b c d) t = 1 := by
  simpa only [chargeAt, unitary_density h] using lossClock_charge m t

end Zitter.SelfField
