/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LossEquation
import Zitter.ClockSpeed

/-!
# What moves in the prescribed clock?

The complex sector overlap and all four components of the current
are evaluated directly. The density is static. The spatial current
points along a single line at each point and reverses on that line.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

private abbrev β₀ := CorrelationCircle.B
variable {x : Spacetime} {z w : ℂ}

theorem lossSeed_density (z w : ℂ) (x : Spacetime) :
    waveCurrent (lossSeed z w x) 0 =
      (Complex.normSq z + Complex.normSq w) * lossDen x := by
  simp only [waveCurrent, lossSeed, Matrix.cons_val_zero, dotProduct, Fin.sum_univ_four]
  simp only [Fin.isValue, Pi.star_apply, Matrix.cons_val_zero, star_mul', RCLike.star_def,
    star_add, star_one, Complex.conj_I, Complex.conj_ofReal, neg_mul, Matrix.cons_val_one,
    star_sub, Matrix.cons_val, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.one_re,
    Complex.neg_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im,
    mul_zero, sub_self, neg_zero, add_zero, mul_one, Complex.conj_im, Complex.add_im,
    Complex.one_im, Complex.neg_im, Complex.mul_im, one_mul, zero_add, mul_neg, neg_neg,
    Complex.sub_re, zero_sub, Complex.sub_im, sub_zero, Complex.normSq_apply, lossDen]
  ring

theorem lossSeed_overlap (z w : ℂ) (x : Spacetime) :
    sectorOverlap (lossSeed z w x) = star z * w * (lossDen x : ℂ) := by
  apply Complex.ext <;>
    simp [sectorOverlap, lossSeed, lossDen, sq, Complex.mul_re, Complex.mul_im] <;> ring

set_option maxHeartbeats 1000000 in
-- Compute the three real quartic expressions in the spatial current.
theorem lossSeed_current (z w : ℂ) (x : Spacetime) (i : Fin 3) :
    waveCurrent (lossSeed z w x) i.succ = -2 * (star z * w).re * lossAxis x i.succ := by
  fin_cases i <;>
    simp [waveCurrent, lossSeed, lossAxis, A, standardCoeffs, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Complex.mul_re, Complex.mul_im] <;> ring

private theorem phase_pair (m t : ℝ) (z w : ℂ) :
    star (Complex.exp (↑(-m*t) * Complex.I) * z) * (Complex.exp (↑(m*t) * Complex.I) * w) =
      (star z * w) * Complex.exp (↑(2*m*t) * Complex.I) := by
  have p : (↑(2*m*t) : ℂ) * Complex.I = ↑(m*t) * Complex.I + ↑(m*t) * Complex.I := by
    push_cast
    ring
  rw [p, Complex.exp_add, star_mul, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, neg_mul, Complex.ofReal_neg, neg_mul_neg]
  ring

/-- The density is positive everywhere for any nonzero pair of amplitudes. -/
theorem loss_density (m : ℝ) (z w : ℂ) (x : Spacetime) :
    waveCurrent (lossWave m z w x) 0 = (‖z‖^2 + ‖w‖^2) * (lossDen x)⁻¹ ^ 2 := by
  rw [lossWave, current_smul, Pi.smul_apply, smul_eq_mul, lossSeed_density, lossFactor_sq]
  simp only [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have p := lossDen_pos x
  field_simp

theorem loss_current (m : ℝ) (z w : ℂ) (x : Spacetime) (i : Fin 3) :
    waveCurrent (lossWave m z w x) i.succ = -2 *
      (star z * w * Complex.exp (↑(2*m*x 0) * Complex.I)).re *
      lossAxis x i.succ * (lossDen x)⁻¹ ^ 3 := by
  rw [lossWave, current_smul, Pi.smul_apply, smul_eq_mul, lossSeed_current, phase_pair,
    lossFactor_sq, mul_comm]

theorem loss_overlap (m : ℝ) (z w : ℂ) (x : Spacetime) :
    sectorOverlap (lossWave m z w x) =
      ((lossDen x)⁻¹ ^ 2 : ℝ) • (star z * w * Complex.exp (↑(2*m*x 0) * Complex.I)) := by
  have e (u : Col) (c : ℝ) : sectorOverlap (c • u) = c^2 • sectorOverlap u := by
    simp [sectorOverlap, Complex.real_smul]
    ring
  rw [lossWave, e, lossSeed_overlap, phase_pair, lossFactor_sq, Complex.real_smul,
    Complex.real_smul]
  have p : (lossDen x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lossDen_pos x).ne'
  push_cast
  field_simp

theorem loss_charge (m : ℝ) (z w : ℂ) (t : ℝ) :
    chargeAt (lossWave m z w) t = (‖z‖^2 + ‖w‖^2) * Real.pi ^ 2 := by
  rw [← profile_charge]
  simp only [profile, loss_density, lossDen_slice, integral_const_mul, radial_weight_moments.1]

end Zitter.SelfField
