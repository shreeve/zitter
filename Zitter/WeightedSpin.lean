/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AxialMoment

/-!
# The spin term in a Gordon test against an averaged direction

Let n be the unit separation vector of two points. The curl of e₃ × n is
(e₃ + n₃ n)/r. Its contraction with the β-weighted spin has a negative
contribution from the lower spin-up component. We control all other
components by two probabilities.
-/

noncomputable section
namespace Zitter.SelfField
open CorrelationCircle MeasureTheory
open scoped RealInnerProductSpace

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Column := Fin 4 → ℂ

/-- The spatial expectation of βΣ. -/
def betaSpin (u : Column) : Space :=
  let z := star (u 0) * u 1 - star (u 2) * u 3
  WithLp.toLp 2 ![2*z.re, 2*z.im, ‖u 0‖^2 - ‖u 1‖^2 - ‖u 2‖^2 + ‖u 3‖^2]

/-- Probability in the upper two components of a unit column. -/
def upperWeight (u : Column) : ℝ := ‖u 0‖^2 + ‖u 1‖^2

/-- Probability in the two spin-down components of a unit column. -/
def downWeight (u : Column) : ℝ := ‖u 1‖^2 + ‖u 3‖^2

theorem component_weights (u : Column) :
    2 * upperWeight u = waveCurrent u 0 + scalarDensity u ∧
    2 * downWeight u = waveCurrent u 0 - (star u ⬝ᵥ sigmaZ u).re := by
  simp [upperWeight, downWeight, waveCurrent, scalarDensity, CorrelationCircle.B,
    standardCoeffs, sigmaZ, dotProduct, Fin.sum_univ_four, Complex.mul_re,
    Complex.sq_norm, Complex.normSq_apply]
  constructor <;> ring

set_option maxHeartbeats 1000000 in
-- A fourth-degree identity in the eight real components.
/-- The norm deficit is four times the squared overlap of the upper and
lower two-spinors. -/
theorem betaSpin_square (u : Column) :
    ‖betaSpin u‖^2 + 4 * ‖star (u 0)*u 2 + star (u 1)*u 3‖^2 = waveCurrent u 0 ^ 2 := by
  simp [betaSpin, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm,
    Complex.normSq_apply, waveCurrent, dotProduct, Fin.sum_univ_four, Complex.mul_re,
    Complex.mul_im]
  ring

/-- A pointwise estimate that retains half of the directional electric
integral. Both probability weights on the right vanish for a pure lower spin-up column. -/
theorem weighted_spin {u : Column} {n : Space} (hu : waveCurrent u 0 = 1) (hn : ‖n‖ ≤ 1) :
    betaSpin u 2 + n 2 * ⟪n, betaSpin u⟫ ≤
      -1 - (n 2)^2/2 + 4*(upperWeight u + downWeight u) := by
  let e : Space := EuclideanSpace.single 2 1
  have inner (v : Space) : ⟪e, v⟫ = v 2 := by
    simp [e, EuclideanSpace.inner_single_left]
  have norm : ‖e‖ = 1 := by simp [e]
  have st : ‖betaSpin u‖^2 ≤ 1 := by
    have h := betaSpin_square u
    rw [hu] at h
    linarith [sq_nonneg ‖star (u 0)*u 2 + star (u 1)*u 3‖]
  have sz : betaSpin u 2 ≤ -1 + 2*(upperWeight u + downWeight u) := by
    have h : ‖u 0‖^2 + ‖u 1‖^2 + ‖u 2‖^2 + ‖u 3‖^2 = 1 := by
      simpa [waveCurrent, dotProduct, Fin.sum_univ_four, Complex.mul_re,
        Complex.sq_norm, Complex.normSq_apply, sub_eq_add_neg, add_assoc] using hu
    change ‖u 0‖^2 - ‖u 1‖^2 - ‖u 2‖^2 + ‖u 3‖^2 ≤ _
    unfold upperWeight downWeight
    linarith [sq_nonneg ‖u 1‖]
  have h := sq_nonneg ‖n 2 • n - (e + betaSpin u)‖
  rw [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_left, inner_add_right,
    real_inner_comm e n, inner, inner, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm] at h
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) (sq_nonneg (n 2))]

/-- A pure spin-up column in either block gives unit spin and zero
down-spin weight, with opposite signs of the Gordon spin. -/
theorem betaSpin_examples :
    betaSpin spinUp 2 = 1 ∧ betaSpin ![0, 0, 1, 0] 2 = -1 ∧
    downWeight ![0, 0, 1, 0] = 0 ∧ downWeight ![0, 0, 0, 1] = 1 ∧
    upperWeight spinUp = 1 ∧ upperWeight ![0, 0, 1, 0] = 0 := by
  norm_num [betaSpin, upperWeight, downWeight, spinUp]

end Zitter.SelfField
