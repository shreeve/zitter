/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Mathlib

/-!
# A rational certificate for a screened gap

Match the series in inverse powers through order 22 by a
quotient of degree ten by degree eleven in u. Its Riccati residual has a
constant numerator. The proof uses only polynomial identities.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {u : ℝ}

/-- Derivative of the ratio in log squared momentum for inverse coupling w,
screening slope h and threshold factor f. -/
def screenRate (w h f z : ℝ) := (2.25 * f - (w - h) * z * (1 - z)) / w

private def P (u : ℝ) : ℝ :=
  9 / 4 * u ^ 10 + 585 / 4 * u ^ 9 + 230931 / 64 * u ^ 8 + 685503 / 16 * u ^ 7 +
    65171547 / 256 * u ^ 6 + 177368373 / 256 * u ^ 5 + 8383591125 / 16384 * u ^ 4 -
    6874821135 / 8192 * u ^ 3 - 354349247265 / 262144 * u ^ 2 - 208142450685 / 262144 * u -
    1108129167405 / 4194304

private def Qd (u : ℝ) : ℝ :=
  u ^ 11 + 251 / 4 * u ^ 10 + 11655 / 8 * u ^ 9 + 985311 / 64 * u ^ 8 + 4435533 / 64 * u ^ 7 +
    10298421 / 256 * u ^ 6 - 286680303 / 512 * u ^ 5 - 20773136475 / 16384 * u ^ 4 -
    42980706405 / 65536 * u ^ 3 - 64417375035 / 262144 * u ^ 2 - 184360877415 / 524288 * u -
    504766295865 / 4194304

/-- Rational comparison for u ≥ 4.7, with u decreasing at unit speed. -/
def screenCurve (u : ℝ) := P u / Qd u

private theorem den_bound (hu : 4.7 ≤ u) : 1610000000 * u ≤ Qd u := by
  obtain ⟨a, ha, rfl⟩ := exists_nonneg_add_of_le hu
  unfold Qd
  linarith only [ha, pow_nonneg ha 2, pow_nonneg ha 3, pow_nonneg ha 4,
    pow_nonneg ha 5, pow_nonneg ha 6, pow_nonneg ha 7, pow_nonneg ha 8,
    pow_nonneg ha 9, pow_nonneg ha 10, pow_nonneg ha 11]

theorem screen_curve_range (hu : 4.7 ≤ u) :
    screenCurve u ∈ Icc 0 1.1 ∧ (24.7 ≤ u → screenCurve u ≤ 0.101) := by
  have hp : 0 < Qd u := by linarith [den_bound hu]
  unfold screenCurve
  refine ⟨⟨div_nonneg ?_ hp.le, (div_le_iff₀ hp).2 ?_⟩, fun ht => (div_le_iff₀ hp).2 ?_⟩
  · obtain ⟨a, ha, rfl⟩ := exists_nonneg_add_of_le hu
    unfold P
    linarith only [ha, pow_nonneg ha 2, pow_nonneg ha 3, pow_nonneg ha 4,
      pow_nonneg ha 5, pow_nonneg ha 6, pow_nonneg ha 7, pow_nonneg ha 8,
      pow_nonneg ha 9, pow_nonneg ha 10, pow_nonneg ha 11]
  · obtain ⟨a, ha, rfl⟩ := exists_nonneg_add_of_le hu
    unfold P Qd
    linarith only [ha, pow_nonneg ha 2, pow_nonneg ha 3, pow_nonneg ha 4,
      pow_nonneg ha 5, pow_nonneg ha 6, pow_nonneg ha 7, pow_nonneg ha 8,
      pow_nonneg ha 9, pow_nonneg ha 10, pow_nonneg ha 11]
  · obtain ⟨a, ha, rfl⟩ := exists_nonneg_add_of_le ht
    unfold P Qd
    linarith only [ha, pow_nonneg ha 2, pow_nonneg ha 3, pow_nonneg ha 4,
      pow_nonneg ha 5, pow_nonneg ha 6, pow_nonneg ha 7, pow_nonneg ha 8,
      pow_nonneg ha 9, pow_nonneg ha 10, pow_nonneg ha 11]

theorem screen_curve_start (hu : 60 ≤ u) : screenCurve u ≤ 0.05 := by
  have hp : 0 < Qd u := by linarith [den_bound (show 4.7 ≤ u by linarith)]
  unfold screenCurve
  apply (div_le_iff₀ hp).2
  obtain ⟨a, ha, rfl⟩ := exists_nonneg_add_of_le hu
  unfold P Qd
  linarith only [ha, pow_nonneg ha 2, pow_nonneg ha 3, pow_nonneg ha 4,
    pow_nonneg ha 5, pow_nonneg ha 6, pow_nonneg ha 7, pow_nonneg ha 8,
    pow_nonneg ha 9, pow_nonneg ha 10, pow_nonneg ha 11]

theorem screen_curve_crossing :
    1 < screenCurve 4.71348682647 ∧ screenCurve 4.7134868265 < 1 := by
  norm_num [screenCurve, P, Qd]

/-- Exact defect, with no remainder estimate taken on trust. -/
def curveRate (u : ℝ) :=
  screenRate u 1 1 (screenCurve u) +
    (381314864959386235730775 / 70368744177664) / (u * Qd u ^ 2)

set_option maxHeartbeats 1200000 in
-- Clearing the quotient derivative produces two degree-22 polynomials.
private theorem curve_slope (hu : 4.7 ≤ u) :
    HasDerivAt screenCurve (-curveRate u) u := by
  have hp : 0 < Qd u := by linarith [den_bound hu]
  have he := hasDerivAt_id' u
  have p1 := ((he.pow 10).const_mul (9 / 4)).add ((he.pow 9).const_mul (585 / 4))
  have p2 := p1.add ((he.pow 8).const_mul (230931 / 64))
  have p3 := p2.add ((he.pow 7).const_mul (685503 / 16))
  have p4 := p3.add ((he.pow 6).const_mul (65171547 / 256))
  have p5 := p4.add ((he.pow 5).const_mul (177368373 / 256))
  have p6 := p5.add ((he.pow 4).const_mul (8383591125 / 16384))
  have p7 := p6.sub ((he.pow 3).const_mul (6874821135 / 8192))
  have p8 := p7.sub ((he.pow 2).const_mul (354349247265 / 262144))
  have p9 := p8.sub (he.const_mul (208142450685 / 262144))
  have dp := p9.sub_const (1108129167405 / 4194304)
  have ep : HasDerivAt P (
      45 / 2 * u ^ 9 + 5265 / 4 * u ^ 8 + 230931 / 8 * u ^ 7 + 4798521 / 16 * u ^ 6 +
        195514641 / 128 * u ^ 5 + 886841865 / 256 * u ^ 4 + 8383591125 / 4096 * u ^ 3 -
        20624463405 / 8192 * u ^ 2 - 354349247265 / 131072 * u - 208142450685 / 262144) u :=
    dp.congr_deriv (by norm_num; ring)
  have q1 := (he.pow 11).add ((he.pow 10).const_mul (251 / 4))
  have q2 := q1.add ((he.pow 9).const_mul (11655 / 8))
  have q3 := q2.add ((he.pow 8).const_mul (985311 / 64))
  have q4 := q3.add ((he.pow 7).const_mul (4435533 / 64))
  have q5 := q4.add ((he.pow 6).const_mul (10298421 / 256))
  have q6 := q5.sub ((he.pow 5).const_mul (286680303 / 512))
  have q7 := q6.sub ((he.pow 4).const_mul (20773136475 / 16384))
  have q8 := q7.sub ((he.pow 3).const_mul (42980706405 / 65536))
  have q9 := q8.sub ((he.pow 2).const_mul (64417375035 / 262144))
  have q10 := q9.sub (he.const_mul (184360877415 / 524288))
  have dq := q10.sub_const (504766295865 / 4194304)
  have eq : HasDerivAt Qd (
      11 * u ^ 10 + 1255 / 2 * u ^ 9 + 104895 / 8 * u ^ 8 + 985311 / 8 * u ^ 7 +
        31048731 / 64 * u ^ 6 + 30895263 / 128 * u ^ 5 - 1433401515 / 512 * u ^ 4 -
        20773136475 / 4096 * u ^ 3 - 128942119215 / 65536 * u ^ 2 -
        64417375035 / 131072 * u - 184360877415 / 524288) u :=
    dq.congr_deriv (by norm_num; ring)
  refine (ep.fun_div eq hp.ne').congr_deriv ?_
  unfold curveRate screenRate screenCurve
  have h : 0 < u := by linarith
  field_simp
  unfold P Qd
  ring

theorem screen_curve_deriv {u : ℝ → ℝ} {t : ℝ}
    (hu : 4.7 ≤ u t) (ht : HasDerivAt u (-1) t) :
    HasDerivAt (fun x => screenCurve (u x)) (curveRate (u t)) t := by
  exact ((curve_slope hu).comp t ht).congr_deriv (by ring)

/-- Error control at every point of the comparison interval. -/
theorem screen_residual (hu : 4.7 ≤ u) :
    0 ≤ curveRate u - screenRate u 1 1 (screenCurve u) ∧
    (curveRate u - screenRate u 1 1 (screenCurve u)) * u ^ 2 ≤ 4.5 / 10 ^ 10 := by
  have hp : 0 < Qd u := by linarith [den_bound hu]
  have h : 0 < u := by linarith
  rw [curveRate, add_sub_cancel_left]
  refine ⟨by positivity, ?_⟩
  field_simp
  linarith only [pow_le_pow_left₀ (by positivity) (den_bound hu) 2,
    mul_le_mul_of_nonneg_left hu h.le, h]

end Zitter.MassScale
