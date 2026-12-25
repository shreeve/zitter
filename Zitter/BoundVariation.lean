/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundLaw

/-!
# An error bound uniform over all three-dimensional detectors
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open CorrelationCircle

theorem centered_region {X : Type*} [MeasurableSpace X] {μ : Measure X} {D : X → ℝ}
    (i : Integrable D μ) (z : (∫ x, D x ∂μ) = 0) {s : Set X} (hs : MeasurableSet s) :
    2 * |∫ x in s, D x ∂μ| ≤ ∫ x, |D x| ∂μ := by
  have e : (∫ x in sᶜ, D x ∂μ) = -(∫ x in s, D x ∂μ) :=
    eq_neg_of_add_eq_zero_right ((integral_add_compl hs i).trans z)
  have j : |∫ x in sᶜ, D x ∂μ| ≤ ∫ x in sᶜ, |D x| ∂μ := abs_integral_le_integral_abs
  rw [e, abs_neg] at j
  rw [← integral_add_compl hs i.abs, two_mul]
  exact add_le_add abs_integral_le_integral_abs j

variable {P Q U W : ℝ → ℝ}

theorem chance_difference (l : Localized P Q) (j : Localized U W)
    (n : 0 < weight P Q) (m : 0 < weight U W) (s : Set Position) :
    let c := weight P Q / weight U W
    let D := fun x : Position => radialNorm P Q ‖x‖ - c * radialNorm U W ‖x‖
    Integrable D ∧ (∫ x, D x) = 0 ∧
    (chance (spinor P Q spinUp) s - chance (spinor U W spinUp) s) =
      (∫ x in s, D x) / (4 * π * weight P Q) := by
  have a := l.probability_int.1
  have b := j.probability_int.1
  have v := (probability_eq P Q).1
  have w := (probability_eq U W).1
  unfold probability at v w
  simp_rw [fun x => (norms_3d P Q x).1] at a v
  simp_rw [fun x => (norms_3d U W x).1] at b w
  let c := weight P Q / weight U W
  refine ⟨a.sub (b.const_mul c), ?_, ?_⟩
  · dsimp only
    rw [integral_sub a (b.const_mul c), integral_const_mul, v, w]
    unfold c
    field_simp
    ring
  · dsimp only
    rw [integral_sub a.integrableOn ((b.const_mul c).integrableOn), integral_const_mul,
      chance, chance, (probability_eq P Q).1, (probability_eq U W).1]
    simp_rw [fun x => (norms_3d P Q x).1, fun x => (norms_3d U W x).1]
    unfold c
    field_simp

theorem chance_from_radial (l : Localized P Q) (j : Localized U W)
    (n : 0 < weight P Q) (m : 0 < weight U W) {s : Set Position} (hs : MeasurableSet s) :
    let c := weight P Q / weight U W
    2 * weight P Q * |chance (spinor P Q spinUp) s - chance (spinor U W spinUp) s| ≤
      ∫ r in Ioi (0 : ℝ), |density P Q r - c * density U W r| := by
  let c := weight P Q / weight U W
  obtain ⟨i, z, eq⟩ := chance_difference l j n m s
  have t := centered_region i z hs
  have e : (∫ x : Position, |radialNorm P Q ‖x‖ - c * radialNorm U W ‖x‖|) =
      4 * π * ∫ r in Ioi (0 : ℝ), |density P Q r - c * density U W r| := by
    rw [volume_radial (fun r => |radialNorm P Q r - c * radialNorm U W r|)]
    refine congrArg (4 * π * ·) (setIntegral_congr_fun measurableSet_Ioi ?_)
    intro r hr
    change r ^ 2 * |_ - _| = |density P Q r - c * density U W r|
    rw [← abs_of_nonneg (sq_nonneg r), ← abs_mul, mul_sub, mul_left_comm _ c,
      radialNorm_scale _ _ hr, radialNorm_scale _ _ hr]
  rw [e] at t
  rw [eq, abs_div, abs_of_pos (by positivity : 0 < 4 * π * weight P Q)]
  change _ ≤ ∫ r in Ioi (0 : ℝ), |density P Q r - c * density U W r|
  have k (x : ℝ) : 4 * π * (2 * weight P Q * (x / (4 * π * weight P Q))) = 2 * x := by
    field_simp
  apply le_of_mul_le_mul_left _ (show 0 < 4 * π by positivity)
  rw [k]
  exact t

end Zitter.BoundElectron
