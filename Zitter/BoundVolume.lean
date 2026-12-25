/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCartesian

/-!
# Exact three-dimensional angular integration by spatial symmetry
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

/-- Radial Jacobian in Cartesian Lebesgue measure. -/
theorem volume_radial (w : ℝ → ℝ) :
    (∫ x : Position, w ‖x‖) = 4 * π * ∫ r in Ioi (0 : ℝ), r ^ 2 * w r := by
  rw [integral_fun_norm_addHaar volume w, show Module.finrank ℝ Position = 3 by simp [Position],
    Measure.real, EuclideanSpace.volume_ball_fin_three]
  norm_num [ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  ring

theorem volume_int {w : ℝ → ℝ} (h : IntegrableOn (fun r => r ^ 2 * w r) (Ioi 0)) :
    Integrable (fun x : Position => w ‖x‖) := by
  rw [integrable_fun_norm_addHaar volume (f := w)]
  simpa [Position] using h

/-- Each entry of the second spatial moment with a radial weight. -/
def entry (w : ℝ → ℝ) (i j : Fin 3) (x : Position) : ℝ := x i * x j * w ‖x‖

variable {w : ℝ → ℝ}

theorem entry_int (h : IntegrableOn (fun r => r ^ 4 * w r) (Ioi 0))
    (i j : Fin 3) : Integrable (entry w i j) := by
  have t : Integrable (fun x : Position => ‖x‖ ^ 2 * w ‖x‖) := by
    apply volume_int (w := fun r => r ^ 2 * w r)
    exact h.congr_fun (fun _ _ => by ring) measurableSet_Ioi
  have hle (x : Position) : |x i * x j| ≤ ‖x‖ ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul (by simpa using PiLp.norm_apply_le x i)
      (by simpa using PiLp.norm_apply_le x j) (abs_nonneg _) (norm_nonneg _)
  have eq : entry w i j =
      fun x : Position => (x i * x j / ‖x‖ ^ 2) * (‖x‖ ^ 2 * w ‖x‖) := by
    funext x
    by_cases hx : x = 0
    · simp [hx, entry]
    · unfold entry
      field_simp
  have m : Measurable (fun x : Position => x i * x j / ‖x‖ ^ 2) := by fun_prop
  have a : AEStronglyMeasurable (entry w i j) := by
    rw [eq]
    exact m.aestronglyMeasurable.mul t.aestronglyMeasurable
  apply t.mono a
  filter_upwards with x
  simp only [entry, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]
  exact mul_le_mul_of_nonneg_right (by simpa only [abs_mul] using hle x) (abs_nonneg _)

theorem iso_integral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : Position ≃ₗᵢ[ℝ] Position) (w : Position → F) :
    (∫ x, w (T x)) = ∫ x, w x :=
  T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding w

theorem equal_diagonals (w : ℝ → ℝ) (i j : Fin 3) :
    (∫ x, entry w i i x) = ∫ x, entry w j j x := by
  let T := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  rw [← iso_integral T (entry w j j)]
  have e (x : Position) : T x j = x i := by
    change x ((Equiv.swap i j).symm j) = _
    simp
  simp_rw [entry, e, T.norm_map]

open scoped InnerProductSpace

theorem mixed_zero (w : ℝ → ℝ) {i j : Fin 3} (hne : i ≠ j) :
    (∫ x, entry w i j x) = 0 := by
  let T := (ℝ ∙ axis i).reflection
  have h : ‖axis i‖ ^ 2 = 1 := by
    simp [EuclideanSpace.real_norm_sq_eq, axis_coord]
  have ht (x : Position) (k : Fin 3) :
      T x k = 2 * (x i * axis i k) - x k := by
    rw [show T = (ℝ ∙ axis i).reflection from rfl, Submodule.reflection_singleton_apply]
    have e : inner ℝ (axis i) x = x i := by simp [axis, EuclideanSpace.inner_single_left]
    simp [h, e, two_smul, PiLp.sub_apply, PiLp.add_apply]
    ring
  have ep : (fun x => entry w i j (T x)) = fun x => -entry w i j x := by
    funext x
    rw [entry, entry, T.norm_map, ht, ht, axis_coord, axis_coord]
    rw [ite_eq_left rfl, ite_eq_right hne.symm]
    ring
  have e := iso_integral T (entry w i j)
  rw [ep, integral_neg] at e
  linarith

theorem diagonal_average (h : IntegrableOn (fun r => r ^ 4 * w r) (Ioi 0))
    (i : Fin 3) :
    (∫ x, entry w i i x) = 4 * π / 3 * ∫ r in Ioi (0 : ℝ), r ^ 4 * w r := by
  have e (x : Position) : ‖x‖ ^ 2 * w ‖x‖ =
      entry w 0 0 x + entry w 1 1 x + entry w 2 2 x := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    unfold entry
    ring
  have t := volume_radial (fun r => r ^ 2 * w r)
  simp_rw [e, show ∀ r : ℝ, r ^ 2 * (r ^ 2 * w r) = r ^ 4 * w r from fun r => by ring] at t
  have h01 : Integrable (fun x => entry w 0 0 x + entry w 1 1 x) :=
    (entry_int h 0 0).add (entry_int h 1 1)
  rw [integral_add h01 (entry_int h 2 2),
    integral_add (entry_int h 0 0) (entry_int h 1 1), equal_diagonals w 0 i,
    equal_diagonals w 1 i, equal_diagonals w 2 i] at t
  linarith

end Zitter.BoundElectron
