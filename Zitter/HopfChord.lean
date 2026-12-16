/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfCircle

/-!
# Straight displacement versus signed arclength

The separation is Euclidean in the spatial coordinates. For
nonzero signed travel the chord on a circular line is strictly
shorter. A straight line attains the arclength bound.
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

variable {σ γ : ℝ → Spacetime} {s : ℝ}

/-- Euclidean separation ignoring the time coordinates. -/
def spatialSeparation (x y : Spacetime) : ℝ :=
  radius3 (fun i => y i.succ - x i.succ)

/-- Chord on the field line through x for signed arclength s.
The separate branch at zero curvature is the straight line. -/
def hopfChord (x : Spacetime) (s : ℝ) : ℝ :=
  let κ := ‖hopfU x‖
  if hopfU x = 0 then |s| else 2 * |sin (κ*s/2)| / κ

theorem spatialSeparation_nonneg (x w : Spacetime) : 0 ≤ spatialSeparation x w :=
  norm_nonneg _

theorem spatialSeparation_time (x w : Spacetime) (s : ℝ) :
    spatialSeparation x (w + s • basis 0) = spatialSeparation x w := by
  simp [spatialSeparation, basis]

theorem spatialSeparation_axis (x : Spacetime) (s : ℝ) :
    spatialSeparation x (x + s • basis 3) = |s| := by
  apply (sq_eq_sq₀ (spatialSeparation_nonneg _ _) (abs_nonneg _)).mp
  rw [spatialSeparation, radius3_sq, Fin.sum_univ_three, sq_abs]
  simp only [Fin.reduceSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  norm_num [basis]

theorem hopfChord_examples :
    spatialSeparation 0 (basis 0) = 0 ∧ spatialSeparation 0 (basis 3) = 1 ∧
    hopfChord 0 π = π ∧ hopfChord (basis 1) π = 2 ∧ hopfChord (basis 1) (2*π) = 0 := by
  have a := spatialSeparation_time 0 0 1
  have b := spatialSeparation_axis 0 1
  simp only [one_smul, zero_add, abs_one] at a b
  rw [a,b]
  norm_num [spatialSeparation, radius3_zero_iff, hopfChord, hopf_coordinate_examples.1,
    hopf_coordinate_examples.2.2.1, abs_of_pos pi_pos]
  rfl

theorem hopfChord_strict (hx : hopfU x ≠ 0) (hs : s ≠ 0) :
    hopfChord x s < |s| := by
  have p := norm_pos_iff.mpr hx
  have a := abs_sin_lt_abs (div_ne_zero (mul_ne_zero p.ne' hs) (by norm_num : (2:ℝ) ≠ 0))
  rw [abs_div, abs_mul, abs_of_pos p, abs_of_pos (by norm_num : (0:ℝ) < 2)] at a
  simp only [hopfChord, ite_eq_right hx]
  rw [div_lt_iff₀ p]
  linarith

theorem hopfChord_le (x : Spacetime) (s : ℝ) : hopfChord x s ≤ |s| := by
  by_cases hx : hopfU x = 0
  · simp [hopfChord, hx]
  by_cases hs : s = 0
  · simp [hopfChord, hs]
  exact (hopfChord_strict hx hs).le

private theorem chord_sq (k r : ℝ) (h : 0 < k) :
    (sin r/k)^2 + ((1-cos r)/k^2)^2 * k^2 = (2 * |sin (r/2)| / k) ^ 2 := by
  rw [div_pow (2 * |sin (r/2)|), mul_pow, sq_abs, sin_sq_eq_half_sub (r/2),
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  field_simp
  linear_combination sin_sq_add_cos_sq r

theorem hopfArc_chord (h : ∀ r, HasDerivAt σ (hopfUnit (σ r)) r)
    (s : ℝ) : spatialSeparation (σ 0) (σ s) = hopfChord (σ 0) s := by
  by_cases hx : hopfU (σ 0) = 0
  · rw [hopfArc_straight h hx s, spatialSeparation_axis]
    simp [hopfChord, hx]
  have p := norm_pos_iff.mpr hx
  simp only [hopfChord, ite_eq_right hx]
  apply (sq_eq_sq₀ (spatialSeparation_nonneg _ _) (by positivity)).mp
  rw [spatialSeparation, radius3_sq]
  simp only [hopfArc_circle h hx, hopfBend_unit]
  exact chord_sq _ _ p

end Zitter.SelfField
