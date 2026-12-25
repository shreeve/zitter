/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTrade

/-!
# Integrating the finite-size estimate without assuming a nuclear surface
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {z m E L r : ℝ} {V P Q : ℝ → ℝ}

def missing (z : ℝ) (V : ℝ → ℝ) (r : ℝ) := z - effective V r

def missed (z : ℝ) (V P Q : ℝ → ℝ) :=
  (∫ r in Ioi (0 : ℝ), missing z V r * density P Q r) / weight P Q

theorem Radial.missed_int {W : ℝ → ℝ} (h : Radial m E W P Q) (l : Localized P Q)
    (v : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (c : ConcaveOn ℝ (Ioi 0) (effective V)) :
    IntegrableOn (fun r => missing z V r * density P Q r) (Ioi 0) := by
  have j : ContinuousOn (fun r => missing z V r * density P Q r) (Ioi 0) :=
    (continuousOn_const.sub (c.continuousOn isOpen_Ioi)).mul
      (fun _ hr => (h.density_cont hr).continuousWithinAt)
  apply Integrable.mono' (l.norm.integrable.const_mul z)
    (j.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  obtain ⟨a, b⟩ := missing_strength hr (v r hr)
  have y : 0 ≤ density P Q r := by unfold density; positivity
  rw [missing, Real.norm_of_nonneg (mul_nonneg a y)]
  exact mul_le_mul_of_nonneg_right b y

theorem Radial.turn_average (h : Radial m E V P Q) (d : Regular P Q) (l : Localized P Q)
    (hz : 0 < z) (hu : z < 1) :
    IntegrableOn (turn z P Q) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), turn z P Q r) =
      (1 - root z * betaMean P Q - z * meanSpeed P Q) * weight P Q := by
  have j := (h.balance_int l).integrable.const_mul (root z)
  have k := (h.flow_int l).integrable.const_mul z
  have i : IntegrableOn (fun r => density P Q r - root z * balance P Q r) (Ioi 0) :=
    l.norm.integrable.sub j
  rw [funext (turn_form hz hu P Q)]
  refine ⟨i.integrable.sub k, ?_⟩
  rw [integral_sub i k, integral_sub l.norm j, integral_const_mul, integral_const_mul,
    ← weight, ← h.mean_balance d l, meanSpeed]
  have := h.weight_pos d l
  field_simp

theorem Localized.turn_tail (l : Localized P Q) (hz : 0 < z) (hu : z < 1) :
    Tendsto (fun s => s * turn z P Q s) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using l.tail.const_mul 3) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have := root_pos hz hu
    unfold turn
    positivity
  · filter_upwards [eventually_gt_atTop 0] with r hr
    rw [turn_form hz hu]
    have a := (abs_le.mp (balance_abs P Q r)).1
    have b := (abs_le.mp (flow_abs P Q r)).1
    have n : 0 ≤ density P Q r := by unfold density; positivity
    linarith only [mul_le_mul_of_nonneg_left a (mul_pos hr (root_pos hz hu)).le,
      mul_le_mul_of_nonneg_left b (mul_pos hr hz).le,
      mul_le_mul_of_nonneg_right (root_lt_one hz hu).le (mul_nonneg hr.le n),
      mul_le_mul_of_nonneg_right hu.le (mul_nonneg hr.le n)]

/-- A bound on the total defect appearing in the reduced g factor.
The missing charge will itself be bounded using only the point wave. -/
theorem Radial.average_control (h : Radial m E V P Q)
    (d : Regular P Q) (l : Localized P Q) (v : Source V) (p : ∀ r, 0 < r → 0 < P r)
    (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (he : m * root z ≤ E) (hE : E < m)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (c : ConcaveOn ℝ (Ioi 0) (effective V)) (hl : 0 < L) :
    (2 * root z - 1 - 2 * L) *
      (1 - root z * betaMean P Q - z * meanSpeed P Q + meanDeficit z V P Q) ≤
    2 * z * missed z V P Q + 4 * (1 + 1 / L) * (E / m - root z) / (1 - root z) *
      (betaMean P Q - root z) := by
  let A := 4 * (1 + 1 / L) * (E / m - root z) / (1 - root z)
  let C := 2 * root z - 1 - 2 * L
  let B := fun r => 2 * z * (missing z V r * density P Q r) +
    A * (balance P Q r - root z * density P Q r) - C * (turn z P Q r + deficitFlow z V P Q r)
  have i := (h.missed_int l w c).integrable.const_mul (2 * z)
  have k := l.norm.integrable.const_mul (root z)
  have j : IntegrableOn (fun r => balance P Q r - root z * density P Q r) (Ioi 0) :=
    (h.balance_int l).integrable.sub k
  have jk := j.integrable.const_mul A
  have a : IntegrableOn (fun r => 2 * z * (missing z V r * density P Q r) +
      A * (balance P Q r - root z * density P Q r)) (Ioi 0) := i.add jk
  have t := h.turn_average d l hz hu
  have e := h.deficit_int l w c
  have g : IntegrableOn (fun r => C * (turn z P Q r + deficitFlow z V P Q r)) (Ioi 0) :=
    (t.1.integrable.add e).const_mul C
  have h0 : (0 : ℝ) * turn z P Q 0 = 0 := zero_mul _
  have o : 0 ≤ ∫ r in Ioi (0 : ℝ), B r := by
    refine split_ray (H := fun r => r * turn z P Q r) one_pos ?_ h0
      (fun r hr => (h.turn_deriv hz hu hr).continuousAt) (l.turn_tail hz hu)
      (a.integrable.sub g) (fun _ hr _ => h.turn_control d v p hm hz hu he hE w hl hr)
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, h0]
    have y := ((d.leftP.const_mul (ratio z)).sub d.leftQ).pow 2
    simpa only [turn, tilt, mul_zero, zero_mul, id_eq] using
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))).mul
        (y.const_mul (1 + root z))
  unfold B at o
  rw [integral_sub a g, integral_add i jk, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_sub (h.balance_int l) k, integral_const_mul,
    integral_add t.1 e, ← weight, ← h.mean_balance d l, t.2] at o
  have n := h.weight_pos d l
  change C * _ ≤ 2 * z * missed z V P Q + A * _
  apply le_of_mul_le_mul_right _ n
  rw [add_mul, mul_assoc (2 * z), missed, div_mul_cancel₀ _ n.ne', mul_assoc C,
    add_mul _ (meanDeficit _ _ _ _), meanDeficit, div_mul_cancel₀ _ n.ne']
  linarith only [o]

end Zitter.BoundElectron
