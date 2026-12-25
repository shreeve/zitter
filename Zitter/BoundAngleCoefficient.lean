/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMagneticCompare

/-!
# A positive coefficient in the relativistic energy comparison
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z t r : ℝ} {V W : ℝ → ℝ} {a b : Orbital}

/-- The small-component bound at the energy-matched charge. -/
theorem Fits.local_balance (f : Fits m z V a) (hr : 0 < r) :
    a.E * density a.P a.Q r ≤ m * balance a.P a.Q r := by
  obtain ⟨hl, w, e⟩ := matched_spec f.energy f.bound
  have h := f.radial
  rw [e] at h
  have t := (h.shell_bounds f.regular f.source f.pos f.mass hl w hr).2.2.1
  rw [e, mul_assoc]
  exact mul_le_mul_of_nonneg_left t f.mass.le

/-- The logarithmic comparison must keep its sign even at arbitrarily short
distances. Use the local kinetic bound when the ratio is small, the Coulomb
bound and the matched comparison otherwise. -/
theorem Fits.angle_bound (f : Fits m z V a) (hr : 0 < r) :
    (a.E - V r) * density a.P a.Q r ≤
      2 * (m * balance a.P a.Q r + flow a.P a.Q r / r) := by
  have p := f.pos r hr
  have q := f.small_pos hr
  have d := density_positive p a.Q
  have hm := f.mass
  rcases le_total (2 * a.Q r) (a.P r) with h|h
  · have u : density a.P a.Q r ≤ 2 * balance a.P a.Q r := by
      unfold density balance
      nlinarith [sq_nonneg (a.Q r)]
    have v : 3 * a.Q r * density a.P a.Q r ≤ 2 * flow a.P a.Q r * a.P r := by
      unfold flow
      rw [show 2 * (2 * a.P r * a.Q r) * a.P r = 4 * a.P r ^ 2 * a.Q r by ring,
        mul_right_comm 3]
      exact mul_le_mul_of_nonneg_right (by unfold density; nlinarith) q.le
    have j : (a.E - m - V r) * density a.P a.Q r ≤ 2 * (flow a.P a.Q r / r) := by
      rw [← mul_div_assoc, le_div_iff₀ hr]
      apply le_of_mul_le_mul_right _ p
      linarith only [v, mul_le_mul_of_nonneg_right (f.kinetic hr) d.le]
    linarith only [j, mul_le_mul_of_nonneg_left u hm.le]
  have e := f.local_balance hr
  have l : 0 ≤ m * balance a.P a.Q r := (mul_pos f.energy d).le.trans e
  have j : -V r * density a.P a.Q r ≤ 2 * (flow a.P a.Q r / r) := by
    rw [← mul_div_assoc, le_div_iff₀ hr]
    have k := (div_le_iff₀ hr).mp (f.bounds _ hr).1
    have v : density a.P a.Q r ≤ 2 * flow a.P a.Q r := by
      unfold density flow
      nlinarith [(f.components r hr).2]
    linarith only [v, mul_le_mul_of_nonneg_right
      (show -V r * r ≤ 1 by linarith [f.subcritical]) d.le]
  linarith only [j, e, l]

def angleCoefficient (m : ℝ) (V W : ℝ → ℝ) (a b : Orbital) (r : ℝ) :=
  2 * (m * balance b.P b.Q r + flow b.P b.Q r / r) +
    (a.E - V r - (b.E - W r)) * density b.P b.Q r

theorem Fits.angle_pos (f : Fits m z V a) (g : Fits m t W b) (hr : 0 < r) :
    0 < angleCoefficient m V W a b r := by
  have v := sub_pos.mpr (lt_of_le_of_lt (f.bounds _ hr).2 f.energy)
  unfold angleCoefficient
  linarith only [g.angle_bound hr, mul_pos v (density_positive (g.pos _ hr) b.Q)]

end Zitter.BoundElectron
