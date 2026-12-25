/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSwingPair

/-!
# A local estimate with the energy and the mean missing charge separated
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z r : ℝ} {a : Orbital} {V : ℝ → ℝ}

theorem Fits.angle_cost (f : Fits m z V a) (hr : 0 < r) (hg : 0.931 ≤ root z)
    (bd : a.E / m - root z ≤ z ^ 2 * 0.0000285) :
    missing z V r * (2.5 * swing z a.P a.Q r + flow a.P a.Q r) ≤
    1.00005 * z * (missing z V r * density a.P a.Q r) +
    0.00632 / m * ((V r - point z r) * density a.P a.Q r) := by
  have hm := f.mass
  have hz := f.charge
  obtain ⟨q, b⟩ := f.lower _ hr
  obtain ⟨g, v, _⟩ := frame_sign hz (f.pos _ hr) q b
  have p := root_pos hz f.subcritical
  have h := (f.swing_pair hr hg bd).1
  have s : 0 ≤ swing z a.P a.Q r := by unfold swing; positivity
  have j : 2.5 * swing z a.P a.Q r + flow a.P a.Q r ≤
      (1.00005 * z + 0.00632 / (m * r)) * density a.P a.Q r := by
    apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hm hz) hr)
    rw [show m * z * r * ((1.00005 * z + 0.00632 / (m * r)) * density a.P a.Q r) =
      z * (1.00005 * (m * z * r) + 0.00632) * density a.P a.Q r by field_simp]
    have d := density_positive (f.pos _ hr) a.Q
    have x := mul_pos (mul_pos hm hz) hr
    linarith only [h, mul_le_mul_of_nonneg_left (f.turn_angle hr).2.1 x.le,
      mul_le_mul_of_nonneg_right hg (mul_nonneg x.le s), mul_pos hz d, mul_pos x (mul_pos hz d)]
  refine (mul_le_mul_of_nonneg_left j (missing_strength hr (f.bounds _ hr)).1).trans_eq ?_
  unfold missing effective point
  field_simp
  ring

theorem Fits.angle_step (f : Fits m z V a) (hr : 0 < r) (hg : 0.931 ≤ root z)
    (bd : a.E / m - root z ≤ z ^ 2 * 0.0000285) :
    let Δ := a.E / m - root z
    ∃ y, HasDerivAt (fun s => 0.00316 / m * swing z a.P a.Q s - 1.25 * (s * turn z a.P a.Q s)) y r ∧
      turn z a.P a.Q r + deficitFlow z V a.P a.Q r -
        1.00005 * z * (missing z V r * density a.P a.Q r) -
        0.00632 * Δ * density a.P a.Q r -
        6.25 * Δ / (1 - root z) * (balance a.P a.Q r - root z * density a.P a.Q r) ≤ y := by
  have hm := f.mass
  have hz := f.charge
  have hu := f.subcritical
  have e := root_pos hz hu
  have t : 0 ≤ turn z a.P a.Q r := by unfold turn; positivity
  have h := (f.swing_pair hr hg bd).2
  have j := f.angle_cost hr hg bd
  obtain ⟨v, d, k⟩ := f.swing_step hr
  refine ⟨_, (d.const_mul _).sub ((f.radial.turn_deriv hz hu hr).const_mul _), ?_⟩
  have g := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 0.00316 / m)
  rw [show 0.00316 / m * (2 * (V r - point z r - m * (a.E / m - root z)) *
    density a.P a.Q r) = 0.00632 / m * ((V r - point z r) * density a.P a.Q r) -
      0.00632 * (a.E / m - root z) * density a.P a.Q r by field_simp; ring] at g
  rw [show a.E - m * root z = m * (a.E / m - root z) by field_simp,
    show 6.25 * (a.E / m - root z) / (1 - root z) =
      1.25 * (5 * (a.E / m - root z) / (1 - root z)) by ring, deficitFlow]
  unfold missing at *
  linarith only [h, j, g, mul_le_mul_of_nonneg_right hg t]

end Zitter.BoundElectron
