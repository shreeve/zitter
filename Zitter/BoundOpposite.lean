/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundLoss

/-!
# A lower estimate for the residual by completing a second square
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z E r e : ℝ} {V P Q : ℝ → ℝ}

theorem energy_chord (hz : 0 < z) (hu : z < 1) (he : 0 < e) (ht : e < 1) :
    (1 - root z * e) - z * root e ≤ (e - root z) ^ 2 / (1 - root z) := by
  have a := root_pos hz hu
  have b := root_pos he ht
  have g := sub_pos.mpr (root_lt_one hz hu)
  have l : 1 - root z ≤ 1 - root z * e + z * root e := by
    nlinarith [mul_pos hz b]
  have n := g.trans_le l
  have t : (1 - root z * e - z * root e) * (1 - root z * e + z * root e) =
      (e - root z) ^ 2 := by
    linear_combination (e ^ 2 - 1) * root_sq hz hu - z ^ 2 * root_sq he ht
  rw [← t]
  exact le_div_iff₀ g |>.mpr (mul_le_mul_of_nonneg_left l
    (nonneg_of_mul_nonneg_left (by rw [t]; positivity) n))

theorem turn_lower (hz : 0 < z) (hu : z < 1) (he : 0 < e) (ht : e < 1)
    (j : 0 ≤ flow P Q r) :
    -((e - root z) ^ 2 / (1 - root z)) * flow P Q r ≤
      z * turn z P Q r - (e - root z) * swing z P Q r := by
  have q := current_square_defect P Q r (root_pos he ht) (root_lt_one he ht)
  rw [root_involution he ht] at q
  have k : 0 ≤ density P Q r - e * balance P Q r - root e * flow P Q r := by
    rw [q]
    positivity
  rw [turn_form hz hu, swing_form hz hu]
  linarith only [mul_le_mul_of_nonneg_right (energy_chord hz hu he ht) j,
    mul_nonneg hz.le k, congrArg (· * flow P Q r) (root_sq hz hu)]

theorem charge_lower (hz : 0 < z) (hu : z < 1) (p : 0 < P r)
    (q : 0 ≤ Q r) (b : Q r ≤ ratio z * P r) :
    (2 * root z - 1) * z * density P Q r ≤
      2 * swing z P Q r + (2 * root z - 1) * flow P Q r := by
  have u := component_bounds hz hu p q b
  have k : flow P Q r ≤ z * density P Q r := u.2.1
  rw [swing_form hz hu]
  linarith only [mul_le_mul_of_nonneg_left u.2.2.1 hz.le, k]

theorem Radial.turn_opposite (h : Radial m E V P Q)
    (d : Regular P Q) (v : Source V) (p : ∀ r, 0 < r → 0 < P r)
    (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (he : m * root z ≤ E) (hE : E < m)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0) (hr : 0 < r) :
    let K := (E / m - root z) ^ 2 / (1 - root z)
    ∃ y, HasDerivAt (fun s => s * turn z P Q s) y r ∧
      (2 * root z - 1) * z * (missing z V r * density P Q r) -
      (2 * root z - 1) * (turn z P Q r + deficitFlow z V P Q r) -
      4 * m * K * moment P Q r ≤ y := by
  obtain ⟨q, b⟩ := h.compare_ratio d v p hm hz hu he hE hr
  have a := charge_lower hz hu (p r hr) q b
  have t := turn_lower hz hu (div_pos ((mul_pos hm (root_pos hz hu)).trans_le he) hm)
    ((div_lt_one hm).mpr hE) (show 0 ≤ flow P Q r from (component_bounds hz hu (p r hr) q b).1)
  refine ⟨_, h.turn_deriv hz hu hr, ?_⟩
  dsimp only [missing, deficitFlow]
  rw [show E - m * root z = m * (E / m - root z) by field_simp,
    show moment P Q r = r * flow P Q r / 2 by unfold moment flow; ring]
  linarith only [mul_le_mul_of_nonneg_left t (mul_pos hm hr).le,
    mul_le_mul_of_nonneg_left a (missing_strength hr (w r hr)).1]

end Zitter.BoundElectron
