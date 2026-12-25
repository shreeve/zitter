/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTurn

/-!
# A differential bound on the size of the cancellation error
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m E z r L : ℝ} {V P Q : ℝ → ℝ}

/-- On the inner interval keep a small multiple of the square error.
On the outer interval use the decaying endpoint to gain a factor of the
energy shift. The adjustable splitting parameter L is dimensionless. -/
theorem tail_trade {T S Y Δ : ℝ} (hm : 0 < m) (hz : 0 < z) (hu : z < 1)
    (hl : 0 < L) (hr : 0 < r) (nt : 0 ≤ T) (ns : 0 ≤ S) (nd : 0 ≤ Δ)
    (s : (1 - root z) * S ≤ z * Y)
    (t : z * T ≤ Δ * majorant (m * z) r * S) :
    2 * m * z * r * T - 2 * m * Δ * r * S ≤
      2 * L * T + (4 * (1 + 1 / L) * Δ / (1 - root z)) * Y := by
  have g := sub_pos.mpr (root_lt_one hz hu)
  have y := nonneg_of_mul_nonneg_right ((mul_nonneg g.le ns).trans s) hz
  rcases le_total (m * z * r) L with h|h
  · linarith only [mul_le_mul_of_nonneg_right h nt,
      show 0 ≤ m * Δ * r * S by positivity,
      show 0 ≤ 4 * (1 + 1 / L) * Δ / (1 - root z) * Y by positivity]
  have c : m * z * r * (majorant (m * z) r - 1) ≤ 2 * (1 + 1 / L) := by
    rw [show m * z * r * (majorant (m * z) r - 1) = 2 * (1 + 1 / (m * z * r)) by
      unfold majorant; field_simp; ring]
    linarith only [one_div_le_one_div_of_le hl h]
  have b := mul_le_mul_of_nonneg_right c (mul_nonneg nd ns)
  have i : z * (2 * m * z * r * T - 2 * m * Δ * r * S) ≤ 4 * (1 + 1 / L) * Δ * S := by
    linarith only [b, mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ m * z * r)]
  have j : (1 - root z) * (2 * m * z * r * T - 2 * m * Δ * r * S) ≤
      4 * (1 + 1 / L) * Δ * Y := by
    apply le_of_mul_le_mul_left _ hz
    linarith only [mul_le_mul_of_nonneg_left i g.le,
      mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ 4 * (1 + 1 / L) * Δ)]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ g, mul_comm _ (1 - root z)]
  exact j

/-- Local control with the charge deficit as the only source term. -/
theorem Radial.turn_control (h : Radial m E V P Q)
    (d : Regular P Q) (v : Source V) (p : ∀ r, 0 < r → 0 < P r)
    (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (he : m * root z ≤ E) (hE : E < m)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0) (hl : 0 < L) (hr : 0 < r) :
    let Δ := E / m - root z
    let A := 4 * (1 + 1 / L) * Δ / (1 - root z)
    let C := 2 * root z - 1 - 2 * L
    ∃ y, HasDerivAt (fun s => s * turn z P Q s) y r ∧
      y ≤ 2 * z * ((z - effective V r) * density P Q r) +
        A * (balance P Q r - root z * density P Q r) -
        C * (turn z P Q r + deficitFlow z V P Q r) := by
  have a := root_pos hz hu
  have nd : 0 ≤ E / m - root z := sub_nonneg.mpr ((le_div_iff₀ hm).mpr (by rwa [mul_comm]))
  obtain ⟨q, b⟩ := h.compare_ratio d v p hm hz hu he hE hr
  obtain ⟨f, g, _⟩ := frame_sign hz (p r hr) q b
  have t := h.tilt_control d v p hm hz hu he hE w hr
  have tt : z * turn z P Q r ≤ (E / m - root z) * majorant (m * z) r * swing z P Q r := by
    unfold turn swing
    linarith only [mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (1 + root z) * tilt z P Q r)]
  have s := tail_trade hm hz hu hl hr (by unfold turn; positivity) (by unfold swing; positivity)
    nd (swing_limit hz hu q b) tt
  have j := mul_le_mul_of_nonneg_left (swing_charge hz hu hl (p r hr) q)
    (missing_strength hr (w r hr)).1
  refine ⟨_, h.turn_deriv hz hu hr, ?_⟩
  rw [show E - m * root z = m * (E / m - root z) by field_simp, deficitFlow]
  linarith only [s, j]

end Zitter.BoundElectron
