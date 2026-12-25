/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTinIntegral

/-!
# A stronger tail estimate and a variable weight on missing charge
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z r : ℝ} {a : Orbital} {V : ℝ → ℝ}

/-- Keep the negative constant even outside the cutoff, to make the
coefficient of the energy shift small. -/
theorem tin_tail {T S Y Δ : ℝ} (hm : 0 < m) (hz : 0 < z) (hu : z < 1)
    (hr : 0 < r) (nt : 0 ≤ T) (ns : 0 ≤ S) (nd : 0 ≤ Δ)
    (s : (1 - root z) * S ≤ z * Y)
    (t : z * T ≤ Δ * majorant (m * z) r * S) :
    2 * m * z * r * T - 2 * m * Δ * r * S ≤
      0.18 * T + (14 * Δ / (1 - root z)) * Y := by
  have g := sub_pos.mpr (root_lt_one hz hu)
  have y := nonneg_of_mul_nonneg_right ((mul_nonneg g.le ns).trans s) hz
  rcases le_total (m * z * r) 0.09 with h|h
  · linarith only [mul_le_mul_of_nonneg_right h nt,
      show 0 ≤ m * Δ * r * S by positivity, show 0 ≤ 14 * Δ / (1 - root z) * Y by positivity]
  have c : (2 * (m * z * r) - 0.18) * majorant (m * z) r - 2 * (m * z * r) ≤ 14 := by
    unfold majorant
    generalize m * z * r = x at *
    have hx : 0 < x := by linarith
    field_simp
    linarith only [sq_nonneg (x - 0.18), sq_nonneg x]
  have b := mul_le_mul_of_nonneg_right c (mul_nonneg nd ns)
  have i : z * (2 * m * z * r * T - 2 * m * Δ * r * S - 0.18 * T) ≤ 14 * Δ * S := by
    linarith only [b, mul_le_mul_of_nonneg_left t (by linarith : 0 ≤ 2 * (m * z * r) - 0.18)]
  rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ g]
  apply le_of_mul_le_mul_left _ hz
  linarith only [mul_le_mul_of_nonneg_left i g.le,
    mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ 14 * Δ)]

theorem Fits.tin_swing (h : Fits m z V a) (hr : 0 < r)
    (l : 1.862 ≤ 2 * root z) (d : 6 * (a.E / m - root z) ≤ 0.00018 * z ^ 2) :
    3 * swing z a.P a.Q r + flow a.P a.Q r ≤
      z * tinWeight (m * z * r) * density a.P a.Q r := by
  have hm := h.mass
  have hz := h.charge
  have hu := h.subcritical
  have hg := root_pos hz hu
  have p := h.pos _ hr
  obtain ⟨q, b⟩ := h.lower _ hr
  obtain ⟨u, j, _⟩ := component_bounds hz hu p q b
  have v := (frame_sign hz p q b).1
  have y := density_positive p a.Q
  change 0 ≤ flow a.P a.Q r at u
  change flow a.P a.Q r ≤ z * density a.P a.Q r at j
  change _ ≤ z * min 3 (1 + 0.00018 * majorant (m * z) r) * _
  rcases le_total 3 (1 + 0.00018 * majorant (m * z) r) with e|e
  · rw [min_eq_left e, swing_form hz hu, balance, density]
    linarith only [mul_nonneg (show 0 ≤ 3 * root z - 1 by linarith) u,
      mul_nonneg hz.le (sq_nonneg (a.Q r))]
  rw [min_eq_right e]
  have t := h.radial.tilt_control h.regular h.source h.pos hm hz hu h.floor h.bound h.bounds hr
  have eq : (1 + root z) * (parallelPart z a.P a.Q r ^ 2 + tilt z a.P a.Q r ^ 2) =
      2 * density a.P a.Q r := by
    unfold parallelPart tilt density
    linear_combination (a.P r ^ 2 + a.Q r ^ 2) * ratio_balance hz hu
  have f : (1 + root z) * parallelPart z a.P a.Q r ^ 2 ≤ 2 * density a.P a.Q r := by
    linarith only [eq, mul_nonneg (show 0 ≤ 1 + root z by positivity)
      (sq_nonneg (tilt z a.P a.Q r))]
  have nd : 0 ≤ a.E / m - root z :=
    sub_nonneg.mpr ((le_div_iff₀ hm).mpr (by rw [mul_comm]; exact h.floor))
  have ma : 0 ≤ majorant (m * z) r := by unfold majorant; positivity
  apply le_of_mul_le_mul_left _ hz
  unfold swing
  linarith only [mul_le_mul_of_nonneg_right t
    (show 0 ≤ (1 + root z) * parallelPart z a.P a.Q r by positivity),
    mul_le_mul_of_nonneg_left f (mul_nonneg nd ma), mul_le_mul_of_nonneg_left j hz.le,
    mul_le_mul_of_nonneg_right d (mul_nonneg ma y.le)]

end Zitter.BoundElectron
