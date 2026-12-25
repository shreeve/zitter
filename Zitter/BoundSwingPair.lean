/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSwingFactors

/-!
# Two estimates for the angular error in a light to medium ion
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z r x T S D Y Δ : ℝ} {V : ℝ → ℝ} {a : Orbital}

theorem swing_trade (hx : 0 < x) (hz : 0 < z) (d : 0 < D) (u : S ≤ z * D)
    (b : Δ ≤ z ^ 2 * 0.0000285)
    (a : z * (1 - 110 * 0.0000285) * S ≤
      Δ * (1 + 1 / x + 0.5 / x ^ 2 + 0.000228 / x ^ 3) * D) :
    x * S ≤ (0.00402 + 0.00003 * x) * z * D := by
  rcases le_total x 0.00402 with h|h
  · linarith only [mul_le_mul_of_nonneg_left u hx.le, mul_le_mul_of_nonneg_right h
      (mul_pos hz d).le, (mul_pos (mul_pos hx hz) d)]
  have v : 0 ≤ 1 + 1 / x + 0.5 / x ^ 2 + 0.000228 / x ^ 3 := by positivity
  apply le_of_mul_le_mul_left _ hz
  linarith only [mul_le_mul_of_nonneg_left a hx.le,
    mul_le_mul_of_nonneg_right b (mul_nonneg hx.le (mul_nonneg v d.le)),
    mul_le_mul_of_nonneg_right (swing_factor h) (mul_pos (sq_pos_of_pos hz) d).le]

theorem angular_trade (hx : 0 < x) (hz : 0 < z) (hu : z < 1) (hg : 0.931 ≤ root z)
    (d : 0 < D) (nd : 0 ≤ Δ) (s : 0 ≤ S) (t : 0 ≤ T)
    (u : (1 - root z) * S ≤ z * Y) (c : (1 + root z) * D * T ≤ S ^ 2)
    (a : z * (1 - 110 * 0.0000285) * S ≤
      Δ * (1 + 1 / x + 0.5 / x ^ 2 + 0.000228 / x ^ 3) * D) :
    z * (2 * x - 0.062) * T ≤ 2 * x * Δ * S + z * (5 * Δ / (1 - root z)) * Y := by
  have k := sub_pos.mpr (root_lt_one hz hu)
  have y := nonneg_of_mul_nonneg_right ((mul_nonneg k.le s).trans u) hz
  rcases le_total x 0.031 with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hz.le
      (by linarith only [h])) t).trans (by positivity)
  let W := 1 + 1 / x + 0.5 / x ^ 2 + 0.000228 / x ^ 3
  have i : 1.92 * z * T ≤ Δ * W * S := by
    apply le_of_mul_le_mul_right _ d
    unfold W
    linarith only [mul_le_mul_of_nonneg_right a s, mul_le_mul_of_nonneg_left c hz.le,
      mul_le_mul_of_nonneg_right hg (mul_nonneg hz.le (mul_nonneg d.le t)),
      mul_nonneg hz.le (mul_nonneg d.le t)]
  have j : 5 * Δ * S ≤ z * (5 * Δ / (1 - root z)) * Y := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ k]
    linarith only [mul_le_mul_of_nonneg_left u nd]
  unfold W at i
  linarith only [mul_le_mul_of_nonneg_left i (by linarith : 0 ≤ 2 * x - 0.062),
    mul_le_mul_of_nonneg_right (turn_factor h) (mul_nonneg nd s), j]

theorem Fits.swing_pair (f : Fits m z V a) (hr : 0 < r) (hg : 0.931 ≤ root z)
    (bd : a.E / m - root z ≤ z ^ 2 * 0.0000285) :
    let Δ := a.E / m - root z
    m * z * r * swing z a.P a.Q r ≤ (0.00402 + 0.00003 * (m * z * r)) * z * density a.P a.Q r ∧
    (2 * m * z * r - 0.062) * turn z a.P a.Q r ≤
      2 * m * r * Δ * swing z a.P a.Q r +
      5 * Δ / (1 - root z) * (balance a.P a.Q r - root z * density a.P a.Q r) := by
  have hm := f.mass
  have hz := f.charge
  have hu := f.subcritical
  have hx := mul_pos (mul_pos hm hz) hr
  have d := density_positive (f.pos r hr) a.Q
  have nd : 0 ≤ a.E / m - root z :=
    sub_nonneg.mpr ((le_div_iff₀ hm).mpr (by rw [mul_comm]; exact f.floor))
  obtain ⟨q, b⟩ := f.lower _ hr
  obtain ⟨g, v, _⟩ := frame_sign hz (f.pos _ hr) q b
  have p := root_pos hz hu
  have j := f.turn_angle hr
  have c := f.swing_tail hr (by norm_num) (by norm_num) bd
  rw [show exteriorTest (m * z) 0.0000285 r = 1 + 1 / (m * z * r) +
      0.5 / (m * z * r) ^ 2 + 0.000228 / (m * z * r) ^ 3 by
    unfold exteriorTest majorant; field_simp; ring] at c
  refine ⟨swing_trade hx hz d j.2.2 bd c, ?_⟩
  apply le_of_mul_le_mul_left _ hz
  linarith only [angular_trade hx hz hu hg d nd (by unfold swing; positivity)
    (by unfold turn; positivity) (swing_limit hz hu q b) j.1 c]

end Zitter.BoundElectron
