/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCountDrift

/-!
# Splitting a calibrated magnetic weight into two increasing functions
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z r γ c s D v : ℝ} {V : ℝ → ℝ} {a : Orbital}

theorem count_drift_bound (hm : 0 < m) (hr : 0 < r) (sp : s ≤ z)
    (hp : 0 < γ) (hc : γ ≤ c) (hs : 0 < s) (hv : 0 ≤ v)
    (i : 0 ≤ D) (b : D ≤ z * c) (g : s ^ 2 + c ^ 2 = 1) :
    0 ≤ m * countDrift s c (m * r) D v / (s + m * r * c) ^ 3 + z / γ * (D / r) := by
  let R := s + m * r * c
  have p := hp.trans_le hc
  have h : 0 < R := by unfold R; positivity
  have a : 1 - c ≤ z * s := by
    have t : c ≤ 1 := by nlinarith [sq_nonneg s]
    nlinarith only [g, mul_le_mul_of_nonneg_left t p.le,
      mul_le_mul_of_nonneg_right sp hs.le]
  have k : 1 - c + m * r * D ≤ z * R := by
    unfold R
    linarith only [a, mul_le_mul_of_nonneg_left b (mul_pos hm hr).le]
  have l : 4 * m * r * s * γ ≤ R ^ 2 := by
    unfold R
    linarith only [sq_nonneg (s - m * r * c),
      mul_le_mul_of_nonneg_left hc (show 0 ≤ 4 * m * r * s by positivity)]
  have w := mul_le_mul l k (show 0 ≤ 1 - c + m * r * D by
    exact add_nonneg (by nlinarith [sq_nonneg s]) (by positivity)) (sq_nonneg _)
  change 0 ≤ m * countDrift s c (m * r) D v / R ^ 3 + _
  field_simp
  have u : 0 ≤ v * R + c * (s - 2 * D) ^ 2 := by positivity
  unfold countDrift
  unfold R at *
  linarith only [mul_le_mul_of_nonneg_right w i,
    mul_nonneg (show 0 ≤ m * r * γ by positivity) u]

def countOffset (z : ℝ) (a : Orbital) (r : ℝ) :=
  4 / 3 * (z / root z * (a.Q r / a.P r))

def countAllowance (z : ℝ) := 4 / 3 * (1 / root z - 1)

theorem Fits.count_increase (f : Fits m z V a) (hr : 0 < r) :
    ∃ y, HasDerivWithinAt (fun r => countWeight m V a r + countOffset z a r) y (Ici r) r ∧
      0 ≤ y := by
  obtain ⟨u, dv, p⟩ := f.potential_right hr
  obtain ⟨dy, ds, dc⟩ := f.turn_derivatives hr
  have k := f.turn_bounds hr
  have j := root_pos f.charge f.subcritical
  have h := countForm_right hr dv (circle (f.pos _ hr) a.Q)
    (f.radius_pos hr) (E := a.E) (m := m) (D := countTurn m V a r) rfl ds dc
  have t := h.congr_of_eventuallyEq (f₁ := countWeight m V a) (by
    filter_upwards [self_mem_nhdsWithin] with s hs using f.weight_form (hr.trans_le hs))
    (f.weight_form hr)
  refine ⟨_, t.fun_add ((dy.const_mul (z / root z)).const_mul
    (4 / 3)).hasDerivWithinAt, ?_⟩
  have g := circle (f.pos _ hr) a.Q
  have l := f.speed_positive hr
  have b : countTurn m V a r ≤ z * fraction a.P a.Q r := by
    have t : 1 ≤ fraction a.P a.Q r + speed a.P a.Q r := by
      have := j.trans_le k.1
      nlinarith [mul_pos this l]
    linarith only [k.2.2, mul_le_mul_of_nonneg_left t f.charge.le,
      mul_le_mul_of_nonneg_right f.subcritical.le l.le]
  have d := count_drift_bound f.mass hr (by linarith only [k.2.1, k.2.2]) j k.1 l
    (mul_nonneg (sq_nonneg r) p) k.2.1 b g
  have e := mul_nonneg (div_pos f.charge j).le (mul_nonneg (sq_nonneg (a.Q r / a.P r))
    (div_nonneg k.2.1 hr.le))
  linarith only [d, e]

end Zitter.BoundElectron
