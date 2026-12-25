/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundShellProbability

/-!
# A lower bound on the charge and current term inside the shell
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {z r R : ℝ} {V : ℝ → ℝ} {a : Orbital}

theorem Fits.sn_inner_ratio (f : Fits 1 z V a) (hz : z ∈ Icc 0.3648676 0.3648677)
    (p : 0 < R) (q : R ≤ 0.01204) (v : ∀ r, 0 < r → V r = -(z * (max r R)⁻¹))
    (hr : 0 < r) (u : r ≤ R) :
    a.Q r ≤ 0.1263 * (r / R) * a.P r := by
  have h (x : ℝ) (hx : 0 < x) (d : x ≤ R) :
      a.E - 1 - V x + (1 + a.E - V x) * (a.Q x / a.P x) ^ 2 ≤
        3 * (0.1263 / R) + 5 * 0 * x ^ 2 := by
    have y := div_nonneg (f.lower _ hx).1 (f.pos _ hx).le
    have b := (div_le_iff₀ (f.pos _ hx)).mpr (f.lower _ hx).2
    have j := pow_le_pow_left₀ y (b.trans (tin_window hz).2.2.2) 2
    rw [v x hx, max_eq_right d]
    have t : 0 ≤ 1 + a.E - -(z * R⁻¹) := by
      have := f.energy
      have := f.charge
      rw [sub_neg_eq_add]
      positivity
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left j t)) ?_
    field_simp
    linarith only [hz.2, q, mul_lt_mul_of_pos_right f.bound p]
  have j := f.inner_cubic h r hr u
  rw [zero_mul, add_zero, div_le_iff₀ (f.pos r hr)] at j
  exact j.trans_eq (by ring)

theorem Fits.sn_current (f : Fits 1 z V a) (hz : z ∈ Icc 0.3648676 0.3648677)
    (p : 0 < R) (q : R ≤ 0.01204) (v : ∀ r, 0 < r → V r = -(z * (max r R)⁻¹))
    (hr : 0 < r) (u : r ≤ R) :
    z ^ 2 * ((1 - r / R) * (2 - 0.76 * (r / R))) * density a.P a.Q r ≤
      missing z V r * (2 * swing z a.P a.Q r + (2 * root z - 1) * flow a.P a.Q r) := by
  have b := f.sn_inner_ratio hz p q v hr u
  have d := f.pos _ hr
  have e := (f.lower _ hr).1
  let x := r / R
  have g : 0 < x := div_pos hr p
  have l : 0 ≤ 1 - x := sub_nonneg.mpr ((div_le_one p).mpr u)
  have k : a.Q r ^ 2 ≤ 0.016 * x * a.P r ^ 2 := by
    have i : 0 ≤ x * (1 - x) := mul_nonneg g.le l
    change a.Q r ≤ 0.1263 * x * a.P r at b
    linarith only [pow_le_pow_left₀ e b 2, mul_nonneg i (sq_nonneg (a.P r)),
      mul_nonneg g.le (sq_nonneg (a.P r))]
  have j : 2 * z * (a.P r ^ 2 - a.Q r ^ 2) - 2 * a.P r * a.Q r ≥
      z * (2 - 0.76 * x) * (a.P r ^ 2 + a.Q r ^ 2) := by
    change a.Q r ≤ 0.1263 * x * a.P r at b
    have y := f.charge
    linarith only [mul_le_mul_of_nonneg_right b d.le, mul_le_mul_of_nonneg_left k y.le,
      mul_le_mul_of_nonneg_right hz.1 (mul_nonneg g.le (sq_nonneg (a.P r))),
      mul_nonneg (mul_pos y g).le (sq_nonneg (a.Q r)), mul_pos g (sq_pos_of_pos d)]
  have w : missing z V r = z * (1 - x) := by
    rw [missing, effective, v r hr, max_eq_right u]
    unfold x
    field_simp
  rw [w, swing_form f.charge f.subcritical, density, balance, flow]
  change z ^ 2 * ((1 - x) * (2 - 0.76 * x)) * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left j (mul_nonneg f.charge.le l)]

end Zitter.BoundElectron
