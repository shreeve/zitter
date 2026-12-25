/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSnCurrent

/-!
# The weighted current relative to the interior probability
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {r z R : ℝ} {V : ℝ → ℝ} {a : Orbital}

/-- A nonnegative test multiplier, zero at the center and outside the
shell. Its weighted derivative subtracts the constant-density mean. -/
def snWeight (R r : ℝ) :=
  r * (1 - min r R / R) * (0.538 - 0.152 * (min r R / R))

theorem sn_weight_cont (R : ℝ) : Continuous (snWeight R) := by
  unfold snWeight
  fun_prop

theorem sn_weight_outside (p : 0 < R) (h : R ≤ r) : snWeight R r = 0 := by
  simp [snWeight, min_eq_right h, div_self p.ne']

theorem sn_weight_step (p : 0 < R) (hr : 0 < r) (h : r < R) :
    0 ≤ snWeight R r ∧
    HasDerivAt (snWeight R)
      ((1 - r / R) * (2 - 0.76 * (r / R)) - 0.386 - snWeight R r * (2 / r)) r := by
  have u : r / R < 1 := (div_lt_one p).mpr h
  constructor
  · rw [snWeight, min_eq_left h.le]
    exact mul_nonneg (mul_nonneg hr.le (by linarith)) (by linarith)
  have d := hasDerivAt_id' r
  have i := d.div_const R
  have j := (d.mul (i.const_sub 1)).mul ((i.const_mul 0.152).const_sub 0.538)
  refine (show HasDerivAt (snWeight R) _ r from
    j.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [gt_mem_nhds h] with s hs
    simp only [snWeight, min_eq_left hs.le, Pi.mul_apply]
  · simp only [snWeight, min_eq_left h.le, Pi.mul_apply]
    field_simp
    ring

theorem Fits.weighted_current (f : Fits 1 z V a)
    {W : ℝ → ℝ} {Y X : ℝ} (hr : 0 < r) (b : 0 ≤ W r)
    (i : HasDerivAt W (Y - X - W r * (2 / r)) r)
    (t : z ^ 2 * Y * density a.P a.Q r ≤ missing z V r *
      (2 * swing z a.P a.Q r + (2 * root z - 1) * flow a.P a.Q r)) :
    ∃ y, HasDerivAt (fun s => z ^ 2 * (W s * density a.P a.Q s)) y r ∧
      y + X * z ^ 2 * density a.P a.Q r ≤ missing z V r *
        (2 * swing z a.P a.Q r + (2 * root z - 1) * flow a.P a.Q r) := by
  refine ⟨_, (i.mul (f.radial.density_deriv hr)).const_mul _, ?_⟩
  have u : 2 * balance a.P a.Q r / r - 2 * 1 * flow a.P a.Q r ≤
      2 / r * density a.P a.Q r := by
    have e : 0 ≤ flow a.P a.Q r := by
      have := f.pos _ hr
      have := (f.lower _ hr).1
      unfold flow
      positivity
    rw [div_mul_eq_mul_div]
    exact (sub_le_self _ (by positivity)).trans
      (div_le_div_of_nonneg_right (by unfold balance density; nlinarith) hr.le)
  linarith only [mul_le_mul_of_nonneg_left u (mul_nonneg (sq_nonneg z) b), t]

theorem Fits.sn_weight_cost (f : Fits 1 z V a)
    (hz : z ∈ Icc 0.3648676 0.3648677) (p : 0 < R) (q : R ≤ 0.01204)
    (v : ∀ r, 0 < r → V r = -(z * (max r R)⁻¹)) (hr : 0 < r) (n : r ≠ R) :
    ∃ y, HasDerivAt (fun s => z ^ 2 * (snWeight R s * density a.P a.Q s)) y r ∧
      y + 0.386 * z ^ 2 * (Ioc 0 R).indicator (density a.P a.Q) r ≤
        missing z V r * (2 * swing z a.P a.Q r + (2 * root z - 1) * flow a.P a.Q r) := by
  rcases n.lt_or_gt with h|h
  · obtain ⟨b, i⟩ := sn_weight_step p hr h
    rw [indicator_of_mem (mem_Ioc.mpr ⟨hr,h.le⟩)]
    exact f.weighted_current hr b i (f.sn_current hz p q v hr h.le)
  have u : missing z V r = 0 := by
    rw [missing, effective, v r hr, max_eq_left h.le]
    field_simp
    ring
  refine ⟨0, (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [lt_mem_nhds h] with s hs
    rw [sn_weight_outside p hs.le, zero_mul, mul_zero]
  rw [u, indicator_of_notMem (show r ∉ Ioc 0 R from fun w => h.not_ge w.2)]
  simp

end Zitter.BoundElectron
