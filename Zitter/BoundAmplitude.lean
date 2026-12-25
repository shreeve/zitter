/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCappedMoment

/-!
# Bounding the electron amplitude above and below a matching sphere
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {z r n : ℝ} {V : ℝ → ℝ} {a : Orbital}

/-- Component parallel to the point-source wave, relative to its radial amplitude. -/
def amplitude (n z : ℝ) (a : Orbital) (r : ℝ) :=
  parallelPart z a.P a.Q r / ground n z r

theorem Fits.frame_pos (f : Fits 1 z V a) (hr : 0 < r) :
    0 < parallelPart z a.P a.Q r ∧ 0 ≤ tilt z a.P a.Q r :=
  have h := frame_sign f.charge (f.pos r hr) (f.lower _ hr).1 (f.lower _ hr).2
  ⟨h.1, h.2.1⟩

theorem Fits.amplitude_pos (f : Fits 1 z V a) (n : ℝ) (hr : 0 < r) :
    0 < amplitude n z a r := div_pos (f.frame_pos hr).1 (ground_pos _ _ hr)

theorem Fits.amplitude_deriv (f : Fits 1 z V a) (n : ℝ) (hr : 0 < r) :
    HasDerivAt (amplitude n z a)
      ((mixing 1 a.E z V r * tilt z a.P a.Q r -
        (1 - n) * z * parallelPart z a.P a.Q r) / ground n z r) r := by
  have h := ground_pos n z hr
  refine ((f.radial.parallel_deriv f.charge f.subcritical hr).fun_div
    (ground_deriv n z hr) h.ne').congr_deriv ?_
  field_simp
  ring

theorem Fits.amplitude_rises (f : Fits 1 z V a) : MonotoneOn (amplitude 1 z a) (Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (fun _ h => (f.amplitude_deriv 1 h).continuousAt.continuousWithinAt)
    (fun _ h => (f.amplitude_deriv 1 (interior_subset h)).hasDerivWithinAt) ?_
  intro r h
  have p : 0 < r := interior_subset h
  rw [sub_self, zero_mul, zero_mul, sub_zero]
  exact div_nonneg (mul_nonneg (mixing_positive one_pos f.energy f.charge f.subcritical
    p (f.bounds _ p).2).le (f.frame_pos p).2) (ground_pos _ _ p).le

theorem Fits.sn_mix (f : Fits 1 z V a) (hz : z ∈ Icc 0.3648676 0.3648677)
    (e : a.E - root z ≤ 0.0000111) (hr : 0 < r) :
    mixing 1 a.E z V r ≤ 1.863 + 0.73 / r := by
  have h := (f.bounds _ hr).1
  rw [point, neg_div] at h
  have w := div_le_div_of_nonneg_right (show z + z ≤ 0.73 by linarith only [hz.2]) hr.le
  rw [add_div] at w
  rw [mixing]
  linarith only [h, w, e, (tin_window hz).2.1]

theorem Fits.sn_envelope_tail (f : Fits 1 z V a) (hz : z ∈ Icc 0.3648676 0.3648677)
    (e : a.E - root z ≤ 0.0000111) :
    AntitoneOn (amplitude 0.9995 z a) (Ici 5) := by
  have p (r : ℝ) (u : 5 ≤ r) : 0 < r := by linarith
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun r h => (f.amplitude_deriv _ (p r h)).continuousAt.continuousWithinAt)
    (fun r h => (f.amplitude_deriv _ (p r (interior_subset h))).hasDerivWithinAt) ?_
  intro r v
  have u : 5 ≤ r := interior_subset v
  have hr := p r u
  have k := f.frame_pos hr
  have ma : majorant (1 * z) r ≤ 2.698 := by
    rw [majorant, one_mul]
    have x := hz.1
    have z0 := f.charge
    calc
      _ ≤ (1 : ℝ) + 2 / (0.3648676 * 5) + 2 / (0.3648676 * 5) ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  have t := f.radial.tilt_control f.regular f.source f.pos f.mass f.charge f.subcritical
    f.floor f.bound f.bounds hr
  rw [div_one] at t
  have l := mul_le_mul e ma (by have := f.charge; unfold majorant; positivity) (by norm_num)
  have b : mixing 1 a.E z V r ≤ 2.01 := (f.sn_mix hz e hr).trans (by
    have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 0.73) (by norm_num) u
    linarith only [h])
  apply div_nonpos_of_nonpos_of_nonneg _ (ground_pos _ _ hr).le
  linarith only [t, mul_le_mul_of_nonneg_right l k.1.le, mul_le_mul_of_nonneg_right b k.2,
    mul_le_mul_of_nonneg_right hz.1 k.2, mul_le_mul_of_nonneg_right hz.1 k.1.le, k.1]

theorem sn_ground_le (hz : 0 < z) (hr : 0 < r) : ground 1 z r ≤ ground 0.9995 z r := by
  unfold ground
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  linarith only [mul_pos hz hr]

theorem Fits.sn_envelope_all (f : Fits 1 z V a) (hz : z ∈ Icc 0.3648676 0.3648677)
    (e : a.E - root z ≤ 0.0000111) (hr : 0 < r) :
    parallelPart z a.P a.Q r ≤ amplitude 1 z a 5 * ground 0.9995 z r := by
  have p : (0 : ℝ) < 5 := by norm_num
  have k (x : ℝ) (hx : 0 < x) : amplitude 0.9995 z a x ≤ amplitude 1 z a x :=
    div_le_div_of_nonneg_left (f.frame_pos hx).1.le (ground_pos 1 z hx)
      (sn_ground_le f.charge hx)
  apply (div_le_iff₀ (ground_pos 0.9995 z hr)).mp
  rcases le_total r 5 with u|u
  · exact (k _ hr).trans (f.amplitude_rises hr p u)
  exact ((f.sn_envelope_tail hz e) (mem_Ici.mpr le_rfl) u u).trans (k _ p)

end Zitter.BoundElectron
