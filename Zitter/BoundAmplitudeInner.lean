/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundAmplitudeNorm

/-!
# Recovering the amplitude near the nucleus from infinity
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {z r n : ℝ} {V : ℝ → ℝ} {a : Orbital}

theorem Fits.sn_transverse (f : Fits 1 z V a) (hz : z ∈ Icc 0.3648676 0.3648677)
    (e : a.E - root z ≤ 0.0000111) (hr : 0 < r) :
    ground 1 z r * tilt z a.P a.Q r ≤ 0.00004851 * amplitude 1 z a 5 := by
  let F := fun x => ground 1 z x * tilt z a.P a.Q x
  let k := amplitude 1 z a 5
  let D := fun x => 0.0000111 * k * ground 0.9995 z x ^ 2
  have p : 0 < k := f.amplitude_pos 1 (by norm_num)
  have l : Tendsto F atTop (𝓝 0) := by
    have h := ground_regular one_pos f.charge f.subcritical
    simpa only [mul_zero] using h.rightP.mul (frame_tail f.regular z).2
  have h := ground_sq_int (by norm_num : (0 : ℝ) < 0.9995) f.charge f.subcritical
  have i : IntegrableOn D (Ioi 0) := h.1.integrable.const_mul _
  have d (x : ℝ) (hx : 0 < x) : ∃ y, HasDerivAt F y x ∧ -D x ≤ y := by
    refine ⟨_, (ground_deriv 1 z hx).mul (f.radial.tilt_deriv f.charge f.subcritical hx), ?_⟩
    have g := ground_pos 1 z hx
    have w := (f.frame_pos hx).1
    have t := mul_le_mul (sn_ground_le f.charge hx) (f.sn_envelope_all hz e hx) w.le
      (ground_pos _ _ hx).le
    have u : -0.0000111 ≤ V x - point z x - (a.E - 1 * root z) := by
      linarith only [(f.bounds x hx).1, e]
    unfold D k
    linarith only [t, mul_le_mul_of_nonneg_right u (mul_pos g w).le]
  have y : F r ≤ ∫ x in Ioi r, D x :=
    joined_bound le_rfl (i.mono_set (Ioi_subset_Ioi hr.le))
      (fun x hx => d _ (hr.trans_le hx.1)) (fun x hx => d _ (hr.trans_le hx)) le_rfl l
  refine (y.trans (setIntegral_mono_set i ?_ (Eventually.of_forall
    (fun x (hx : x ∈ Ioi r) => hr.trans hx)))).trans ?_
  · filter_upwards with x
    unfold D
    positivity
  rw [show D = fun x => 0.0000111 * k * ground 0.9995 z x ^ 2 from rfl, integral_const_mul,
    h.2]
  change _ ≤ 0.00004851 * k
  linarith only [mul_le_mul_of_nonneg_left (sn_slow_mass hz) p.le, p]

theorem Fits.sn_interior (f : Fits 1 z V a) (hz : z ∈ Icc 0.3648676 0.3648677)
    (e : a.E - root z ≤ 0.0000111) (hr : 0 < r) (u : r ≤ 5) :
    (1 - 0.00004851 * tinAux (2 * root z) r) * amplitude 1 z a 5 ≤ amplitude 1 z a r := by
  let L := 0.00004851 * amplitude 1 z a 5
  let F := fun x => amplitude 1 z a x + L * tinAux (2 * root z) x
  have i (x : ℝ) (hx : 0 < x) := (f.amplitude_deriv 1 hx).add
    ((tin_aux_deriv (2 * root z) hx).const_mul L)
  have k : AntitoneOn F (Ioc 0 5) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc _ _)
      (fun _ h => (i _ h.1).continuousAt.continuousWithinAt)
      (fun _ h => (i _ (interior_subset h).1).hasDerivWithinAt) ?_
    intro x hx
    have hx' : x ∈ Ioc (0 : ℝ) 5 := interior_subset hx
    have g := ground_pos 1 z hx'.1
    have t := f.sn_transverse hz e hx'.1
    have w := (f.sn_mix hz e hx'.1).trans (tin_slope_bound hz hx'.1 hx'.2)
    have q := mixing_positive one_pos f.energy f.charge f.subcritical hx'.1 (f.bounds _ hx'.1).2
    have j : 0 < tinSlope (2 * root z) x := pos_of_mul_pos_left (q.trans_le w) (sq_nonneg _)
    unfold L
    rw [sub_self, zero_mul, zero_mul, sub_zero, ← le_neg_iff_add_nonpos_right, div_le_iff₀ g]
    linarith only [mul_le_mul_of_nonneg_right w (f.frame_pos hx'.1).2,
      mul_le_mul_of_nonneg_left t (mul_pos j g).le]
  have p : (0 : ℝ) < 5 := by norm_num
  have b := k ⟨hr, u⟩ ⟨p, le_rfl⟩ u
  obtain ⟨l, j, _⟩ := tin_window hz
  have v := mul_nonneg (f.amplitude_pos 1 p).le (tin_aux_pos l j p le_rfl)
  unfold F L at b
  linarith only [b, v]

end Zitter.BoundElectron
