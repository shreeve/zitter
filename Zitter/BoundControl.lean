/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundDiffuse

/-!
# A normalizable bound state for every member of the diffuse family
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

namespace Diffuse

variable {k r : ℝ}

theorem profile_le (k : ℝ) (hr : 0 < r) : profile k r ≤ exp (-r) := by
  apply Real.exp_le_exp.mpr
  apply sub_le_self
  apply intervalIntegral.integral_nonneg hr.le
  intro s hs
  have := hs.1
  unfold damping den
  positivity

theorem profile_cont (hk : 0 < k) : Continuous (profile k) :=
  continuous_iff_continuousAt.mpr (fun r => (profile_deriv hk r).continuousAt)

theorem profile_limit (k : ℝ) (n : ℕ) :
    Tendsto (fun r : ℝ => r ^ n * profile k r) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    unfold profile
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact mul_le_mul_of_nonneg_left (profile_le k hr) (by positivity)

theorem profile_integral (hk : 0 < k) (n : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ n * profile k r ^ 2) (Ioi 0) := by
  have d : IntegrableOn (fun r : ℝ => r ^ n * exp (-r)) (Ioi 0) := by
    have s : -1 < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    simpa using power_int s one_pos
  have c := profile_cont hk
  have h : Continuous (fun r : ℝ => r ^ n * profile k r ^ 2) := by fun_prop
  apply Integrable.mono' d h.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change 0 < r at hr
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ r ^ n * profile k r ^ 2)]
  have e := profile_le k hr
  have hp : 0 < profile k r := exp_pos _
  have f := e.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr.le))
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

theorem regular (hk : 0 < k) : Regular (big k) (little k) := by
  have c := profile_cont hk
  have u : Continuous (big k) := by unfold big; fun_prop
  have v : Continuous (little k) := by unfold little; fun_prop
  have tp : Tendsto (big k) atTop (𝓝 0) := by
    have t := (profile_limit k 2).add (profile_limit k 1)
    rw [add_zero] at t
    exact t.congr (fun r => by unfold big; ring)
  have tq : Tendsto (little k) atTop (𝓝 0) := by
    have t := (profile_limit k 2).const_mul k
    rw [mul_zero] at t
    exact t.congr (fun r => by unfold little; ring)
  refine ⟨?_, ?_, tp, tq, 1, one_pos, Or.inl (positive k one_pos).ne'⟩
  · have e : big k 0 = 0 := by simp [big]
    simpa only [e] using (u.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · have e : little k 0 = 0 := by simp [little]
    simpa only [e] using (v.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem localized (hk : 0 < k) : Localized (big k) (little k) := by
  have i := fun n => (profile_integral hk n).integrable
  have tp : Tendsto (fun r => r * big k r) atTop (𝓝 0) := by
    have t := (profile_limit k 3).add (profile_limit k 2)
    rw [add_zero] at t
    exact t.congr (fun r => by unfold big; ring)
  have tq : Tendsto (fun r => r * little k r) atTop (𝓝 0) := by
    have t := (profile_limit k 3).const_mul k
    rw [mul_zero] at t
    exact t.congr (fun r => by unfold little; ring)
  constructor
  · refine IntegrableOn.congr_fun
      ((((i 4).const_mul (1 + k ^ 2)).add
        ((i 3).const_mul 2)).add (i 2)) ?_ measurableSet_Ioi
    intro r _
    simp only [Pi.add_apply, density, big, little]
    ring
  · refine IntegrableOn.congr_fun
      ((((i 5).const_mul (1 + k ^ 2)).add
        ((i 4).const_mul 2)).add (i 3)) ?_ measurableSet_Ioi
    intro r _
    simp only [Pi.add_apply, density, big, little]
    ring
  · have t := (tp.mul (regular hk).rightP).add (tq.mul (regular hk).rightQ)
    rw [zero_mul, add_zero] at t
    exact t.congr (fun r => by unfold density; ring)

theorem energies (hk : 0 < k) (hk' : k < 1) :
    0 < energy k ∧ energy k < mass k := by
  have t : 0 < 1 - k ^ 2 := by nlinarith
  unfold energy mass
  exact ⟨by positivity, (div_lt_div_iff_of_pos_right (by positivity)).mpr (by nlinarith)⟩

theorem different (hk : 0 < k) (a : ℝ) :
    ¬ EqOn (potential k) (point a) (Ioi 0) := by
  intro h
  have t := h (mem_Ioi.mpr one_pos)
  have u := h (mem_Ioi.mpr (show (0 : ℝ) < 2 by norm_num))
  rw [potential, point] at t u
  have t1 := den_pos hk 1
  have t2 := den_pos hk 2
  field_simp at t u
  unfold den at t u
  have e : a * (k ^ 2 + 4) = 8 * k := by linarith
  have e' : a * (4 * k ^ 2 + 9) = 24 * k := by linarith
  have e'' : a * (3 - k ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp e'' with hz | hz
  · rw [hz] at e
    linarith
  · have u3 := h (mem_Ioi.mpr (show (0 : ℝ) < 3 by norm_num))
    rw [potential, point] at u3
    have t3 := den_pos hk 3
    field_simp at u3
    unfold den at u3
    rw [show k ^ 2 = 3 by linarith] at u3 e
    linarith

/-- Strict inequalities on both sides for actual localized solutions, for every
0 < k < 1. The source, energy and wave are all explicit. -/
theorem strict_example (hk : 0 < k) (hk' : k < 1) {b : ℝ} (hb : b ≠ 0) :
    (2 / 3) * (1 + 2 * (energy k / mass k)) <
      readout (mass k) b (potential k) (big k) (little k) ∧
    readout (mass k) b (potential k) (big k) (little k) <
      (4 * mass k * matched (mass k) (energy k) / 3) * meanRadius (big k) (little k) := by
  have t := energies hk hk'
  have w := energy_magnetism_size ((radial hk).eigen upper_up) (regular hk) (localized hk)
    (source hk hk') (fun _ hr => positive k hr) t.1 t.2 hb
  exact ⟨w.1.lt_of_ne (mt w.2.2.1.mp (different hk _)),
    w.2.1.lt_of_ne (mt w.2.2.2.mp (different hk _))⟩

end Diffuse

end Zitter.BoundElectron
