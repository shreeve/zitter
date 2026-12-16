/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TricomiRoot

/-!
# A positive reference pair and a simple boundary zero

The moment and mass are the two components of the saturated linear
equation, differentiated in w. Only the scalar source vanishes at
the selected cutoff. Both components stay positive also just below it.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

/-- Power of the log hierarchy in the linear solution. -/
def criticalPower (w : ℝ) := w ^ (2.25 : ℝ)

/-- Common leading coefficient of mass and moment, equal to Γ(p). -/
def criticalNorm := tricomi screenIndex 0 1

/-- Saturated integrated variable, with the integral normalization. -/
def criticalMoment (w : ℝ) := w ^ (screenIndex + 1.25) * screenG w

/-- Saturated linear mass, in the same normalization. -/
def criticalMass (w : ℝ) :=
  w ^ (screenIndex + 0.25) * (screenB w + 2.25 * screenG w)

/-- Scaled ultraviolet source of the linear pair. -/
def criticalResidual (w : ℝ) := w / 2.25 * criticalMass w - criticalMoment w

variable {w d : ℝ}

theorem critical_norm_pos : 0 < criticalNorm :=
  tricomi_pos screen_index.1 le_rfl zero_lt_one

theorem critical_power_pos (hw : 0 < w) : 0 < criticalPower w :=
  Real.rpow_pos_of_pos hw _

theorem critical_moment_pos (hw : 4.5 ≤ w) : 0 < criticalMoment w :=
  mul_pos (Real.rpow_pos_of_pos (by linarith) _) (screen_g_pos hw)

theorem critical_mass_pos (hw : 4.5 ≤ w) : 0 < criticalMass w := by
  have hp : 0 < w := by linarith
  have hi := screen_index.1
  have h1 := tricomi_pos hi (show 0 ≤ screenIndex + 1.5 by linarith) hp
  have h2 := tricomi_pos (show 0 < screenIndex + 1 by linarith)
    (show 0 ≤ screenIndex + 1.5 by linarith) hp
  have h3 : tricomi screenIndex (screenIndex + 1.5) w ≤ screenG w := by
    unfold screenG
    nlinarith [screen_index.2.1, mul_pos hp h2]
  apply mul_pos (Real.rpow_pos_of_pos hp _)
  have hg := screen_g_pos hw
  unfold screenB
  linarith [mul_nonneg (sub_nonneg.mpr hw) hg.le]

private theorem mode_power (hw : 0 < w) :
    w ^ (screenIndex + 1.25) = w ^ (screenIndex + 0.25) * w := by
  rw [← Real.rpow_add_one hw.ne']
  ring_nf

theorem critical_moment_deriv (hw : 0 < w) :
    HasDerivAt criticalMoment (criticalMoment w - criticalMass w) w := by
  have e := (hasDerivAt_id' w).rpow_const (p := screenIndex + 1.25) (Or.inl hw.ne')
  refine (e.fun_mul (screen_g_deriv hw)).congr_deriv ?_
  unfold criticalMass criticalMoment screenB
  rw [mode_power hw, show screenIndex + 1.25 - 1 = screenIndex + 0.25 by ring]
  field_simp
  ring

theorem critical_mass_deriv (hw : 0 < w) :
    HasDerivAt criticalMass (2.25 * (w - 1) / w ^ 2 * criticalMoment w) w := by
  have e := (hasDerivAt_id' w).rpow_const (p := screenIndex + 0.25) (Or.inl hw.ne')
  refine (e.fun_mul ((screen_b_deriv hw).add ((screen_g_deriv hw).const_mul 2.25))).congr_deriv ?_
  simp only [Pi.add_apply]
  unfold criticalMoment screenB
  rw [mode_power hw, Real.rpow_sub_one hw.ne']
  field_simp
  ring

theorem critical_source_zero (hd : 4.5 ≤ d) (he : screenB d = 0) :
    criticalResidual d = 0 := by
  unfold criticalResidual criticalMass criticalMoment
  rw [he, mode_power (by linarith : 0 < d)]
  ring

theorem critical_source_deriv (hd : 4.5 ≤ d) (he : screenB d = 0) :
    HasDerivAt criticalResidual (criticalMass d) d := by
  have hp : 0 < d := by linarith
  refine ((((hasDerivAt_id' d).div_const 2.25).fun_mul
    (critical_mass_deriv hp)).sub (critical_moment_deriv hp)).congr_deriv ?_
  have h := critical_source_zero hd he
  unfold criticalResidual at h
  field_simp
  linear_combination 2.25 * h

end Zitter.MassScale
