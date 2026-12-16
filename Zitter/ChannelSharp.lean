/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChannelData
import Zitter.RoundedCylinder
import Zitter.SpinWidth

/-!
# The axial width threshold at full polarization is sharp

Choose units in which 2m = 1. For every positive tolerance there
is a smooth static normalized solution in a prescribed field whose
axial mean square is within the tolerance of 2. This statement
keeps the Maxwell source test explicit.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {b m k t : ℝ} {x : Spacetime} {y : Space}

theorem channel_unit_profile (b k t : ℝ) (x : Space) :
    waveCurrent (channelWave (1/2) b k (slice t x)) 0 = k^2 * roundedCylinder b x := by
  rw [channel_density, roundedCylinder]
  norm_num [slice]

theorem channel_normalization (hb : 0 < b) :
    ∃ k : ℝ, 0 < k ∧ (∀ t, chargeAt (channelWave (1/2) b k) t = 1) ∧
      ∀ t, Integrable (fun y => y 2 ^ 2 * waveCurrent (channelWave (1/2) b k (slice t y)) 0) ∧
        (∫ y, y 2 ^ 2 * waveCurrent (channelWave (1/2) b k (slice t y)) 0) ≤ 2 * exp b := by
  let N := ∫ x, roundedCylinder b x
  obtain ⟨hp, h⟩ := rounded_cylinder_bounds hb
  let k := (√N)⁻¹
  have pos : 0 < N := hp
  have n : k^2 * (∫ x, roundedCylinder b x) = 1 := by
    unfold k
    rw [inv_pow, sq_sqrt pos.le]
    exact inv_mul_cancel₀ pos.ne'
  refine ⟨k, by unfold k; positivity, fun t => ?_, fun t => ?_⟩
  · rw [← profile_charge]
    simp only [profile, channel_unit_profile, integral_const_mul, n]
  have e (y : Space) : y 2 ^ 2 * waveCurrent (channelWave (1/2) b k (slice t y)) 0 =
      k^2 * (y 2 ^ 2 * roundedCylinder b y) := by rw [channel_unit_profile, mul_left_comm]
  simp_rw [e]
  refine ⟨(rounded_cylinder_integrable hb).2.const_mul _, ?_⟩
  rw [integral_const_mul]
  have u := mul_le_mul_of_nonneg_left h (sq_nonneg k)
  rwa [mul_left_comm (k^2) (2 * exp b), n, mul_one] at u

/-- Sharpness as an infimum at full polarization. The length
unit is fixed, and the wave generates neither the uniform magnetic
field nor the displayed prescribed scalar potential by itself. -/
theorem sharp_aligned_width {ε : ℝ} (hε : 0 < ε) :
    ∃ (ψ : Spinor) (a : Pot), ContDiff ℝ 2 ψ ∧ ContDiff ℝ 2 a ∧
      DiracMatrixA (1/2) 1 1 a ψ ∧ ¬ MaxwellSource 1 a ψ ∧
      (∀ x (r : ℝ), ψ (x + r • basis 0) = ψ x) ∧ (∀ t, chargeAt ψ t = 1) ∧
      (∀ x, axialCurrent (ψ x) 3 = waveCurrent (ψ x) 0) ∧
      ∀ t, Integrable (fun y => y 2 ^ 2 * waveCurrent (ψ (slice t y)) 0) ∧
        2 ≤ (∫ y, y 2 ^ 2 * waveCurrent (ψ (slice t y)) 0) ∧
        (∫ y, y 2 ^ 2 * waveCurrent (ψ (slice t y)) 0) < 2 + ε := by
  let b := log (1 + ε/4)
  have hb : 0 < b := log_pos (by linarith)
  have z : 2 * exp b < 2 + ε := by
    unfold b
    rw [exp_log (by positivity)]
    linarith
  obtain ⟨k, hk, n, h⟩ := channel_normalization hb
  let ψ := channelWave (1/2) b k
  have eq := channel_dirac (1/2) hb k
  obtain ⟨u,v⟩ := channel_smooth (1/2) hb k
  refine ⟨ψ, _, u, v, eq, channel_external _ _ hk.ne', channel_steady _ _ _, n,
    channel_polarized _ _ _, fun t => ⟨(h t).1, ?_, (h t).2.trans_lt z⟩⟩
  have hψ : ContDiff ℝ 1 ψ := u.of_le (by decide)
  have ht (y) := steady_axial_time hψ (fun x r => congrArg densityMatrix
    (channel_steady (1/2) b k x r)) (slice t y)
  have c : (∫ y, waveCurrent (ψ (slice t y)) 0) = 1 := (profile_charge ψ t).trans (n t)
  have f := snapshot_spin_width eq hψ (by norm_num) ht (by rw [c]; norm_num) 2 0
    (by simpa [ψ] using (h t).1)
  have r : (∫ y, waveCurrent (channelWave (1/2) b k (slice t y)) 0) = 1 := c
  have p := f.2.2.2.2
  simp only [show (2:Fin 3).succ = 3 by rfl, channel_polarized, r, abs_one, div_one,
    sub_zero, show 2 * (1/2:ℝ) = 1 by norm_num, one_mul] at p
  exact p trivial

end Zitter.SelfField
