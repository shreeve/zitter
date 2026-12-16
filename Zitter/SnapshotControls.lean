/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChannelSharp
import Zitter.AxialWindow
import Zitter.LossCurrent

/-!
# Controls for mass and axial polarization

The aligned example has a nonzero signed dipole, hence a true
reading. A second normalized wave has nonzero pseudoscalar on the
entire initial slice, but that same snapshot fits all masses when
the time derivative is not constrained.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {b m k t : ℝ} {x : Spacetime} {y : Space}

/-- No special symmetry of the unknown potential is required for
this concrete test. Both weighted moments are exact. -/
theorem channel_reading (hb : 0 < b) :
    ∃ k : ℝ, 0 < k ∧ (∀ t, chargeAt (channelWave (1/2) b k) t = 1) ∧
      ∀ t, let ψ := channelWave (1/2) b k
        let S := ∫ y, axialCurrent (ψ (slice t y)) 3
        let Z := ∫ y, y 2 * pseudoDensity (ψ (slice t y))
        S = 1 ∧ Z = -1 ∧ axialRatio S Z = some (1/2) := by
  obtain ⟨k, hk, n, h⟩ := channel_normalization hb
  refine ⟨k, hk, n, ?_⟩
  intro t ψ S Z
  have c : ContDiff ℝ 1 ψ := (channel_smooth (1/2) hb k).1.of_le (by decide)
  have eq : DiracMatrixA (1/2) 1 1 (channelPotential (1/2) b) ψ := channel_dirac (1/2) hb k
  have ht (y) := steady_axial_time c (fun x r => congrArg densityMatrix
    (channel_steady (1/2) b k x r)) (slice t y)
  have u : (∫ y, waveCurrent (ψ (slice t y)) 0) = 1 := (profile_charge ψ t).trans (n t)
  have hi := Integrable.of_integral_ne_zero (u.trans_ne one_ne_zero)
  have s : S = 1 := by
    unfold S ψ
    simp_rw [channel_polarized]
    exact u
  have hz : Integrable (fun y => (y 2 - 0) * pseudoDensity (ψ (slice t y))) := by
    simp only [sub_zero]
    have d := (smooth_pseudo 1).continuous.comp (c.comp (smooth_slice t)).continuous
    apply ((h t).1.add hi).mono' ((continuous_apply 2).mul d).aestronglyMeasurable
    filter_upwards with y
    change ‖y 2 * pseudoDensity (ψ (slice t y))‖ ≤
      y 2 ^ 2 * waveCurrent (ψ (slice t y)) 0 + waveCurrent (ψ (slice t y)) 0
    rw [Real.norm_eq_abs, abs_mul, ← add_one_mul]
    exact mul_le_mul (by nlinarith [sq_nonneg (|y 2| - 1), sq_abs (y 2)])
      (pseudo_le_density _) (abs_nonneg _) (by positivity)
  have p := axial_dipole eq c ht hi 2 0 hz
  simp only [sub_zero, show (2:Fin 3).succ = 3 by rfl] at p
  change 2 * (1/2:ℝ) * Z + S = 0 at p
  have z : Z = -1 := by linarith
  exact ⟨s, z, axialRatio_eq p (z.trans_ne (by norm_num))⟩

/-- A fixed potential and exact normalized initial column with P = ρ > 0
are consistent with every mass. The stationarity condition on the
axial time component fails at every nonzero candidate mass. -/
theorem moving_snapshot_alias :
    ∃ (a : Pot) (ψ : ℝ → Spinor), ∀ m : ℝ,
      ContDiff ℝ 2 (ψ m) ∧ DiracMatrixA m 1 1 a (ψ m) ∧
      (∀ t, chargeAt (ψ m) t = 1) ∧
      (∀ y, ψ m (slice 0 y) = ψ 0 (slice 0 y) ∧
        pseudoDensity (ψ m (slice 0 y)) = waveCurrent (ψ m (slice 0 y)) 0 ∧
        0 < pseudoDensity (ψ m (slice 0 y))) ∧
      (m ≠ 0 → ¬ ∀ y, firstD (fun x => axialCurrent (ψ m x) 0) 0 (slice 0 y) = 0) := by
  let r := (√2 * π)⁻¹
  have hr : 0 < r := by unfold r; positivity
  let ψ := fun m => lossWave m (r:ℂ) (r * Complex.I)
  have c (m) : ContDiff ℝ 2 (ψ m) := lossWave_smooth _ _ _
  have e (m) : DiracMatrixA m 1 1 (lossPotential 1) (ψ m) := loss_dirac one_ne_zero m _ _
  have u : ‖(r:ℂ)‖^2 + ‖(r:ℂ) * Complex.I‖^2 = 2*r^2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, two_mul]
  have n (m t) : chargeAt (ψ m) t = 1 := by
    rw [show ψ m = lossWave m (r:ℂ) (r * Complex.I) from rfl, loss_charge, u]
    unfold r
    rw [inv_pow, mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
  have p (m y) : pseudoDensity (ψ m (slice 0 y)) = waveCurrent (ψ m (slice 0 y)) 0 := by
    change 2 * (sectorOverlap (ψ m (slice 0 y))).im = _
    unfold ψ
    rw [loss_overlap, loss_density, u]
    rw [Complex.real_smul, Complex.im_ofReal_mul]
    simp [slice, Complex.mul_im]
    ring
  refine ⟨lossPotential 1, ψ, fun m => ⟨c m, e m, n m, ?_, ?_⟩⟩
  · intro y
    refine ⟨by simp [ψ, lossWave, slice], p m y, ?_⟩
    rw [p]
    unfold ψ
    rw [loss_density, u]
    have := lossDen_pos (slice 0 y)
    positivity
  intro hm h
  have g : (∫ y, waveCurrent (ψ m (slice 0 y)) 0) = 1 :=
    (profile_charge (ψ m) 0).trans (n m 0)
  have z := pseudo_mean_zero (e m) ((c m).of_le (by decide)) h
    (Integrable.of_integral_ne_zero (g.trans_ne one_ne_zero)) hm
  simp only [p, g, one_ne_zero] at z

end Zitter.SelfField
