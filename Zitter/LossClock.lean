/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LossCurrent
import Zitter.LossField

/-!
# A normalized clock and what it measures

In the prescribed Loss–Yau potential the full Dirac equation admits
a unit-charge clock with visible signal at every point. All masses
give the same initial wave. A record of its relative phase over
time fixes the mass even if the real potential is unknown.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

private abbrev β₀ := CorrelationCircle.B
variable {x : Spacetime} {z w : ℂ}
open Real


private abbrev amp : ℝ := (√2 * π)⁻¹

/-- Equal amplitudes in the two sectors. The unit of length is
the scale chosen for the prescribed field. -/
def lossClock (m : ℝ) : Spinor := lossWave m amp amp

private theorem amp_sq : 2 * amp^2 = (π^2)⁻¹ := by
  rw [show amp = (√2 * π)⁻¹ by rfl, inv_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  field_simp

private theorem amp_norm : ‖(amp:ℂ)‖^2 + ‖(amp:ℂ)‖^2 = (π^2)⁻¹ := by
  rw [← two_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, amp_sq]

theorem lossClock_smooth (m : ℝ) : ContDiff ℝ 2 (lossClock m) := lossWave_smooth m _ _

theorem lossClock_dirac (hq : q ≠ 0) (m : ℝ) :
    DiracMatrixA m 1 q (lossPotential q) (lossClock m) := loss_dirac hq m _ _

theorem lossClock_charge (m t : ℝ) : chargeAt (lossClock m) t = 1 := by
  rw [lossClock, loss_charge, amp_norm, inv_mul_cancel₀ (pow_ne_zero _ pi_pos.ne')]

theorem lossClock_density (m : ℝ) (x : Spacetime) :
    waveCurrent (lossClock m x) 0 = (π^2)⁻¹ * (lossDen x)⁻¹ ^ 2 := by
  rw [lossClock, loss_density, amp_norm]

theorem lossClock_density_pos (m : ℝ) (x : Spacetime) : 0 < waveCurrent (lossClock m x) 0 := by
  have h := lossDen_pos x
  rw [lossClock_density]
  positivity

theorem lossClock_current (m : ℝ) (x : Spacetime) (i : Fin 3) :
    waveCurrent (lossClock m x) i.succ =
      -(π^2)⁻¹ * Real.cos (2*m*x 0) * lossAxis x i.succ * (lossDen x)⁻¹ ^ 3 := by
  rw [lossClock, loss_current, ← amp_sq, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  ring

theorem lossClock_overlap (m : ℝ) (x : Spacetime) :
    sectorOverlap (lossClock m x) ≠ 0 := by
  rw [lossClock, loss_overlap]
  have p := lossDen_pos x
  have nz : (amp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold amp; positivity)
  exact smul_ne_zero (by positivity)
    (mul_ne_zero (mul_ne_zero (star_ne_zero.mpr nz) nz) (Complex.exp_ne_zero _))

/-- The very same spinor on the initial slice, at every mass. -/
theorem lossClock_initial (m n : ℝ) (y : Space) :
    lossClock m (slice 0 y) = lossClock n (slice 0 y) := by
  simp [lossClock, lossWave, slice]

theorem lossClock_reading (m t : ℝ) : rulerReading (lossClock m) t 1 = 1/4 := by
  have e (x : Space) : radialWeight 1 x * waveCurrent (lossClock m (slice t x)) 0 =
      (π^2)⁻¹ * radialWeight 1 x ^ 3 := by
    rw [lossClock_density, lossDen_slice]
    ring
  simp only [rulerReading, weightedCharge, profile, e, integral_const_mul,
    radial_weight_moments.2.1]
  field_simp

/-- Pointwise failure of Gauss's law at every event, with nonzero
coupling. This check is independent of the gauge condition. -/
theorem lossClock_gauss (hq : q ≠ 0) (m t : ℝ) (x : Space) :
    ∑ i : Fin 3, pd (fun y => strength (lossPotential q) i.succ 0 (slice t y)) i x ≠
      -(q * waveCurrent (lossClock m (slice t x)) 0) := by
  have e (i : Fin 3) : pd (fun _ => 0) i x = 0 := by simp [pd]
  simp only [loss_electric hq, e, Finset.sum_const_zero]
  exact Ne.symm (neg_ne_zero.mpr (mul_ne_zero hq (lossClock_density_pos m _).ne'))

theorem lossClock_not_self (hq : q ≠ 0) (m : ℝ) :
    ¬ MaxwellSource q (lossPotential q) (lossClock m) :=
  fun h => lossClock_gauss hq m 0 0 (gauss_slice h (lossPotential_smooth hq) 0 0)

end Zitter.SelfField
