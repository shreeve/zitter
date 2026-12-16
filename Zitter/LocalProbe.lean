/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BalancePoint

/-!
# A locally visible clock with zero integrated dipole

The observable is the signed velocity along the unit Hopf direction.
Its use as a reading requires positive density. The explicit family
satisfies this at every event, even if one of its two sectors vanishes.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

open Real

/-- Component of j/ρ along N/R. The denominator is nonzero at
positive density. The zero column gives the default value zero. -/
def hopfSpeed (u : Col) (x : Spacetime) : ℝ :=
  (∑ i : Fin 3, lossAxis x i.succ * waveCurrent u i.succ) / (lossDen x * waveCurrent u 0)

theorem hopfSpeed_eq {u : Col} {b : ℝ} (h : waveCurrent u 0 ≠ 0)
    (e : ∀ i : Fin 3, waveCurrent u i.succ =
      b * waveCurrent u 0 * lossAxis x i.succ / lossDen x) : hopfSpeed u x = b := by
  have k (i : Fin 3) :
      lossAxis x i.succ * waveCurrent u i.succ =
        b * waveCurrent u 0 / lossDen x * lossAxis x i.succ ^ 2 := by rw [e]; ring
  simp only [hopfSpeed, k, ← Finset.mul_sum, lossAxis_length]
  have p := lossDen_pos x
  field_simp

theorem rotatedPair_density_pos (m θ : ℝ) (x : Spacetime) :
    0 < waveCurrent (rotatedPair m θ x) 0 := by
  rw [rotatedPair_density]
  exact lossClock_density_pos _ _

theorem rotatedPair_at_balance (m θ t : ℝ) :
    let x := slice t balancePoint
    hopfSpeed (rotatedPair m θ x) x = -(cos (2*θ) * cos (2*m*t)) :=
  hopfSpeed_eq (rotatedPair_density_pos _ _ _).ne' (rotatedPair_current m θ t)

theorem rotatedPair_examples (m : ℝ) :
    let x := slice 0 balancePoint
    hopfSpeed 0 x = 0 ∧ hopfSpeed (rotatedPair m 0 x) x = -1 ∧
      hopfSpeed (rotatedPair m (π/4) x) x = 0 ∧
      (∀ t, (∫ y, dipoleDensity (rotatedPair m 0) t y) = 0) ∧
      (∫ y, dipoleDensity (rotatedPair m (π/4)) 0 y) = -1/3 := by
  have k : 2 * (π/4) = π/2 := by ring
  dsimp only
  rw [rotatedPair_at_balance, rotatedPair_at_balance, rotatedPair_dipole, k]
  simp [rotatedPair_dipole, hopfSpeed, waveCurrent]
  ring

theorem rotatedPair_signal (m θ t : ℝ) :
    let x := slice t balancePoint
    let D := ∫ y, dipoleDensity (rotatedPair m θ) t y
    hopfSpeed (rotatedPair m θ x) x ^ 2 + (3 * D) ^ 2 = cos (2*m*t) ^ 2 := by
  dsimp only
  rw [rotatedPair_at_balance, rotatedPair_dipole]
  linear_combination cos (2*m*t)^2 * sin_sq_add_cos_sq (2*θ)

theorem rotatedPair_readout (m θ : ℝ) (x : Spacetime) :
    ∀ i j, clockSignal (rotatedPair m θ) x i j =
      m • clockArm (rotatedPair m θ x) i j := by
  have nz : rotatedPair m θ x ≠ 0 := by
    intro e
    have h := rotatedPair_density_pos m θ x
    simp [e, density_sum_sq] at h
  apply (clock_readout_iff ((rotatedPair_smooth m θ).of_le (by decide)) nz 1 m
    (hopfPotential 1 5)).mpr
  exact ⟨0, by rw [rotatedPair, hopfMix_rate, zero_smul, zero_add]⟩

theorem hidden_clock (m t : ℝ) :
    let ψ := rotatedPair m 0
    let x := slice t balancePoint
    (∫ y, dipoleDensity ψ t y) = 0 ∧ (∃ i j, clockArm (ψ x) i j ≠ 0) ∧
      (∀ i j, clockSignal ψ x i j = m • clockArm (ψ x) i j) ∧
      hopfSpeed (ψ x) x = -cos (2*m*t) := by
  refine ⟨(rotatedPair_examples m).2.2.2.1 t, overlap_visible ?_,
    rotatedPair_readout _ _ _, ?_⟩
  · rw [rotatedPair_overlap_at]
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr
      (by rw [mul_zero, cos_zero]; have := lossClock_density_pos m (slice t balancePoint)
          positivity))
  simp only [rotatedPair_at_balance, mul_zero, cos_zero, one_mul]

end Zitter.SelfField
