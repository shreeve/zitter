/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RotatedPair

/-!
# A local reading when the total dipole cancels

At X = √2 − 1 and Y = Z = 0 the two sphere coordinates
coincide. For the real rotations the normalized local current
is proportional to cos(2θ), while the integrated dipole is
proportional to sin(2θ).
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
/-- An off-axis point at which the unrotated modes agree. -/
def balancePoint : Space := ![√2 - 1, 0, 0]

theorem balancePoint_ne_zero : balancePoint ≠ 0 := by
  intro e
  have h : √2 - 1 = 0 := congrFun e 0
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem balancePoint_coordinates (t : ℝ) :
    hopfU (slice t balancePoint) = hopfV (slice t balancePoint) ∧
    ‖hopfU (slice t balancePoint)‖ ^ 2 = 1/2 ∧
    hopfU (slice t 0) ≠ hopfV (slice t 0) := by
  have h : hopfU (slice t balancePoint) = hopfV (slice t balancePoint) := by
    apply Complex.ext
    · change 2 * (√2 - 1) / lossDen (slice t balancePoint) =
        (2 - lossDen (slice t balancePoint)) / lossDen (slice t balancePoint)
      congr 1
      simp [lossDen, slice, balancePoint]
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    simp [hopfU, hopfV, slice, balancePoint]
  have e := hopf_coordinates (slice t balancePoint)
  rw [← h] at e
  refine ⟨h, by linarith, ?_⟩
  intro k
  have p := congrArg Complex.re k
  norm_num [hopfU, hopfV, slice, lossDen] at p

theorem rotatedPair_overlap_at (m θ t : ℝ) :
    sectorOverlap (rotatedPair m θ (slice t balancePoint)) =
      Complex.exp (↑(2*m*t) * Complex.I) *
        (↑(cos (2*θ) / 2 * waveCurrent (lossClock m (slice t balancePoint)) 0) : ℂ) := by
  let x := slice t balancePoint
  let z := hopfU x
  obtain ⟨h,k,_⟩ := balancePoint_coordinates t
  have n : star z * z = (1:ℂ)/2 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    change ‖z‖ ^ 2 = 1/2 at k
    rw [k]
    push_cast
    rfl
  have e : star (hopfLinear (cos θ) (sin θ) x) *
      hopfLinear (-(sin θ : ℂ)) (cos θ) x = (cos (2*θ) / 2 : ℂ) := by
    change hopfU x = hopfV x at h
    rw [hopfLinear, hopfLinear, ← h, cos_two_mul']
    change star ((cos θ : ℂ)*z + (sin θ : ℂ)*z) * _ = _
    simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
    simp only [Complex.ofReal_sub, Complex.ofReal_pow]
    rw [Complex.star_def] at n
    unfold z at *
    linear_combination ((cos θ : ℂ)^2 - (sin θ : ℂ)^2) * n
  rw [rotatedPair, hopfMix_overlap, e, lossClock_density]
  change Complex.exp (↑(2*m*t) * Complex.I) / _ * _ = _
  push_cast
  ring

theorem rotatedPair_current (m θ t : ℝ) (i : Fin 3) :
    let x := slice t balancePoint
    waveCurrent (rotatedPair m θ x) i.succ =
      -(cos (2*θ) * cos (2*m*t)) * waveCurrent (rotatedPair m θ x) 0 *
        lossAxis x i.succ / lossDen x := by
  intro x
  have k (a b : ℂ) :
      waveCurrent (lossWave m a b x) i.succ =
        -2 * (sectorOverlap (lossWave m a b x)).re * lossAxis x i.succ / lossDen x := by
    rw [loss_current, loss_overlap, Complex.smul_re]
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring
  have h : waveCurrent (rotatedPair m θ x) i.succ =
      -2 * (sectorOverlap (rotatedPair m θ x)).re * lossAxis x i.succ / lossDen x := by
    rw [rotatedPair, hopfMix_apply, k]
  rw [h, rotatedPair_density]
  dsimp only [x]
  rw [rotatedPair_overlap_at, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
    Complex.exp_ofReal_mul_I_re]
  ring

end Zitter.SelfField
