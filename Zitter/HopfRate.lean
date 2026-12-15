/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CurrentSteps

/-!
# Signed speed and causal character on a field line

The temporal part of the normalized current is one. The spatial
part is along the unit Hopf direction and has signed speed given
by the real projection of the rotating complex amplitude.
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
variable {k : ℕ} {j : Fin 4} {u v z : ℂ}

variable {σ γ : ℝ → Spacetime} {s : ℝ}

theorem currentRate_eq {v : Col} (h : waveCurrent v 0 ≠ 0)
    (e : ∀ i : Fin 3, waveCurrent v i.succ =
      s * waveCurrent v 0 * lossAxis x i.succ / lossDen x) :
    currentRate v = basis 0 + s • hopfUnit x := by
  funext i
  cases i using Fin.cases with
  | zero => rw [currentRate_time h]; simp [basis, hopfUnit_zero]
  | succ i =>
    have b : basis 0 i.succ = 0 := by simp [basis]
    simp only [currentRate, hopfUnit, Pi.smul_apply, Pi.add_apply, smul_eq_mul, e, b, zero_add]
    field_simp

theorem hopf_rate_components {v : Col} (h : waveCurrent v 0 ≠ 0)
    (e : currentRate v = basis 0 + s • hopfUnit x) (i : Fin 3) :
    waveCurrent v i.succ = s * waveCurrent v 0 * lossAxis x i.succ / lossDen x := by
  have b := congrFun e i.succ
  simp only [currentRate, hopfUnit, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    show basis 0 i.succ = 0 by simp [basis], zero_add] at b
  rw [← mul_inv_cancel_left₀ h (waveCurrent v i.succ), b]
  ring

theorem hopf_rate_reading {v : Col} (h : waveCurrent v 0 ≠ 0)
    (e : currentRate v = basis 0 + s • hopfUnit x) :
    hopfSpeed v x = s := hopfSpeed_eq h (hopf_rate_components h e)

theorem hopf_rate_square {v : Col} (h : waveCurrent v 0 ≠ 0)
    (e : currentRate v = basis 0 + s • hopfUnit x) :
    Q (waveCurrent v) = waveCurrent v 0 ^ 2 * (1 - s^2) := by
  have k (i : Fin 3) : waveCurrent v i.succ ^ 2 =
      (s * waveCurrent v 0)^2 * hopfUnit x i.succ ^ 2 := by
    rw [hopf_rate_components h e]
    simp only [hopfUnit, Pi.smul_apply, smul_eq_mul]
    ring
  have a := k 0
  have b := k 1
  have c := k 2
  have d := hopfUnit_length x
  rw [Fin.sum_univ_three] at d
  simp only [Fin.reduceSucc] at a b c d
  rw [Q_apply]
  linear_combination -a - b - c - (s * waveCurrent v 0)^2 * d

theorem hopf_flip_rate {v : Col} (h : waveCurrent v 0 ≠ 0)
    (e : currentRate (sectorFlip v) = basis 0 + s • hopfUnit x) :
    currentRate v = basis 0 + (-s) • hopfUnit x := by
  apply currentRate_eq h
  intro i
  have k := hopf_rate_components ((flip_density v).trans_ne h) e i
  rw [flip_flow, flip_density] at k
  rw [neg_eq_iff_eq_neg.mp k]
  ring

/-- Complex rotation whose real part will be the signed speed.
The coefficient may vanish, including for a purely upper-sector wave. -/
def massTurn (u : ℂ) (m s : ℝ) := u * Complex.exp (↑(2*m*s) * Complex.I)

theorem massTurn_norm (u : ℂ) (m s : ℝ) : ‖massTurn u m s‖ = ‖u‖ := by
  rw [massTurn, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem massTurn_examples (m s : ℝ) :
    massTurn 0 m s = 0 ∧ massTurn 1 m 0 = 1 ∧ massTurn 1 1 (π/4) = Complex.I := by
  simp [massTurn, show 2*(π/4) = π/2 by ring]

theorem lossWave_rate (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≠ 0) (m : ℝ) (x : Spacetime) :
    currentRate (lossWave m u v x) =
      basis 0 + (massTurn (-2 * star u * v / ↑(‖u‖^2 + ‖v‖^2)) m (x 0)).re • hopfUnit x := by
  have d := (lossDen_pos x).ne'
  apply currentRate_eq
  · rw [loss_density]
    exact mul_ne_zero h (pow_ne_zero _ (inv_ne_zero d))
  intro i
  rw [massTurn, div_mul_eq_mul_div, show -2 * star u * v * Complex.exp (↑(2*m*x 0) *
      Complex.I) = ↑(-2:ℝ) * (star u * v * Complex.exp (↑(2*m*x 0) * Complex.I)) by
    push_cast; ring]
  rw [Complex.div_ofReal_re, Complex.re_ofReal_mul, loss_current, loss_density]
  field_simp

end Zitter.SelfField
