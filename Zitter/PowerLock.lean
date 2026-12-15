/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RingPower

/-!
# Equality on a moving field line up to one phase

If the difference of two exponents matches the mass frequency,
then a single phase, the same along the entire moving fibre,
relates the column to one reference column at that event.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

open Polynomial CorrelationCircle
private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {k n i j : ℕ} {x : Spacetime} {q m ω t : ℝ} {c d z u v : ℂ}

theorem locked_loss_column (lock : massTurn v m (x 0) = u) :
    lossWave m u v x = helixPhase (-m) (x 0) • lossWave 0 u u x := by
  have e : helixPhase (-m) (x 0) * u = helixPhase m (x 0) * v := by
    rw [← lock,massTurn,helixPhase,helixPhase,mul_left_comm,← Complex.exp_add,mul_comm v]
    congr 2
    push_cast
    ring
  simp only [lossWave,neg_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_mul,
    ← Complex.coe_smul]
  rw [smul_comm (helixPhase _ _),smul_lossSeed (helixPhase _ _)]
  change _ = (lossFactor x : ℂ) • lossSeed
    (helixPhase (-m) (x 0) * u) (helixPhase (-m) (x 0) * u) x
  conv_rhs => arg 2; arg 2; rw [e]
  rfl

theorem ring_power_lock (hi : i ≤ k) (hj : j ≤ k) (hz : z ≠ 0)
    (hu : hopfU x ≠ 0) (e : hopfRatio x = ringPoint z ω (x 0))
    (freq : 2 * m + i * ω = j * ω) (c : ℂ) :
    massTurn (hopfForm k (C (c/z^j)*X^j) x) m (x 0) =
      hopfForm k (C (c/z^i)*X^i) x := by
  have h : helixPhase (-ω) (x 0) ^ j * helixPhase (2*m) (x 0) =
      helixPhase (-ω) (x 0) ^ i := by
    rw [helixPhase_pow,helixPhase_pow,helixPhase,helixPhase,helixPhase,← Complex.exp_add,
      ← add_mul,← Complex.ofReal_add,← add_mul]
    congr 4
    linarith
  rw [calibrated_power hi hz hu,calibrated_power hj hz hu,e,ringPoint,
    mul_div_cancel_left₀ _ hz,massTurn]
  rw [mul_right_comm,show Complex.exp (↑(2*m*x 0) * Complex.I) =
    helixPhase (2*m) (x 0) from rfl,h]

theorem ring_power_flash (hi : i ≤ k) (hj : j ≤ k) (hz : z ≠ 0) (hc : c ≠ 0)
    (hu : hopfU x ≠ 0) (e : hopfRatio x = ringPoint z ω (x 0))
    (freq : 2 * m + i * ω = j * ω) : NullAt (ringPowerWave k i j z c m) x := by
  have a := ring_power_lock hi hj hz hu e freq c
  unfold NullAt ringPowerWave hopfPair
  apply (lossWave_NullAt _ _ _ _).mpr
  refine ⟨?_,Or.inl a⟩
  rw [calibrated_power hi hz hu,e,ringPoint,mul_div_cancel_left₀ _ hz]
  exact mul_ne_zero (pow_ne_zero _ (helixPhase_ne _ _)) (mul_ne_zero hc (pow_ne_zero _ hu))

theorem ring_power_column (hi : i ≤ k) (hj : j ≤ k) (hz : z ≠ 0)
    (hu : hopfU x ≠ 0) (e : hopfRatio x = ringPoint z ω (x 0))
    (freq : 2 * m + i * ω = j * ω) (c : ℂ) :
    ringPowerWave k i j z c m x =
      (helixPhase (-m) (x 0) * helixPhase (-ω) (x 0) ^ i) •
        lossWave 0 (c * hopfU x ^ k) (c * hopfU x ^ k) x := by
  rw [ringPowerWave,hopfPair,locked_loss_column (ring_power_lock hi hj hz hu e freq c),
    calibrated_power hi hz hu,e,ringPoint,mul_div_cancel_left₀ _ hz,← smul_smul]
  simp only [lossWave,neg_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_mul,
    ← Complex.coe_smul]
  rw [smul_comm (helixPhase (-ω) (x 0) ^ i),smul_lossSeed (helixPhase (-ω) (x 0) ^ i)]

theorem ring_power_current (hi : i ≤ k) (hj : j ≤ k) (hz : z ≠ 0)
    (hu : hopfU x ≠ 0) (e : hopfRatio x = ringPoint z ω (x 0))
    (freq : 2 * m + i * ω = j * ω) (c : ℂ) :
    waveCurrent (ringPowerWave k i j z c m x) =
      waveCurrent (lossWave 0 (c * hopfU x ^ k) (c * hopfU x ^ k) x) := by
  rw [ring_power_column hi hj hz hu e freq]
  funext l
  rw [current_complex_scale,norm_mul,norm_pow,helixPhase_norm,helixPhase_norm,one_pow,
    mul_one,one_pow,one_mul]

end Zitter.SelfField
