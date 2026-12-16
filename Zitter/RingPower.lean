/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PowerCharge
import Zitter.ReturnMass

/-!
# Powers calibrated on a moving fibre

Calibrate each monomial by its value at a nonzero initial ratio z.
At degree k the allowed exponents are 0 through k. The total charge
depends on the two exponents even when the moving detector sees the
same spinor up to a phase.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

open Polynomial CorrelationCircle
private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {k n i j : ℕ} {x : Spacetime} {q m ω t : ℝ} {c d z u v : ℂ}

/-- Weight for one power normalized to value one at z, supported only
in degrees up to k. For a positive exponent the coefficient at z=0
is defined to be zero. The locking results exclude that label. -/
def ringWeight (k i : ℕ) (z : ℂ) : ℝ :=
  if i ≤ k then monomialWeight (k-i) i / (‖z‖ ^ 2) ^ i else 0

/-- Two calibrated powers. The coefficient c is common to both sectors.
A lock requires z and c nonzero and 2m = (j-i)ω. -/
def ringPowerWave (k i j : ℕ) (z c : ℂ) (m : ℝ) : Spinor :=
  hopfPair k (C (c/z^i) * X^i) (C (c/z^j) * X^j) m

theorem ringWeight_pos (hi : i ≤ k) (hz : z ≠ 0) : 0 < ringWeight k i z := by
  rw [ringWeight,ite_eq_left hi]
  exact div_pos (monomialWeight_pos _ _) (by positivity)

theorem ringWeight_examples :
    ringWeight 2 2 0 = 0 ∧ ringWeight 2 3 1 = 0 ∧
      ringWeight 2 0 0 = π^2/5 ∧ 0 < ringWeight 2 2 1 := by
  refine ⟨?_,?_,?_,ringWeight_pos le_rfl one_ne_zero⟩ <;>
    norm_num [ringWeight,monomialWeight_quadratic.1]

theorem ringPowerWave_equations (hi : i ≤ k) (hj : j ≤ k) (hq : q ≠ 0) (z c : ℂ) (m : ℝ) :
    let ψ := ringPowerWave k i j z c m
    ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q (3+2*k)) ψ ∧
      ∀ x, spatialAction q (hopfPotential q (3+2*k)) ψ x = 0 := by
  have a := power_degree hi (c/z^i)
  have b := power_degree hj (c/z^j)
  exact ⟨hopfPair_smooth a b m,hopfPair_dirac hq a b m,hopfPair_zero hq a b m⟩

theorem ringPowerWave_charge (hi : i ≤ k) (hj : j ≤ k) (z c : ℂ) (m t : ℝ) :
    chargeAt (ringPowerWave k i j z c m) t =
      ‖c‖^2 * (ringWeight k i z + ringWeight k j z) := by
  rw [ringPowerWave,hopfPair_power_charge hi hj,ringWeight,ringWeight,ite_eq_left hi,ite_eq_left hj]
  simp only [norm_div,norm_pow,div_pow,← pow_mul,mul_comm i 2,mul_comm j 2]
  ring

theorem ringPowerWave_examples (m t : ℝ) :
    chargeAt (ringPowerWave 2 0 1 2 0 m) t = 0 ∧
      0 < chargeAt (ringPowerWave 2 0 1 2 1 m) t := by
  have h := ringPowerWave_charge (k:=2) (i:=0) (j:=1) (by decide) (by decide) 2
  rw [h,h]
  have a : (2:ℂ) ≠ 0 := two_ne_zero
  have b := ringWeight_pos (k:=2) (i:=0) (by decide) a
  have d := ringWeight_pos (k:=2) (i:=1) (by decide) a
  simp [add_pos b d]

theorem calibrated_power (hi : i ≤ k) (hz : z ≠ 0) (hu : hopfU x ≠ 0) (c : ℂ) :
    hopfForm k (C (c/z^i)*X^i) x = (hopfRatio x / z)^i * (c * hopfU x ^ k) := by
  rw [hopfForm_apply (power_degree hi _) hu,eval_mul,eval_C,eval_pow,eval_X,div_pow]
  field_simp

/-- The power amplitude has the same modulus on the whole torus.
The charge density is stationary, including away from the flash. -/
theorem ringPowerWave_density (hi : i ≤ k) (hj : j ≤ k) (hz : z ≠ 0)
    (hu : hopfU x ≠ 0) (e : ‖hopfRatio x‖ = ‖z‖) (c : ℂ) (m : ℝ) :
    waveCurrent (ringPowerWave k i j z c m x) 0 =
      2 * ‖c * hopfU x ^ k‖ ^ 2 * (lossDen x)⁻¹ ^ 2 := by
  have d : ‖hopfRatio x / z‖ = 1 := by rw [norm_div,e,div_self (norm_ne_zero_iff.mpr hz)]
  rw [ringPowerWave,hopfPair_density,calibrated_power hi hz hu,calibrated_power hj hz hu]
  simp only [norm_mul,norm_pow,d,one_pow,one_mul,two_mul]

end Zitter.SelfField
