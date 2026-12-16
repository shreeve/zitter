/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Screening
import Zitter.DiracGreen

/-!
# A density ceiling at the electron coupling

The screened norm, the mass gap, and the Green kernel estimate give a
uniform bound. The probability in any region is controlled by its volume.
There is no assumption of spherical symmetry.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory
open scoped RealInnerProductSpace

private abbrev Space := EuclideanSpace ℝ (Fin 3)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ψ b t v : H} {m g ω κ : ℝ}

private theorem fourth_root {p q : ℝ} (hq : 0 ≤ q) (h : 2 * p ^ 4 ≤ q ^ 4) :
    p ≤ 27/32 * q := by
  by_contra! bad
  have e := pow_lt_pow_left₀ bad (by positivity) (by decide : (4:ℕ) ≠ 0)
  linarith [pow_nonneg hq 4]

/-- At g ≤ 1/137 the dimensionless ratio of the inverse decay length
to rms momentum lies between 1.7 and 1.8. Both are strictly positive. -/
theorem Balance.inverse_length (d : Balance ψ b t v m g ω) (hg : g ≤ 1 / 137)
    (hk : 0 ≤ κ) (gap : κ ^ 2 = m ^ 2 - ω ^ 2) :
    17/10 * ‖t‖ < κ ∧ κ < 18/10 * ‖t‖ := by
  obtain ⟨a, b⟩ := d.gap_bound hg
  constructor <;> nlinarith [d.kinetic, sq_pos_of_pos d.kinetic]

private theorem peak_arithmetic {P V ρ : ℝ} (hm : 0 < m) (hp : 0 < P) (hv : 0 ≤ V)
    (hr : 0 ≤ ρ) (h0 : 0 ≤ g) (hg : g ≤ 1 / 137)
    (momentum : 145800 * P ^ 2 < m ^ 2)
    (screen : 2 * V ^ 4 ≤ g ^ 4 * P ^ 4)
    (length : 17 / 10 * P < κ ∧ κ < 18 / 10 * P)
    (localEstimate : 8 * Real.pi * κ * ρ ≤ ((2 * m + κ) * V + 4 * g * P ^ 2) ^ 2) :
    200000000 * Real.pi * ρ < 6 * m^3 := by
  have p : 381 * P < m := by nlinarith [sq_pos_of_pos hp]
  have k : 0 < κ := by linarith [length.1]
  rw [← mul_pow] at screen
  have v : V ≤ 27/(32*137) * P := by
    linarith [fourth_root (mul_nonneg h0 hp.le) screen, mul_le_mul_of_nonneg_right hg hp.le]
  have coeff : (2*m + κ) * V + 4*g*P^2 ≤ 341/(200*137) * m * P := by
    linarith [mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ 2*m + κ),
      mul_le_mul_of_nonneg_right hg (sq_nonneg P), mul_le_mul_of_nonneg_right length.2.le hp.le,
      mul_le_mul_of_nonneg_right p.le hp.le, sq_nonneg P]
  have h := localEstimate.trans (pow_le_pow_left₀ (by positivity) coeff 2)
  apply (mul_lt_mul_iff_right₀ hp).mp
  linarith [mul_le_mul_of_nonneg_right length.1.le
    (by positivity : 0 ≤ Real.pi * ρ), mul_lt_mul_of_pos_right p
    (by positivity : 0 < m^2*P), show 0 < m^3*P by positivity]

/-- Uniform density estimate at one point. The Green representation and
Hardy estimate enter via green_density. Neither normalization of a point
value nor a lower bound on density at the centre is required. -/
theorem Balance.electron_peak (d : Balance ψ b t v m g ω) (hm : 0 < m)
    (h0 : 0 ≤ g) (hg : g ≤ 1 / 137)
    (pair : 2 * ⟪ψ, v⟫ ^ 2 ≤ g ^ 2 * ‖t‖ ^ 2)
    (screen : 2 * ‖v‖ ^ 4 ≤ g ^ 4 * ‖t‖ ^ 4)
    (hk : 0 ≤ κ) (gap : κ ^ 2 = m ^ 2 - ω ^ 2) {ρ : ℝ} (hr : 0 ≤ ρ)
    (localEstimate : 8 * Real.pi * κ * ρ ≤ ((2 * m + κ) * ‖v‖ + 4 * g * ‖t‖ ^ 2) ^ 2) :
    200000000 * Real.pi * ρ < 6 * m^3 :=
  peak_arithmetic hm d.kinetic (norm_nonneg _) hr h0 hg
    (d.electron_bounds hm h0 hg pair).1 screen (d.inverse_length hg hk gap) localEstimate

/-- In a ball of radius 1/(2m), at most five billionths of the charge.
For a ball of any radius R the same estimate scales as R³. -/
theorem peak_ball (ρ : Space → ℝ) (hi : Integrable ρ) (x : Space) {m R : ℝ} (hR : 0 ≤ R)
    (hp : ∀ᵐ y, 200000000 * Real.pi * ρ y < 6 * m ^ 3) :
    (∫ y in Metric.ball x R, ρ y) ≤ (2*m*R)^3 / 200000000 := by
  have hp' := Real.pi_pos
  have h := integral_mono_ae ((hi.const_mul (200000000 * Real.pi)).integrableOn
      (s := Metric.ball x R)) (integrableOn_const (C := 6*m^3) measure_ball_lt_top.ne)
      ((ae_restrict_of_ae hp).mono fun _ h => h.le)
  rw [integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real,
    EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR, ENNReal.toReal_ofReal (by positivity)] at h
  apply (mul_le_mul_iff_right₀ hp').mp
  linarith

end Zitter.SelfField
