/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ThreeReadings

/-!
# From a calibrated time interval to a mass

The probes are fixed in the dimensionless spatial coordinates of the
field. At length ℓ their physical locations scale by ℓ. The correlation
reads the physical frequency after that rescaling.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

open Real
variable {a b c d : ℂ}

theorem hopfSpeed_smul {k : ℝ} (hk : k ≠ 0) (u : Col) (x : Spacetime) :
    hopfSpeed (k • u) x = hopfSpeed u x := by
  have e (i : Fin 3) :
      lossAxis x i.succ * waveCurrent (k • u) i.succ =
        k^2 * (lossAxis x i.succ * waveCurrent u i.succ) := by
    rw [current_smul, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [hopfSpeed, e, ← Finset.mul_sum]
  rw [current_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm (lossDen x),
    mul_div_mul_left _ _ (pow_ne_zero 2 hk)]

/-- Probe at ℓ times the fixed spatial positions. Here the unscaled
directions N/R must be evaluated at the dimensionless positions. -/
def lengthCorrelation (ψ : Spinor) (ℓ t r : ℝ) : ℝ :=
  threeCorrelation (fun x => ψ (ℓ • x)) (t / ℓ) (r / ℓ)

theorem lengthCorrelation_one (ψ : Spinor) (t r : ℝ) :
    lengthCorrelation ψ 1 t r = threeCorrelation ψ t r := by
  simp [lengthCorrelation]

theorem lengthCorrelation_dilate {k : ℝ} (hk : 0 < k) (ψ : Spinor) (t r : ℝ) :
    lengthCorrelation (dilateWave k ψ) k⁻¹ t r = threeCorrelation ψ (k*t) (k*r) := by
  have h : k * √k ≠ 0 := by positivity
  have e (s : ℝ) : s / k⁻¹ = k * s := by rw [div_inv_eq_mul, mul_comm]
  simp only [lengthCorrelation, threeCorrelation, e, dilateWave, smul_inv_smul₀ hk.ne',
    hopfSpeed_smul h]

theorem lengthCorrelation_unitary (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    {k : ℝ} (hk : 0 < k) (m t r : ℝ) :
    lengthCorrelation (dilateWave k (hopfMix m a b c d)) k⁻¹ t r =
      cos (2*(k*m)*(t-r)) := by
  rw [lengthCorrelation_dilate hk, unitary_correlation h]
  congr 1
  ring

/-- With external time calibration the first orthogonal triple fixes
the positive mass. No mass is predicted without such a scale. -/
theorem correlation_first_zero {C : ℝ → ℝ → ℝ} (hm : 0 < m)
    (e : ∀ t r, C t r = cos (2 * m * (t - r))) (r : ℝ) :
    IsLeast {s : ℝ | 0 < s ∧ C (r+s) r = 0} (π/(4*m)) := by
  constructor
  · refine ⟨by positivity, ?_⟩
    rw [e, add_sub_cancel_left, show 2*m*(π/(4*m)) = π/2 by field_simp; norm_num, cos_pi_div_two]
  rintro s ⟨hs,hc⟩
  rw [e, add_sub_cancel_left] at hc
  by_contra! hp
  have hi := (lt_div_iff₀ (by positivity : 0 < 4*m)).mp hp
  have hl : 0 < 2*m*s := by positivity
  exact (cos_pos_of_mem_Ioo (x := 2*m*s) ⟨by linarith [pi_pos], by linarith⟩).ne' hc

theorem unitary_first_zero (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hm : 0 < m) (r : ℝ) :
    IsLeast {s : ℝ | 0 < s ∧ threeCorrelation (hopfMix m a b c d) (r+s) r = 0}
      (π/(4*m)) := correlation_first_zero hm (unitary_correlation h m) r

theorem unitary_zero_mass (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ) (t r : ℝ) :
    threeCorrelation (hopfMix 0 a b c d) t r = 1 := by
  rw [unitary_correlation h, mul_zero, zero_mul, cos_zero]

theorem unitary_mass_sign (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ) (m t r : ℝ) :
    threeCorrelation (hopfMix (-m) a b c d) t r =
      threeCorrelation (hopfMix m a b c d) t r := by
  rw [unitary_correlation h, unitary_correlation h, mul_neg, neg_mul, cos_neg]

theorem empty_length_readings (ℓ t r : ℝ) : lengthCorrelation 0 ℓ t r = 0 :=
  no_readings _ _

end Zitter.SelfField
