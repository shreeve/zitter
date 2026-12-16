/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Screening
import Zitter.PairMoment

/-!
# A ceiling on the stationary classical current moment

In units ħ = c = 1, let M = ∫ (x × j)₃ dx. The classical moment is qM/2.
In units |q|/(2m) its magnitude is m|M|. The result also holds if the
reference mass is the magnitude of the reduced stationary energy. This
comparison makes no claim about radiative corrections in quantum theory.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory CorrelationCircle
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ψ b t v : H} {m g ω : ℝ}

/-- Coupling-dependent bounds on the scalar defect and frequency
shift. The proof uses only the coarse, unscreened potential estimate. -/
theorem Balance.quadratic_bounds (d : Balance ψ b t v m g ω) (hm : 0 < m)
    (h0 : 0 < g) (hg : g ≤ 1 / 137)
    (pair : 2 * ⟪ψ, v⟫ ^ 2 ≤ g ^ 2 * ‖t‖ ^ 2) :
    1 - ⟪ψ, b⟫^2 < 2/15*g^2 ∧ (1 - 21/100*g^2)*m < |ω| := by
  have hp := sq_pos_of_pos d.kinetic
  have h := d.momentum_sq hm (by linarith) pair
  have b₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 135/137)
    (by linarith : (135:ℝ)/137 ≤ 1 - 2*g) 2
  have p : ‖t‖^2 < 129/1000*g^2*m^2 := by
    linarith [mul_le_mul_of_nonneg_right b₁ hp.le]
  constructor
  · have b₂ := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + 2*g)
      (by linarith : 1 + 2*g ≤ (139:ℝ)/137) 2
    apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos hm)).mp
    linarith [d.scalar_defect, mul_le_mul_of_nonneg_right b₂ hp.le]
  · have gap : (1 - 2/5*g^2)*m^2 < ω^2 := by
      linarith [(d.gap_bound hg).2]
    have b₂ : g^2 < 1/100 := by nlinarith
    have s : ((1 - 21/100*g^2)*m)^2 < ω^2 := by
      linarith [mul_lt_mul_of_pos_right b₂ (by positivity : 0 < g^2*m^2)]
    nlinarith [sq_abs ω, abs_nonneg ω]

private theorem moment_arithmetic {J s M D : ℝ}
    (h0 : 0 < g) (hg : g ≤ 1 / 137)
    (freq : (1 - 21 / 100 * g ^ 2) * m < |ω|)
    (corr : 2 * D ^ 2 < 2 / 15 * g ^ 2)
    (angular : |J| ≤ 1 / 2) (spin : |s| ≤ 1)
    (moment : ω * M = J + s / 2 + g * D) :
    m * |M| < 1 + g^2/2 := by
  have hD : |D| < 4/15*g := by nlinarith [sq_abs D, abs_nonneg D]
  have small : g^2 < 1/100 := by nlinarith
  have left : |ω| * |M| < 1 + 4/15*g^2 := by
    rw [← abs_mul, moment]
    have h := (abs_add_le (J + s/2) (g*D)).trans
      (add_le_add_left (abs_add_le J (s/2)) _)
    rw [abs_div, abs_mul, abs_of_pos h0, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
    linarith [mul_lt_mul_of_pos_left hD h0]
  apply (mul_lt_mul_iff_right₀ (by linarith : 0 < 1 - 21/100*g^2)).mp
  linarith [mul_le_mul_of_nonneg_right freq.le (abs_nonneg M),
    mul_lt_mul_of_pos_right small (sq_pos_of_pos h0), sq_pos_of_pos h0]

/-- For spin projection of magnitude at most 1/2 the current moment in units
of the Bohr magneton has at most a quadratic upward correction. D is the
self-field correction, bounded by moment_cancellation and the Fierz identity.
The formula for M comes from moment_identity. The last inequality is a
conservative rational comparison, independent of the measured moment. -/
theorem Balance.moment_ceiling (d : Balance ψ b t v m g ω) (hm : 0 < m)
    (h0 : 0 < g) (hg : g ≤ 1 / 137)
    (pair : 2 * ⟪ψ, v⟫ ^ 2 ≤ g ^ 2 * ‖t‖ ^ 2)
    {J s M D : ℝ} (angular : |J| ≤ 1 / 2) (spin : |s| ≤ 1)
    (corr : 2 * D ^ 2 ≤ 1 - ⟪ψ, b⟫ ^ 2) (moment : ω * M = J + s / 2 + g * D) :
    |m * ⟪ψ, b⟫| * |M| ≤ m * |M| ∧ m * |M| < 1 + g^2/2 ∧
    1 + g^2/2 < 1000027/1000000 := by
  obtain ⟨hs, hw⟩ := d.quadratic_bounds hm h0 hg pair
  have h := abs_real_inner_le_norm ψ b
  rw [d.unit, d.beta, one_mul] at h
  rw [abs_mul m, abs_of_pos hm]
  exact ⟨mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hm.le h) (abs_nonneg _),
    moment_arithmetic h0 hg hw (corr.trans_lt hs) angular spin moment,
    by nlinarith [pow_le_pow_left₀ h0.le hg 2]⟩

end Zitter.SelfField
