/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TauRatio
import Zitter.LeptonRuler

/-!
# A control using the empirical Koide relation

Assume its heavy branch, equal weak couplings and the tree phase law.
The ratio R is the only measured input to the resulting band.
The tau mass and branching fractions are absent from the hypotheses.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real


private theorem koide_log {x : ℝ} (hx : x ∈ Icc 0.003534 0.003537) :
    log x ∈ Icc (-5.7) (-5.6) := by
  have hp : 0 < x := by linarith [hx.1]
  have hh : exp 5.6 ≤ x⁻¹ := by
    apply le_of_pow_le_pow_left₀ (show (10 : ℕ) ≠ 0 by decide) (by positivity)
    rw [← exp_natCast_mul, inv_pow]
    calc
      _ = (exp 1) ^ 56 := by rw [← exp_natCast_mul]; norm_num
      _ ≤ (2.7183 : ℝ) ^ 56 := pow_le_pow_left₀ (by positivity) (by linarith [exp_one_lt_d9]) _
      _ ≤ ((0.003537 : ℝ) ^ 10)⁻¹ := by norm_num
      _ ≤ _ := by gcongr; exact hx.2
  have hh' : x⁻¹ ≤ exp 5.7 := by
    apply le_of_pow_le_pow_left₀ (show (10 : ℕ) ≠ 0 by decide) (by positivity)
    rw [← exp_natCast_mul, inv_pow]
    calc
      _ ≤ ((0.003534 : ℝ) ^ 10)⁻¹ := by gcongr; exact hx.1
      _ ≤ (2.7182 : ℝ) ^ 57 := by norm_num
      _ ≤ (exp 1) ^ 57 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = _ := by rw [← exp_natCast_mul]; norm_num
  rw [← Real.le_log_iff_exp_le (by positivity), Real.log_inv] at hh
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_inv] at hh'
  constructor <;> linarith

private theorem koide_rate {x y : ℝ} (hx : x ∈ Icc 0.003534 0.003537)
    (hy : y ∈ Ioc 0 0.0000001) :
    tauPhase x / tauPhase y ∈ Ioo 0.9725 0.9726 := by
  have hp : 0 < x := by linarith [hx.1]
  have hh := koide_log hx
  have h1 := mul_le_mul (pow_le_pow_left₀ (by norm_num) hx.1 2)
    (show 5.6 ≤ -log x by linarith [hh.2]) (by norm_num) (by positivity)
  have h2 := mul_le_mul (pow_le_pow_left₀ hp.le hx.2 2)
    (show -log x ≤ 5.7 by linarith [hh.1]) (by linarith [hh.2]) (by norm_num)
  have h3 : 0.97254 < tauPhase x := by
    unfold tauPhase
    linarith [hx.2, pow_le_pow_left₀ hp.le hx.2 4, show 0 < x ^ 3 by positivity]
  have h4 : tauPhase x < 0.97259 := by
    unfold tauPhase
    linarith [hx.1, pow_le_pow_left₀ hp.le hx.2 3, show 0 < x ^ 4 by positivity]
  obtain ⟨h5, h6⟩ := tau_phase_bounds hy.1 (by linarith [hy.2])
  have h7 : 0 < tauPhase y := by linarith [hy.2]
  exact ⟨(lt_div_iff₀ h7).mpr (by linarith), (div_lt_iff₀ h7).mpr (by linarith [hy.2])⟩

/-- A deliberately coarse enclosure of the empirical control's
prediction. v and w denote the muon and tau square-root mass ratios. -/
theorem tau_ratio_koide {v w R : ℝ} (hr : R ∈ Icc 206.76 206.77)
    (hv : 1 ≤ v) (hw : v ≤ w) (he : v ^ 2 = R)
    (hk : 3 * (1 ^ 2 + v ^ 2 + w ^ 2) = 2 * (1 + v + w) ^ 2) :
    tauPhase ((R / w ^ 2) ^ 2) / tauPhase ((1 / w ^ 2) ^ 2) ∈ Ioo 0.9725 0.9726 := by
  have e := (Spectroscopy.koide_heaviest one_pos hv hw).mp hk
  have ha : 14.379 ≤ v := by nlinarith [hr.1]
  have hb : v ≤ 14.3795 := by nlinarith [hr.2]
  simp only [one_pow, mul_one] at e
  have h1 : 28.21 ≤ √(3 * (1 + 4 * v + v ^ 2)) :=
    Real.le_sqrt_of_sq_le (by linarith only [ha, he, hr.1])
  have h2 : √(3 * (1 + 4 * v + v ^ 2)) ≤ 28.212 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hb, he, hr.2]⟩
  have h3 : 3477.2 ≤ w ^ 2 := by
    have h3' : 58.968 ≤ w := by linarith only [e, ha, h1]
    nlinarith
  have h4 : w ^ 2 ≤ 3477.7 := by
    have h4' : w ≤ 58.971 := by linarith only [e, hb, h2]
    nlinarith
  have hp : 0 < w := by linarith
  have hR : 0 < R := by linarith [hr.1]
  apply koide_rate
  · constructor
    · exact le_trans (by norm_num : (0.003534 : ℝ) ≤ (206.76 / 3477.7) ^ 2)
        (by gcongr; exact hr.1)
    · exact le_trans (by gcongr; exact hr.2)
        (by norm_num : (206.77 / 3477.2 : ℝ) ^ 2 ≤ 0.003537)
  · exact ⟨by positivity, le_trans (by gcongr)
      (by norm_num : (1 / 3477.2 : ℝ) ^ 2 ≤ 0.0000001)⟩

end Zitter.MassScale
