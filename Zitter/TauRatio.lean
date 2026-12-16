/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TauPhase

/-!
# Two model tests and rigorous phase factor bounds

Use electron mass units. R is the muon mass and T the tau mass.
The model comparison is to a common tree-level rate ratio.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {x R T : ℝ}

/-- Uniform physical bounds useful for the light final state. -/
theorem tau_phase_bounds (hx : 0 < x) (hu : x ≤ 1) :
    1 - 8 * x ≤ tauPhase x ∧ tauPhase x ≤ 1 := by
  have hh (z : ℝ) (hz : 0 < z) (h : z ≤ 1) : tauPhase z ≤ 1 + 4 * z := by
    have e := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hz) (sq_nonneg z)
    rw [mul_sub, mul_one, show z ^ 2 * z⁻¹ = z by field_simp] at e
    unfold tauPhase
    linarith [pow_le_pow_of_le_one hz.le h (show 2 ≤ 3 by decide), sq_nonneg z,
      show 0 ≤ z ^ 4 by positivity]
  constructor
  · unfold tauPhase
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (log_nonpos hx.le hu),
      pow_le_pow_of_le_one hx.le hu (show 3 ≤ 4 by decide), show 0 ≤ x ^ 3 by positivity]
  · by_contra! h
    let y := (tauPhase x - 1) / 8
    have hy : 0 < y := by unfold y; linarith
    have hxy : y ≤ x := by unfold y; linarith [hh x hx hu]
    have h1 := (tau_phase_anti hy hxy hu).trans (hh y hy (hxy.trans hu))
    unfold y at h1
    linarith

private theorem light_phase (ht : 200 ≤ T) :
    0.9998 ≤ tauPhase ((1 / T) ^ 2) ∧ tauPhase ((1 / T) ^ 2) ≤ 1 := by
  have ht' : 0 < T := by linarith
  have he : (1 / T) ^ 2 ≤ (1 / 200 : ℝ) ^ 2 := by gcongr
  have h := tau_phase_bounds (by positivity : 0 < (1 / T) ^ 2) (by linarith)
  exact ⟨by linarith [h.1], h.2⟩

/-- The frozen reflected-lattice bound is conservative for both
the numerator and denominator, with no measured tau mass required. -/
theorem tau_ratio_reflection (hr : 200 ≤ R) (ht : T ∈ Icc R (R + 2)) :
    tauPhase ((R / T) ^ 2) / tauPhase ((1 / T) ^ 2) ≤
        tauPhase ((R / (R + 2)) ^ 2) / tauPhase ((1 / R) ^ 2) ∧
    tauPhase ((R / (R + 2)) ^ 2) / tauPhase ((1 / R) ^ 2) < 2 / 10 ^ 9 := by
  have hp : 0 < R := by linarith
  have hp' := hp.trans_le ht.1
  have he : (R / T) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hp').mpr ht.1)
  have hu : (R / (R + 2)) ^ 2 ≤ (R / T) ^ 2 := by gcongr; exact ht.2
  have hu' : (1 / T) ^ 2 ≤ (1 / R) ^ 2 := by gcongr; exact ht.1
  have h0 := (light_phase hr).1
  have h1 := tau_phase_anti (by positivity) hu' (by
    exact pow_le_one₀ (by positivity) ((div_le_one hp).mpr (by linarith)))
  have h2 := tau_phase_anti (by positivity) hu he
  constructor
  · exact div_le_div₀ (tau_phase_nonneg (by positivity) (hu.trans he)) h2 (by linarith) h1
  · let x := (R / (R + 2)) ^ 2
    have h3 : 0.98 ≤ x := by
      have e : 100 / 101 ≤ R / (R + 2) := by rw [le_div_iff₀ (by positivity)]; linarith
      exact le_trans (by norm_num : (0.98 : ℝ) ≤ (100 / 101) ^ 2)
        (pow_le_pow_left₀ (by norm_num) e 2)
    have h4 : x ≤ 1 := hu.trans he
    have h5 := (tau_phase_threshold (by linarith) h4).2
    have h6 := mul_le_mul_of_nonneg_right h3 (tau_phase_nonneg (by linarith) h4)
    have h7 : (1 - x) ^ 5 ≤ (0.02 : ℝ) ^ 5 := by gcongr; linarith
    rw [div_lt_iff₀ (by linarith)]
    change tauPhase x < _
    linarith

/-- Equal logarithmic spacing places the tree ratio above 0.9998. -/
theorem tau_ratio_logarithmic (hr : 200 ≤ R) (ht : T = R ^ 2) :
    0.9998 ≤ tauPhase ((R / T) ^ 2) / tauPhase ((1 / T) ^ 2) := by
  have hp : 0 < R := by linarith
  have he : R / T = 1 / R := by rw [ht]; field_simp
  have hh := light_phase (show 200 ≤ T by nlinarith)
  rw [he, le_div_iff₀ (by linarith [hh.1])]
  linarith [hh.2, (light_phase hr).1]

end Zitter.MassScale
