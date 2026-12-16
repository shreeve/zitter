/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Schwinger
import Zitter.MomentCeiling

/-!
# Comparing the stationary self-field bound with the one-loop coefficient

Use the same positive coupling α and compare magnitudes in Dirac magnetons.
This compares two specified calculations. It is not an error bound on
higher-order QED. The comparison uses no input from magnetic measurements.
-/

noncomputable section
namespace Zitter.Vertex
open Real Filter Topology SelfField
open scoped RealInnerProductSpace

variable {m α : ℝ}

/-- A uniform factor, independent of the experimental magnetic moment.
The classical number α²/2 bounds the upward excess under the hypotheses
of Balance.moment_ceiling. -/
theorem schwinger_separation (hα : 0 < α) (ha : α ≤ 1 / 137) :
    43 * (α^2/2) < α / (2*π) := by
  rw [lt_div_iff₀ (by positivity)]
  have small : 43 * α * π < 1 := by
    have e := mul_le_mul_of_nonneg_right ha pi_pos.le
    linarith [pi_lt_d2]
  linarith [mul_lt_mul_of_pos_left small hα]

/-- Use the very same stationary balance, pair, spin and moment hypotheses
as the classical bound. If a is the one-loop Pauli limit, it exceeds
43 times any upward classical correction in this class. This statement
does not assume the existence of a localized self-consistent wave. -/
theorem classical_vs_quantum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ b t v : H} {ω J s M D a : ℝ} (d : Balance ψ b t v m α ω) (hm : 0 < m)
    (hα : 0 < α) (ha : α ≤ 1 / 137)
    (pair : 2 * ⟪ψ, v⟫ ^ 2 ≤ α ^ 2 * ‖t‖ ^ 2)
    (angular : |J| ≤ 1 / 2) (spin : |s| ≤ 1)
    (corr : 2 * D ^ 2 ≤ 1 - ⟪ψ, b⟫ ^ 2) (moment : ω * M = J + s / 2 + α * D)
    (limit : Tendsto (fun z : ℝ => vertexIntegral γhatUp m (4*π*α) 0
      (breit m (-z)) (breit m z)) (𝓝[>] 0) (𝓝 a)) :
    43 * max 0 (m * |M| - 1) < a := by
  rw [(schwinger_iff hm α a).mp limit]
  have bd := (d.moment_ceiling hm hα ha pair angular spin corr moment).2.1
  have up : max 0 (m * |M| - 1) ≤ α^2 / 2 :=
    max_le (by positivity) (by linarith)
  exact (mul_le_mul_of_nonneg_left up (by norm_num : (0:ℝ) ≤ 43)).trans_lt
    (schwinger_separation hα ha)

/-- An independent numerical test, with external intervals given by the 2020
rubidium recoil inverse coupling R and 2023 magnetic excess a. Each interval
uses one quoted uncertainty as a sensitivity range. The one-loop prediction
overshoots the measured excess by 0.151 to 0.152 percent. -/
theorem schwinger_test {R a : ℝ}
    (hr : R ∈ Set.Icc 137.035999195 137.035999217)
    (ha : a ∈ Set.Icc 0.00115965218046 0.00115965218072) :
    0.001161409731 < (1/R) / (2*π) ∧ (1/R) / (2*π) < 0.001161409733 ∧
    1.00151 * a < (1/R) / (2*π) ∧ (1/R) / (2*π) < 1.00152 * a := by
  have pos : 0 < R := by linarith [hr.1]
  have lower : 0.001161409731 < (1/R) / (2*π) := by
    rw [div_div, lt_div_iff₀ (by positivity)]
    linarith [mul_le_mul hr.2 pi_lt_d20.le pi_pos.le (by norm_num)]
  have upper : (1/R) / (2*π) < 0.001161409733 := by
    rw [div_div, div_lt_iff₀ (by positivity)]
    linarith [mul_le_mul hr.1 pi_gt_d20.le (by norm_num) pos.le]
  exact ⟨lower, upper, by linarith [ha.2], by linarith [ha.1]⟩

end Zitter.Vertex
