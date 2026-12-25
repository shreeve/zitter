/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPhaseAway

/-!
# Decay at infinity and the two radial Dirac equations
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k E e z r x y a b s t u : ℝ} {V F G P Q : ℝ → ℝ}

theorem phase_right (hz : 0 < z) (e : E < 1)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (d : ∀ r, 0 < r → HasDerivAt F (phaseField k E V r (F r)) r)
    (t : ∀ r, 0 < r → 0 ≤ F r ∨ 0 ≤ E - 1 - V r)
    (j : ∀ r, 0 < r → F r ≤ π / 4) :
    Tendsto (logLength k F) atTop atBot := by
  obtain ⟨c, R, p, q, y⟩ := phase_tail hz e w d t
  have v := (y R le_rfl).trans (j R q)
  have i : 0 < sin (2 * c) := sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith only [v,pi_pos])
  apply log_right (half_pos i)
    (q.trans_le (le_max_left R (|k| / (sin (2 * c) / 2)))) (fun r h => length_step d h)
  intro r h
  obtain ⟨l, u⟩ := max_le_iff.mp h
  have hr := q.trans_le l
  have b : sin (2 * c) ≤ sin (2 * F r) := by
    have m := y r l
    have n := j r hr
    apply monotoneOn_sin <;> first | constructor <;> linarith [pi_pos] | linarith
  have a : -k * cos (2 * F r) / r ≤ sin (2 * c) / 2 := by
    rw [div_le_iff₀ hr, mul_comm (sin _ / 2)]
    refine le_trans ?_ ((div_le_iff₀ (half_pos i)).mp u)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  unfold lengthSlope
  linarith only [a,b]

theorem phase_lift (hk : k ≤ -1 ∨ 1 ≤ k)
    (d : ∀ r, 0 < r → HasDerivAt F (phaseField k E V r (F r)) r) :
    Channel k 1 E V (fun r => exp (logLength k F r) * cos (F r))
      (fun r => exp (logLength k F r) * sin (F r)) := by
  refine ⟨hk, ?_, ?_⟩
  · intro r hr
    refine ((length_step d hr).exp.mul (d r hr).cos).congr_deriv ?_
    simp only [phaseField, lengthSlope, cos_two_mul', sin_two_mul, div_eq_mul_inv]
    linear_combination exp (logLength k F r) * (-k * cos (F r) * r⁻¹ - sin (F r)) *
      sin_sq_add_cos_sq (F r)
  intro r hr
  refine ((length_step d hr).exp.mul (d r hr).sin).congr_deriv ?_
  simp only [phaseField, lengthSlope, cos_two_mul', sin_two_mul, div_eq_mul_inv]
  linear_combination exp (logLength k F r) * (k * sin (F r) * r⁻¹ - cos (F r)) *
    sin_sq_add_cos_sq (F r)

theorem length_lim {l : Filter ℝ} (i : Tendsto F l atBot) (b : ∀ r, |G r| ≤ 1) :
    Tendsto (fun r => exp (F r) * G r) l (𝓝 0) := by
  have h := tendsto_exp_atBot.comp i
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun x => abs_nonneg _) ?_
  intro x
  simp only [Function.comp_apply]
  rw [abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (exp_pos _).le (b x)

end Zitter.BoundElectron
