/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundDPaths

/-!
# The mixed second and sixth moment estimate for the 3d level
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B E G u v t : ℝ} {μ ν ω : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω]

variable {s H r : ℝ} {a b : Orbital}

variable {Y : ℝ}

/-- At fixed upper bounds on the second and sixth moments, interpolation
is exact for a mixture of a point and a shell at H. Y bounds the total
second moment including the charge. -/
theorem mixed_moment (p : 0 < H) (l : 2 < s) (u : s ≤ 6)
    (i : Integrable (fun x : ℝ≥0 => (x : ℝ) ^ 2) μ)
    (j : Integrable (fun x : ℝ≥0 => (x : ℝ) ^ 6) μ)
    (w : (∫ x : ℝ≥0, (x : ℝ) ^ 2 ∂μ) ≤ Y)
    (k : (∫ x : ℝ≥0, (x : ℝ) ^ 6 ∂μ) ≤ Y * H ^ 4) :
    IntegrableOn (rawMoment (μ.real univ) (shells μ) s) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), rawMoment (μ.real univ) (shells μ) s r) ≤
        Y * H ^ (s - 2) / (s * (s + 1)) := by
  let a := H ^ (s - 2) * (1 - (s - 2) / 4)
  let b := H ^ (s - 2) * ((s - 2) / 4) / H ^ 4
  have c : 0 ≤ a := mul_nonneg (by positivity) (by linarith)
  have d : 0 ≤ b := by have := sub_pos.mpr l; unfold b; positivity
  let F := fun x : ℝ≥0 => a * (x : ℝ) ^ 2 + b * (x : ℝ) ^ 6
  have h : Integrable F μ := (i.const_mul _).add (j.const_mul _)
  have t (x : ℝ≥0) : (x : ℝ) ^ s ≤ F x := by
    have v := tangent_power (n := 4) (sub_pos.mpr l) (by push_cast; linarith) p x.coe_nonneg
    rcases x.coe_nonneg.eq_or_lt with h₀|h₀
    · simp [F, ← h₀, Real.zero_rpow (by linarith : s ≠ 0)]
    rw [show s = (s - 2) + ((2 : ℕ) : ℝ) by norm_num, Real.rpow_add h₀, Real.rpow_natCast]
    refine le_trans (mul_le_mul_of_nonneg_right v (sq_nonneg _)) (le_of_eq ?_)
    unfold F a b
    push_cast
    field_simp
    ring
  have e : Integrable (fun x : ℝ≥0 => (x : ℝ) ^ s) μ := by
    apply h.mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity)]
    exact t x
  have n : 0 < s := by linarith
  obtain ⟨g, y⟩ := missing_moment μ n e
  refine ⟨g, y.trans_le (div_le_div_of_nonneg_right ?_ (by positivity))⟩
  apply (integral_mono e h t).trans
  unfold F
  rw [integral_add (i.const_mul _) (j.const_mul _), integral_const_mul, integral_const_mul]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left w c)
    (mul_le_mul_of_nonneg_left k d)) (le_of_eq ?_)
  unfold a b
  field_simp
  ring

end Zitter.BoundElectron
