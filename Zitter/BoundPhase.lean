/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTinTransfer

/-!
# Shooting in the angular variable for either sign of the Dirac index
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k E e z r x y a b s t u : ℝ} {V F G P Q : ℝ → ℝ}

/-- Signed Prüfer angle with P = A cos θ and Q = A sin θ, in units m = 1.
This is the phase equation following from the two radial equations. -/
def phaseField (k E : ℝ) (V : ℝ → ℝ) (r x : ℝ) :=
  E - V r - cos (2 * x) + k / r * sin (2 * x)

theorem phase_lip (k E : ℝ) (ha : 0 < a) (ar : a ≤ r) (V : ℝ → ℝ) (x y : ℝ) :
    |phaseField k E V r x - phaseField k E V r y| ≤ (2 + 2 * |k| / a) * |x - y| := by
  have d : |2 * x - 2 * y| = 2 * |x - y| := by rw [← mul_sub, abs_mul, abs_of_pos two_pos]
  have t : |k / r| ≤ |k| / a := by
    rw [abs_div, abs_of_pos (ha.trans_le ar)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) ha ar
  have v := (abs_sin_sub_sin_le (2 * x) (2 * y)).trans_eq d
  have j := (abs_cos_sub_cos_le (2 * x) (2 * y)).trans_eq d
  rw [phaseField, phaseField, show ∀ A B C D H L : ℝ, A - B - C + H * D -
    (A - B - L + H * sin (2 * y)) = H * (D - sin (2 * y)) - (C - L) by intros; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, mul_div_assoc]
  linarith only [mul_le_mul t v (abs_nonneg _) (by positivity), j]

theorem phase_bound (k E : ℝ) (ha : 0 < a) (ar : a ≤ r) (hz : 0 < z)
    (v : point z r ≤ V r ∧ V r ≤ 0) (x : ℝ) :
    |phaseField k E V r x| ≤ |E| + z / a + 1 + |k| / a := by
  have t : |k / r| ≤ |k| / a := by
    rw [abs_div, abs_of_pos (ha.trans_le ar)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) ha ar
  unfold phaseField
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add le_rfl (potential_absolute ha ar hz v)))
    (abs_cos_le_one _))) ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans t

theorem phase_cont (c : ContinuousOn V (Ioi 0)) (k E x : ℝ) :
    ContinuousOn (fun r => phaseField k E V r x) (Ioi (0 : ℝ)) := by
  unfold phaseField
  fun_prop (disch := intro r hr; exact (mem_Ioi.mp hr).ne')

theorem finite_phase (k E : ℝ) (ha : 0 < a) (hs : s ∈ Ioo a b) (hz : 0 < z)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0) (c : ContinuousOn V (Ioi 0)) (x : ℝ) :
    ∃ f : ℝ → ℝ, f s = x ∧
      ∀ r ∈ Ioo a b, HasDerivAt f (phaseField k E V r (f r)) r := by
  let t : Icc a b := ⟨s, Ioo_subset_Icc_self hs⟩
  let K : ℝ≥0 := ⟨2 + 2 * |k| / a, by positivity⟩
  let C : ℝ≥0 := ⟨|E| + z / a + 1 + |k| / a, by positivity⟩
  let A : ℝ≥0 := ⟨C * max (b - s) (s - a), mul_nonneg C.coe_nonneg
    ((sub_pos.mpr hs.2).le.trans (le_max_left _ _))⟩
  have i : IsPicardLindelof (phaseField k E V) t x A 0 C K := by
    refine ⟨?_, fun y _ => (phase_cont c k E y).mono (fun _ hr => ha.trans_le hr.1),
      fun r hr y _ => ?_, ?_⟩
    · intro r hr
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro u v
      rw [Real.dist_eq, Real.dist_eq]
      exact phase_lip k E ha hr.1 V u v
    · rw [Real.norm_eq_abs]
      exact phase_bound k E ha hr.1 hz (w r (ha.trans_le hr.1)) y
    · rw [NNReal.coe_zero, sub_zero]
      exact le_rfl
  obtain ⟨f, u, d⟩ := i.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨f, u, fun r hr => (d r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)⟩

end Zitter.BoundElectron
