/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Minkowski

/-!
# A one-dimensional test for axial polarization

For u ≥ 0, solve w' − w = 1 − exp(−a) − u²/2 through zero
until u = a. Continue by the tangent line of slope a and extend
oddly to the other half-axis. The inequalities below are the
reason for the exponential in the width bound.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {a u : ℝ}

/-- Glue real functions across a point where value and derivative match. -/
theorem join_derivatives {f g f' g' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (eq : f a = g a) (de : f' a = g' a) (t : ℝ) :
    HasDerivAt (fun v => if v ≤ a then f v else g v) (if t ≤ a then f' t else g' t) t := by
  rcases lt_trichotomy t a with h | rfl | h
  · rw [ite_eq_left h.le]
    apply (hf t).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with v hv
    exact ite_eq_left (le_of_lt hv)
  · rw [ite_eq_left (le_refl t), ← hasDerivWithinAt_univ]
    have p := (hf t).hasDerivWithinAt (s := Iic t)
    have q := (hg t).hasDerivWithinAt (s := Ioi t)
    rw [← de] at q
    rw [← Iic_union_Ioi (a := t)]
    exact (p.congr (fun x hx => ite_eq_left (show x ≤ t from hx))
      (ite_eq_left le_rfl)).union (q.congr (fun x hx =>
        ite_eq_right (not_le.mpr (show t < x from hx))) ((ite_eq_left le_rfl).trans eq))
  · rw [ite_eq_right (not_le.mpr h)]
    apply (hg t).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with v hv
    exact ite_eq_right (not_le.mpr hv)

private def halfWeight (a u : ℝ) : ℝ :=
  if u ≤ a then u^2/2 + u + exp (-a) - exp (u-a)
  else a * u - a^2/2 + a - 1 + exp (-a)

private def halfSlope (a u : ℝ) : ℝ := if u ≤ a then u + 1 - exp (u-a) else a

/-- Odd C¹ test, used with a nonnegative parameter a. -/
def spinWeight (a u : ℝ) : ℝ :=
  if u ≤ 0 then -halfWeight a (-u) else halfWeight a u

private theorem half_deriv (a u : ℝ) :
    HasDerivAt (halfWeight a) (halfSlope a u) u := by
  apply join_derivatives
    (f := fun v => v^2/2 + v + exp (-a) - exp (v-a))
    (g := fun v => a * v - a^2/2 + a - 1 + exp (-a))
    (f' := fun v => v + 1 - exp (v-a)) (g' := fun _ => a)
  · intro v
    have d := hasDerivAt_id' v
    convert (((((d.pow 2).div_const 2).add d).add_const (exp (-a))).sub
      (d.sub_const a).exp) using 1
    ring
  · intro v
    simpa only [mul_one] using (((((hasDerivAt_id' v).const_mul a).sub_const (a^2/2)).add_const
      a).sub_const 1).add_const (exp (-a))
  · rw [sub_self, exp_zero]
    ring
  rw [sub_self, exp_zero]
  ring

private theorem half_zero (ha : 0 ≤ a) : halfWeight a 0 = 0 := by
  simp [halfWeight, ha]

theorem spinWeight_deriv (ha : 0 ≤ a) (u : ℝ) :
    HasDerivAt (spinWeight a) (if |u| ≤ a then |u| + 1 - exp (|u|-a) else a) u := by
  have l (t : ℝ) : HasDerivAt (fun s => -halfWeight a (-s)) (halfSlope a (-t)) t := by
    have q := ((half_deriv a (-t)).comp t (hasDerivAt_neg t)).neg
    rw [mul_neg_one, neg_neg] at q
    exact q
  have h := join_derivatives (a := 0) l (half_deriv a)
    (by simp [half_zero ha]) (by simp) u
  change HasDerivAt _ (halfSlope a |u|) u
  have e : halfSlope a |u| = if u ≤ 0 then halfSlope a (-u) else halfSlope a u := by
    by_cases k : u ≤ 0
    · rw [ite_eq_left k, abs_of_nonpos k]
    rw [ite_eq_right k, abs_of_pos (lt_of_not_ge k)]
  rw [e]
  exact h

theorem spinWeight_smooth (ha : 0 ≤ a) : ContDiff ℝ 1 (spinWeight a) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u => (spinWeight_deriv ha u).differentiableAt, ?_⟩
  rw [funext fun u => (spinWeight_deriv ha u).deriv]
  apply Continuous.if_le (by fun_prop) continuous_const continuous_abs continuous_const
  intro u h
  simp [h]

private theorem half_nonneg (ha : 0 ≤ a) (hu : 0 ≤ u) : 0 ≤ halfWeight a u := by
  unfold halfWeight
  split
  next h =>
    have p : exp (u-a) ≤ 1 := exp_le_one_iff.mpr (sub_nonpos.mpr h)
    have z := mul_le_mul_of_nonneg_left (add_one_le_exp (-u)) (exp_pos (u-a)).le
    rw [← exp_add, show u-a + -u = -a by ring] at z
    nlinarith only [z, mul_le_of_le_one_left hu p, sq_nonneg u]
  next h =>
    have z := add_one_le_exp (-a)
    nlinarith only [z, mul_le_mul_of_nonneg_left (le_of_not_ge h) ha, sq_nonneg a]

/-- Pointwise dual inequality for the signed spin moment. Equality
holds inside the central interval. The exterior slack is quadratic. -/
theorem spinWeight_budget (ha : 0 ≤ a) (u : ℝ) :
    0 ≤ deriv (spinWeight a) u ∧ deriv (spinWeight a) u ≤ a ∧
      a - deriv (spinWeight a) u + |spinWeight a u| =
        u^2/2 + (a - 1 + exp (-a)) - (max (|u|-a) 0)^2/2 := by
  have z : |spinWeight a u| = halfWeight a |u| := by
    by_cases k : u ≤ 0
    · rw [spinWeight, ite_eq_left k, abs_neg, abs_of_nonneg (half_nonneg ha (neg_nonneg.mpr k)),
        abs_of_nonpos k]
    have h := (lt_of_not_ge k).le
    rw [spinWeight, ite_eq_right k, abs_of_nonneg (half_nonneg ha h), abs_of_nonneg h]
  rw [z, (spinWeight_deriv ha u).deriv, halfWeight]
  split
  next h =>
    rw [max_eq_right (sub_nonpos.mpr h)]
    refine ⟨?_, ?_, ?_⟩
    · linarith [abs_nonneg u, exp_le_one_iff.mpr (sub_nonpos.mpr h)]
    · linarith [add_one_le_exp (|u|-a)]
    linarith [sq_abs u]
  next h =>
    rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
    refine ⟨ha, le_rfl, ?_⟩
    linarith [sq_abs u]

theorem spinWeight_examples :
    spinWeight 1 0 = 0 ∧ spinWeight 1 1 = 1/2 + exp (-1) ∧
    deriv (spinWeight 1) 1 = 1 ∧ deriv (spinWeight 0) 1 = 0 := by
  rw [(spinWeight_deriv zero_le_one 1).deriv, (spinWeight_deriv le_rfl 1).deriv]
  norm_num [spinWeight, halfWeight]
  ring

end Zitter.SelfField
