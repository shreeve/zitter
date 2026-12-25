/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCarried

/-!
# A quantitative comparison principle for the 1s magnetic moment
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z w r : ℝ} {a b : Orbital} {V W : ℝ → ℝ}

theorem Fits.fraction_info (f : Fits m z V a) (hr : 0 < r) :
    0 ≤ fraction a.P a.Q r ∧ fraction a.P a.Q r ≤ 1 ∧
    ContinuousAt (fraction a.P a.Q) r ∧ ContinuousAt (speed a.P a.Q) r := by
  have p := density_positive (f.pos r hr) a.Q
  exact ⟨div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (f.lower _ hr).1
    (f.components r hr).2.le 2)) p.le, (div_le_one p).mpr (abs_le.mp (balance_abs _ _ _)).2,
    (f.radial.balance_cont hr).div (f.radial.density_cont hr) p.ne',
    (f.radial.flow_cont hr).div (f.radial.density_cont hr) p.ne'⟩

theorem Fits.cost_cont (f : Fits m z V a) (g : Fits m w W b) (hr : 0 < r) :
    ContinuousAt (fun s => magneticCost m a b s * density a.P a.Q s) r := by
  obtain ⟨_, _, c, v⟩ := f.fraction_info hr
  obtain ⟨_, _, d, u⟩ := g.fraction_info hr
  have k := (g.accumulated_deriv hr).continuousAt.div (g.radial.density_cont hr)
    (density_positive (g.pos _ hr) b.Q).ne'
  exact ((d.sub c).sub ((continuousAt_const.mul k).mul
    (((d.sub c).div continuousAt_id hr.ne').add (continuousAt_const.mul (v.sub u))))).mul
      (f.radial.density_cont hr)

/-- In this order the magnetic shift is exactly the average of a nonnegative
function. Its lower bound in terms of the two local currents is pointwise. -/
theorem Fits.magnetic_difference (f : Fits m z V a) (g : Fits m w W b)
    (h : ∀ r, 0 < r → b.Q r * a.P r ≤ b.P r * a.Q r) :
    IntegrableOn (fun r => magneticCost m a b r * density a.P a.Q r) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), magneticCost m a b r * density a.P a.Q r) =
      (betaMean b.P b.Q - betaMean a.P a.Q) * weight a.P a.Q := by
  let x := betaMean b.P b.Q - betaMean a.P a.Q
  have d : IntegrableOn (fun r => magneticCost m a b r * density a.P a.Q r) (Ioi 0) := by
    have c : ContinuousOn (fun r => magneticCost m a b r * density a.P a.Q r) (Ioi 0) :=
      fun _ hr => (f.cost_cont g hr).continuousWithinAt
    apply Integrable.mono' f.localized.norm (c.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    obtain ⟨v, u⟩ := f.ordered_components g hr (h _ hr)
    have n := (f.cost_nonneg g hr (h r hr)).1
    have b₁ := (g.fraction_info hr).2.1
    have a₁ := (f.fraction_info hr).1
    have p := (density_positive (f.pos _ hr) a.Q).le
    rw [Real.norm_of_nonneg (mul_nonneg n p)]
    apply mul_le_of_le_one_left p
    exact (sub_le_self _ (mul_nonneg
      (mul_nonneg zero_le_two (div_nonneg (g.accumulated_nonneg hr)
        (density_positive (g.pos _ hr) b.Q).le))
      (add_nonneg (div_nonneg (sub_nonneg.mpr v) (mem_Ioi.mp hr).le)
        (mul_nonneg f.mass.le (sub_nonneg.mpr u))))).trans (by linarith only [b₁, a₁])
  have i := f.localized.norm.integrable.const_mul x
  have l := (g.carried_end f.regular.leftP f.regular.leftQ self_mem_nhdsWithin).sub
    f.accumulated_left
  have u := (g.carried_end f.regular.rightP f.regular.rightQ (eventually_gt_atTop 0)).sub
    f.accumulated_right
  rw [sub_zero] at l u
  have t : (∫ r in Ioi (0 : ℝ), magneticCost m a b r * density a.P a.Q r -
      x * density a.P a.Q r) = 0 := by
    refine integrate_ray l u ?_ (d.integrable.sub i)
    intro r hr
    rw [← sub_mul]
    exact f.carried_deriv g hr
  rw [integral_sub d i, integral_const_mul, ← weight, sub_eq_zero] at t
  exact ⟨d, t⟩

end Zitter.BoundElectron
