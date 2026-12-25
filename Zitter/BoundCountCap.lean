/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCountExact

/-!
# A uniform bound for the exact magnetic weight
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z r γ : ℝ} {V : ℝ → ℝ} {a : Orbital}

theorem Fits.count_slope (f : Fits m z V a) (hr : 0 < r) :
    countSlope m V a r ∈ Icc 0 (1 / 2 + countLength m a r) := by
  have d := density_positive (f.pos _ hr) a.Q
  have i := (f.count_scale hr).1
  have j := (f.count_scale hr).2.1
  have p : 0 < flow a.P a.Q r := mul_pos (mul_pos two_pos (f.pos _ hr)) (f.small_pos hr)
  have u : 0 ≤ r * (a.E - V r) * density a.P a.Q r - countScale m a r := by
    have v := mul_le_mul_of_nonneg_right (f.angular_control hr) d.le
    rw [add_mul, mul_assoc m, fraction_scale (f.pos _ hr), div_mul_eq_mul_div,
      speed_scale (f.pos _ hr)] at v
    field_simp at v
    rw [countScale]
    linarith only [v]
  have w : r * (a.E - V r) * density a.P a.Q r - countScale m a r ≤ countScale m a r := by
    have v := f.angle_bound hr
    field_simp at v
    rw [countScale]
    linarith only [v]
  have hm := f.mass
  rw [countSlope, countLength, mem_Icc]
  refine ⟨by positivity, ?_⟩
  field_simp
  linarith only [pow_le_pow_left₀ p.le j 2, mul_le_mul_of_nonneg_left w
    (show 0 ≤ 2 * m * r * density a.P a.Q r by positivity)]

theorem Fits.weight_range (f : Fits m z V a) (hr : 0 < r) (p : 0 < γ) (b : m * γ ≤ a.E) :
    countWeight m V a r ∈ Icc 0 (weightCap γ) := by
  have h := f.count_slope hr
  have d := density_positive (f.pos _ hr) a.Q
  have k := f.count_scale hr
  have t : countLength m a r ≤ 1 / γ := by
    rw [countLength, div_le_div_iff₀ k.1 p]
    linarith only [k.2.2, mul_le_mul_of_nonneg_left (f.local_balance hr) hr.le,
      mul_le_mul_of_nonneg_right b (mul_pos hr d).le]
  unfold countWeight weightCap
  constructor <;> linarith only [h.1, h.2, t]

theorem Fits.count_cont (f : Fits m z V a) : ContinuousOn (countWeight m V a) (Ioi 0) := by
  intro r hr
  have k := (f.count_scale hr).1.ne'
  have c : ContinuousAt (countScale m a) r :=
    (f.radial.flow_cont hr).add ((continuousAt_const.mul continuousAt_id).mul
      (f.radial.balance_cont hr))
  have i := (potential_continuous f.concave).continuousAt (lt_mem_nhds (mem_Ioi.mp hr))
  have j := f.radial.density_cont hr
  have u := f.radial.flow_cont hr
  apply ContinuousAt.continuousWithinAt
  unfold countWeight countSlope countLength
  fun_prop (disch := positivity)

/-- The allowed dynamic range needs only a positive lower bound on
E/m, for instance the point energy fraction at a charge ceiling. -/
theorem Fits.exact_weight (f : Fits m z V a) (p : 0 < γ) (b : m * γ ≤ a.E) :
    MagneticWeight m (weightCap γ) (countWeight m V a) := by
  refine ⟨f.count_cont, fun _ hr => f.weight_range hr p b, countAux m a, fun r hr => ?_⟩
  have h := f.count_exact hr
  exact ⟨h.1, countLength m a r, _, f.count_deriv hr, h.2.1, h.2.2.1, rfl⟩

end Zitter.BoundElectron
