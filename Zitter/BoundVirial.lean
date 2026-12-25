/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundOrigin

/-!
# Exact radial identities for the first two inverse moments
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

/-- Unnormalized nth inverse-radius moment. -/
def invMoment (n : ℕ) (F : ℝ → ℝ) := ∫ r in Ioi (0 : ℝ), invPower n r * F r

theorem invMoment_zero (F : ℝ → ℝ) :
    invMoment 0 F = ∫ r in Ioi (0 : ℝ), F r := by simp [invMoment, invPower]

variable {m E r : ℝ} {V P Q : ℝ → ℝ} {n : ℕ}

/-- The density controls the absolute values of both radial observables. -/
theorem inverse_control {F : ℝ → ℝ}
    (c : ∀ r, 0 < r → ContinuousAt F r) (e : ∀ r, |F r| ≤ density P Q r)
    (i : IntegrableOn (fun r => invPower n r * density P Q r) (Ioi 0)) :
    IntegrableOn (fun r => invPower n r * F r) (Ioi 0) := by
  have u : ContinuousOn (fun r => invPower n r * F r) (Ioi 0) := by
    intro r hr
    exact (((continuousAt_id.pow n).inv₀ (pow_ne_zero n (mem_Ioi.mp hr).ne')).mul
      (c r hr)).continuousWithinAt
  apply Integrable.mono' i (u.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (invPower_nonneg n hr)]
  exact mul_le_mul_of_nonneg_left (e r) (invPower_nonneg n hr)

theorem Radial.inverse_balance (h : Radial m E V P Q)
    (i : IntegrableOn (fun r => invPower n r * density P Q r) (Ioi 0)) :
    IntegrableOn (fun r => invPower n r * balance P Q r) (Ioi 0) :=
  inverse_control (fun _ hr => h.balance_cont hr) (balance_abs P Q) i

theorem Radial.inverse_flow (h : Radial m E V P Q)
    (i : IntegrableOn (fun r => invPower n r * density P Q r) (Ioi 0)) :
    IntegrableOn (fun r => invPower n r * flow P Q r) (Ioi 0) :=
  inverse_control (fun _ hr => h.flow_cont hr) (flow_abs P Q) i

/-- An integration-by-parts helper that uses one-sided limits, independent of
the assigned value precisely at zero. -/
theorem integrate_ray {F D : ℝ → ℝ} (hl : Tendsto F (𝓝[>] 0) (𝓝 0))
    (hr : Tendsto F atTop (𝓝 0)) (hd : ∀ x, 0 < x → HasDerivAt F (D x) x)
    (i : IntegrableOn D (Ioi 0)) : (∫ r in Ioi (0 : ℝ), D r) = 0 := by
  let G := fun x => if x = 0 then 0 else F x
  have e (x : ℝ) (hx : 0 < x) : G x = F x := by simp [G, hx.ne']
  have c : ContinuousWithinAt G (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, show G 0 = 0 by simp [G]]
    exact hl.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx using (e x hx).symm)
  have d (x : ℝ) (hx : 0 < x) : HasDerivAt G (D x) x := by
    apply (hd x hx).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with t ht using e t ht
  have t : Tendsto G atTop (𝓝 0) :=
    hr.congr' (by filter_upwards [eventually_gt_atTop 0] with x hx using (e x hx).symm)
  simpa [G] using integral_Ioi_of_hasDerivAt_of_tendsto c (fun _ hx => d _ hx) i t

theorem Radial.first_virial (h : Radial m E V P Q) (d : Regular P Q) (l : Localized P Q)
    (i : IntegrableOn (fun r => invPower 1 r * density P Q r) (Ioi 0)) :
    invMoment 1 (balance P Q) = m * invMoment 0 (flow P Q) := by
  have hl : Tendsto (density P Q) (𝓝[>] 0) (𝓝 0) := by
    unfold density
    simpa using (d.leftP.pow 2).add (d.leftQ.pow 2)
  have hr : Tendsto (density P Q) atTop (𝓝 0) := by
    unfold density
    simpa using (d.rightP.pow 2).add (d.rightQ.pow 2)
  have v (t : ℝ) (ht : 0 < t) :
      HasDerivAt (density P Q)
        (2 * (invPower 1 t * balance P Q t) - 2 * m * flow P Q t) t := by
    refine (h.density_deriv ht).congr_deriv ?_
    unfold invPower
    ring
  have i1 := (h.inverse_balance i).integrable.const_mul 2
  have i2 := (h.flow_int l).integrable.const_mul (2 * m)
  have z := integrate_ray hl hr v (i1.sub i2)
  rw [integral_sub i1 i2, integral_const_mul, integral_const_mul] at z
  rw [invMoment_zero, invMoment]
  linarith

theorem Radial.second_virial (h : Radial m E V P Q) (d : Regular P Q)
    (hl : Tendsto (fun r => density P Q r / r) (𝓝[>] 0) (𝓝 0))
    (i : IntegrableOn (fun r => invPower 1 r * density P Q r) (Ioi 0))
    (j : IntegrableOn (fun r => invPower 2 r * density P Q r) (Ioi 0)) :
    2 * invMoment 2 (balance P Q) - invMoment 2 (density P Q) =
      2 * m * invMoment 1 (flow P Q) := by
  have t : Tendsto (density P Q) atTop (𝓝 0) := by
    unfold density
    simpa using (d.rightP.pow 2).add (d.rightQ.pow 2)
  have hr : Tendsto (fun r => density P Q r / r) atTop (𝓝 0) :=
    t.div_atTop tendsto_id
  have v (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun x => density P Q x / x)
        (2 * (invPower 2 t * balance P Q t) - invPower 2 t * density P Q t -
        2 * m * (invPower 1 t * flow P Q t)) t := by
    refine ((h.density_deriv ht).fun_div (hasDerivAt_id' t) ht.ne').congr_deriv ?_
    unfold invPower
    field_simp
    ring
  have i1 := (h.inverse_balance j).integrable.const_mul 2
  have i2 := (h.inverse_flow i).integrable.const_mul (2 * m)
  have i12 : IntegrableOn (fun t => 2 * (invPower 2 t * balance P Q t) -
      invPower 2 t * density P Q t) (Ioi 0) := i1.sub j.integrable
  have z := integrate_ray hl hr v (i12.integrable.sub i2)
  rw [integral_sub i12 i2, integral_sub i1 j, integral_const_mul, integral_const_mul] at z
  exact sub_eq_zero.mp z

end Zitter.BoundElectron
