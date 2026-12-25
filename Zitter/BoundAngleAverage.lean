/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundAngleStep

/-!
# Controlling the reduced shift by the ratio of electric moments
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B t : ℝ} {a : Orbital} {V : ℝ → ℝ}

theorem Fits.angle_average (f : Fits m z V a) (hg : 0.931 ≤ root z)
    (bd : a.E / m - root z ≤ z ^ 2 * 0.0000285) :
    let Δ := a.E / m - root z
    1 - root z * betaMean a.P a.Q - z * meanSpeed a.P a.Q + meanDeficit z V a.P a.Q ≤
      1.00005 * z * missed z V a.P a.Q + 0.00632 * Δ +
      6.25 * Δ / (1 - root z) * (betaMean a.P a.Q - root z) := by
  have h := f.radial
  have d := f.regular
  have l := f.localized
  have hz := f.charge
  have hu := f.subcritical
  let Δ := a.E / m - root z
  let A := 6.25 * Δ / (1 - root z)
  let H := fun r => 0.00316 / m * swing z a.P a.Q r - 1.25 * (r * turn z a.P a.Q r)
  have hl : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    have y := ((d.leftP.const_mul (ratio z)).sub d.leftQ).pow 2
    have j := (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))).mul
      (y.const_mul (1 + root z))
    simpa only [zero_mul, mul_zero, sub_zero] using!
      ((swing_limit_zero z d.leftP d.leftQ).const_mul (0.00316 / m)).sub (j.const_mul 1.25)
  have hr : Tendsto H atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using!
      ((swing_limit_zero z d.rightP d.rightQ).const_mul (0.00316 / m)).sub
        ((l.turn_tail hz hu).const_mul 1.25)
  have t := h.turn_average d l hz hu
  have k := h.deficit_int l f.bounds f.concave
  have v := h.missed_int l f.bounds f.concave
  have w := v.integrable.const_mul (1.00005 * z)
  have u := l.norm.integrable.const_mul (0.00632 * Δ)
  have c := l.norm.integrable.const_mul (root z)
  have j : IntegrableOn (fun r => A * (balance a.P a.Q r - root z * density a.P a.Q r)) (Ioi 0) :=
    ((h.balance_int l).integrable.sub c).const_mul _
  have i : IntegrableOn (fun r => turn z a.P a.Q r + deficitFlow z V a.P a.Q r) (Ioi 0) :=
    t.1.integrable.add k
  have o : IntegrableOn (fun r => turn z a.P a.Q r + deficitFlow z V a.P a.Q r -
      1.00005 * z * (missing z V r * density a.P a.Q r)) (Ioi 0) := i.integrable.sub w
  have y : IntegrableOn (fun r => turn z a.P a.Q r + deficitFlow z V a.P a.Q r -
      1.00005 * z * (missing z V r * density a.P a.Q r) -
      0.00632 * Δ * density a.P a.Q r) (Ioi 0) := o.integrable.sub u
  have e := ray_below hl hr (y.integrable.sub j) (fun r r' => f.angle_step r' hg bd)
  simp only [Pi.sub_apply] at e
  rw [integral_sub y j, integral_sub o u, integral_sub i w, integral_add t.1 k,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub (h.balance_int l) c, integral_const_mul, ← weight,
    ← h.mean_balance d l, t.2] at e
  have n := h.weight_pos d l
  change _ ≤ _ + 0.00632 * Δ + A * _
  apply le_of_mul_le_mul_right _ n
  rw [add_mul _ (meanDeficit _ _ _ _), meanDeficit, div_mul_cancel₀ _ n.ne',
    add_mul, add_mul, mul_assoc (1.00005 * z), missed, div_mul_cancel₀ _ n.ne']
  linarith only [e]

end Zitter.BoundElectron
