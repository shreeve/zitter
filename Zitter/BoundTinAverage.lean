/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTinLocal

/-!
# Weighted charge estimate for the total defect
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z : ℝ} {V : ℝ → ℝ} {a : Orbital}

theorem Fits.tin_average (f : Fits m z V a)
    (p : 1.862 ≤ 2 * root z) (u : 6 * (a.E / m - root z) ≤ 0.00018 * z ^ 2) :
    1 - root z * betaMean a.P a.Q - z * meanSpeed a.P a.Q + meanDeficit z V a.P a.Q -
      21 * (a.E / m - root z) / (1 - root z) * (betaMean a.P a.Q - root z) ≤
    z * ((∫ r in Ioi (0 : ℝ), tinLoss m z V r * density a.P a.Q r) / weight a.P a.Q) := by
  have h := f.radial
  have l := f.localized
  have d := f.regular
  have hz := f.charge
  have hu := f.subcritical
  let A := 14 * (a.E / m - root z) / (1 - root z)
  let C : ℝ := 2 / 3
  let B := fun r => C * z * (tinLoss m z V r * density a.P a.Q r) +
    A * (balance a.P a.Q r - root z * density a.P a.Q r) -
    C * (turn z a.P a.Q r + deficitFlow z V a.P a.Q r)
  have v : ContinuousOn (density a.P a.Q) (Ioi 0) :=
    fun _ hr => (h.density_cont hr).continuousWithinAt
  have i := (f.tin_int v l.norm).integrable.const_mul (C * z)
  have k := l.norm.integrable.const_mul (root z)
  have j : IntegrableOn (fun r => balance a.P a.Q r - root z * density a.P a.Q r) (Ioi 0) :=
    (h.balance_int l).integrable.sub k
  have jk := j.integrable.const_mul A
  have s : IntegrableOn (fun r => C * z * (tinLoss m z V r * density a.P a.Q r) +
      A * (balance a.P a.Q r - root z * density a.P a.Q r)) (Ioi 0) := i.add jk
  have t := h.turn_average d l hz hu
  have e := h.deficit_int l f.bounds f.concave
  have g : IntegrableOn (fun r => C * (turn z a.P a.Q r + deficitFlow z V a.P a.Q r)) (Ioi 0) :=
    (t.1.integrable.add e).const_mul C
  have h0 : (0 : ℝ) * turn z a.P a.Q 0 = 0 := zero_mul _
  have o : 0 ≤ ∫ r in Ioi (0 : ℝ), B r := by
    refine split_ray (H := fun r => r * turn z a.P a.Q r) one_pos ?_ h0
      (fun r hr => (h.turn_deriv hz hu hr).continuousAt) (l.turn_tail hz hu)
      (s.integrable.sub g) (fun _ hr _ => f.tin_local hr p u)
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, h0]
    have y := ((d.leftP.const_mul (ratio z)).sub d.leftQ).pow 2
    simpa only [turn, tilt, mul_zero, zero_mul, id_eq] using
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))).mul
        (y.const_mul (1 + root z))
  unfold B at o
  rw [integral_sub s g, integral_add i jk, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_sub (h.balance_int l) k, integral_const_mul,
    integral_add t.1 e, ← weight, ← h.mean_balance d l, t.2] at o
  have n := h.weight_pos d l
  apply le_of_mul_le_mul_right _ n
  rw [mul_assoc z _ (weight a.P a.Q), div_mul_cancel₀ _ n.ne', sub_mul,
    add_mul _ (meanDeficit _ _ _ _), meanDeficit, div_mul_cancel₀ _ n.ne']
  rw [show 21 * (a.E / m - root z) / (1 - root z) = 3 / 2 * A by unfold A; ring]
  unfold C at o
  linarith only [o]

end Zitter.BoundElectron
