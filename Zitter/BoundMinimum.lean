/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundOpposite

/-!
# The mean missing charge forces a minimum cancellation error
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z E C b : ℝ} {P Q V : ℝ → ℝ}

theorem Radial.average_opposite (h : Radial m E V P Q)
    (d : Regular P Q) (l : Localized P Q) (v : Source V) (p : ∀ r, 0 < r → 0 < P r)
    (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (he : m * root z ≤ E) (hE : E < m)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (c : ConcaveOn ℝ (Ioi 0) (effective V)) :
    let u := betaMean P Q
    let K := (E / m - root z) ^ 2 / (1 - root z)
    (2 * root z - 1) * (z * missed z V P Q) ≤
      (2 * root z - 1) * (1 - root z * u - z * meanSpeed P Q + meanDeficit z V P Q) +
        (1 + 2 * u) * K := by
  let K := (E / m - root z) ^ 2 / (1 - root z)
  let B := 2 * root z - 1
  let H := fun r => B * z * (missing z V r * density P Q r) -
    B * (turn z P Q r + deficitFlow z V P Q r) - 4 * m * K * moment P Q r
  have t := h.turn_average d l hz hu
  have e := h.deficit_int l w c
  have i := (h.missed_int l w c).integrable.const_mul (B * z)
  have j : IntegrableOn (fun r => B * (turn z P Q r + deficitFlow z V P Q r)) (Ioi 0) :=
    (t.1.integrable.add e).const_mul B
  have a : IntegrableOn (fun r => B * z * (missing z V r * density P Q r) -
      B * (turn z P Q r + deficitFlow z V P Q r)) (Ioi 0) := i.sub j
  have k := (h.moment_int l).integrable.const_mul (4 * m * K)
  have o : (∫ r in Ioi (0 : ℝ), H r) ≤ 0 := by
    refine ray_below ?_ (l.turn_tail hz hu) (a.integrable.sub k)
      (fun _ hr => h.turn_opposite d v p hm hz hu he hE w hr)
    have y := ((d.leftP.const_mul (ratio z)).sub d.leftQ).pow 2
    simpa only [turn, tilt, mul_zero, zero_mul, id_eq] using
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))).mul
        (y.const_mul (1 + root z))
  unfold H at o
  rw [integral_sub a k, integral_sub i j, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_add t.1 e, t.2] at o
  have n := h.weight_pos d l
  have u : 4 * m * (∫ r in Ioi (0 : ℝ), moment P Q r) =
      (1 + 2 * betaMean P Q) * weight P Q := by
    have y := h.magnetic_identity d l
    rw [response] at y
    field_simp at y
    linarith only [y]
  change B * _ ≤ B * _ + _ * K
  apply le_of_mul_le_mul_right _ n
  rw [mul_assoc B, mul_assoc z, missed, div_mul_cancel₀ _ n.ne', add_mul,
    mul_assoc B, add_mul _ (meanDeficit _ _ _ _), meanDeficit, div_mul_cancel₀ _ n.ne']
  linarith only [o, congrArg (· * K) u]

end Zitter.BoundElectron
