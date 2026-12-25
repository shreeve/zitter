/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSnWeight

/-!
# The magnetic correction lost through the interior probability
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {z r R : ℝ} {V : ℝ → ℝ} {a : Orbital}

theorem Fits.sn_opposite (f : Fits 1 z V a)
    {W : ℝ → ℝ} {c X : ℝ} (hr : 0 < r)
    (w : ∃ y, HasDerivAt (fun s => z ^ 2 * (W s * density a.P a.Q s)) y r ∧
      y + c * z ^ 2 * X ≤ missing z V r *
        (2 * swing z a.P a.Q r + (2 * root z - 1) * flow a.P a.Q r)) :
    let K := (a.E - root z) ^ 2 / (1 - root z)
    ∃ y, HasDerivAt (fun s => s * turn z a.P a.Q s -
      z ^ 2 * (W s * density a.P a.Q s)) y r ∧
      c * z ^ 2 * X -
      (2 * root z - 1) * (turn z a.P a.Q r + deficitFlow z V a.P a.Q r) -
      4 * K * moment a.P a.Q r ≤ y := by
  have a' := f.charge
  have b := f.subcritical
  have j : 0 ≤ flow a.P a.Q r := by
    have := (f.lower _ hr).1
    have := f.pos _ hr
    unfold flow
    positivity
  have u := turn_lower a' b f.energy f.bound j
  obtain ⟨y, d, h⟩ := w
  refine ⟨_, (f.radial.turn_deriv a' b hr).sub d, ?_⟩
  rw [one_mul, show moment a.P a.Q r = r * flow a.P a.Q r / 2 by unfold moment flow; ring,
    deficitFlow]
  unfold missing at h
  linarith only [h, mul_le_mul_of_nonneg_left u hr.le]

theorem Fits.sn_average (f : Fits 1 z V a) {W C : ℝ → ℝ} {c : ℝ}
    (p : 0 < R) (cw : Continuous W) (ew : ∀ r, R ≤ r → W r = 0)
    (nc : IntegrableOn C (Ioi 0))
    (m : z / R * (∫ r in Ioi (0 : ℝ), C r) = (betaMean a.P a.Q - a.E) * weight a.P a.Q)
    (w : ∀ r, 0 < r → r ≠ R →
      ∃ y, HasDerivAt (fun s => z ^ 2 * (W s * density a.P a.Q s)) y r ∧
        y + c * z ^ 2 * C r ≤ missing z V r *
          (2 * swing z a.P a.Q r + (2 * root z - 1) * flow a.P a.Q r)) :
    let u := betaMean a.P a.Q
    c * z * R * (u - a.E) ≤
      (2 * root z - 1) * (1 - root z * u - z * meanSpeed a.P a.Q + meanDeficit z V a.P a.Q) +
      (1 + 2 * u) * ((a.E - root z) ^ 2 / (1 - root z)) := by
  let K := (a.E - root z) ^ 2 / (1 - root z)
  let B := 2 * root z - 1
  let G := fun r => r * turn z a.P a.Q r - z ^ 2 * (W r * density a.P a.Q r)
  let H := fun r => c * z ^ 2 * C r -
    B * (turn z a.P a.Q r + deficitFlow z V a.P a.Q r) - 4 * K * moment a.P a.Q r
  have h := f.radial
  have l := f.localized
  have d := f.regular
  have a' := f.charge
  have b := f.subcritical
  have t := h.turn_average d l a' b
  have e := h.deficit_int l f.bounds f.concave
  have i := nc.integrable.const_mul (c * z ^ 2)
  have j : IntegrableOn (fun r => B * (turn z a.P a.Q r + deficitFlow z V a.P a.Q r)) (Ioi 0) :=
    (t.1.integrable.add e).const_mul B
  have s : IntegrableOn (fun r => c * z ^ 2 * C r -
      B * (turn z a.P a.Q r + deficitFlow z V a.P a.Q r)) (Ioi 0) := i.sub j
  have k := (h.moment_int l).integrable.const_mul (4 * K)
  have o : (∫ r in Ioi (0 : ℝ), H r) ≤ 0 := by
    refine ray_join (F := G) p ?_ ?_ ?_ (s.integrable.sub k)
      (fun _ hr n => f.sn_opposite hr (w _ hr n))
    · have y := ((d.leftP.const_mul (ratio z)).sub d.leftQ).pow 2
      have c := (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))).mul
        (y.const_mul (1 + root z))
      have r := cw.continuousWithinAt (s := Ioi 0) (x := 0)
      simpa only [mul_zero, zero_mul, sub_zero] using!
        c.sub ((r.tendsto.mul d.density_limits.1).const_mul (z ^ 2))
    · refine (l.turn_tail a' b).congr' ?_
      filter_upwards [eventually_ge_atTop R] with r hr
      simp [G, ew _ hr]
    · exact fun r hr => (h.turn_deriv a' b hr).continuousAt.sub
        (continuousAt_const.mul (cw.continuousAt.mul (h.density_cont hr)))
  unfold H at o
  rw [integral_sub s k, integral_sub i j, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_add t.1 e, t.2] at o
  have n := h.weight_pos d l
  have u : 4 * (∫ r in Ioi (0 : ℝ), moment a.P a.Q r) =
      (1 + 2 * betaMean a.P a.Q) * weight a.P a.Q := by
    have y := h.magnetic_identity d l
    rw [response, div_eq_iff n.ne'] at y
    linarith only [y]
  change _ ≤ B * _ + _ * K
  apply le_of_mul_le_mul_right _ n
  rw [add_mul, mul_assoc B, add_mul _ (meanDeficit _ _ _ _), meanDeficit,
    div_mul_cancel₀ _ n.ne']
  field_simp at m
  linarith only [o, congrArg (· * K) u, congrArg (· * (c * z)) m]

end Zitter.BoundElectron
