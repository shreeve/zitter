/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTailRadius

/-!
# An energy bound on the angular difference of the two spinors
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z r δ : ℝ} {V P Q : ℝ → ℝ} {a : Orbital}

theorem Fits.swing_step (f : Fits m z V a) (hr : 0 < r) :
    ∃ y, HasDerivAt (swing z a.P a.Q) y r ∧
    2 * ((V r - point z r) - m * (a.E / m - root z)) * density a.P a.Q r ≤ y := by
  refine ⟨_, f.radial.swing_deriv f.charge f.subcritical hr, ?_⟩
  rw [show m * (a.E / m - root z) = a.E - m * root z by have := f.mass; field_simp]
  have e := sub_pos.mpr ((f.bounds _ hr).2.trans_lt f.energy)
  have h := root_pos f.charge f.subcritical
  exact le_add_of_nonneg_right (by unfold turn; positivity)

/-- Integrate the derivative of the swing from infinity, using the
exterior probability estimate. Useful when the finite-size shift is small. -/
theorem Fits.swing_tail (f : Fits m z V a) (hr : 0 < r) (nd : 0 ≤ δ)
    (ed : 110 * δ < 1) (bd : a.E / m - root z ≤ z ^ 2 * δ) :
    z * (1 - 110 * δ) * swing z a.P a.Q r ≤
      (a.E / m - root z) * exteriorTest (m * z) δ r * density a.P a.Q r := by
  let Δ := a.E / m - root z
  have hm := f.mass
  have hz := f.charge
  have hd : 0 ≤ Δ := sub_nonneg.mpr ((le_div_iff₀ hm).mpr (by rw [mul_comm]; exact f.floor))
  let H := fun s => Δ * (exteriorTest (m * z) δ s * density a.P a.Q s) -
    z * (1 - 110 * δ) * swing z a.P a.Q s
  have l : Tendsto H atTop (𝓝 0) := by
    have b : Tendsto (fun s => (m * z * s) ^ 3) atTop atTop :=
      (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
        (by change Tendsto (fun s : ℝ => m * z * s) atTop atTop
            simpa only [mul_comm, id_eq] using tendsto_id.atTop_mul_const (mul_pos hm hz))
    have c : Tendsto (exteriorTest (m * z) δ) atTop (𝓝 1) := by
      simpa only [add_zero] using!
        (majorant_tail (show 0 < 2 * (m * z) by positivity)).add (b.const_div_atTop (8 * δ))
    have d := f.regular
    have j := (d.rightP.pow 2).add (d.rightQ.pow 2)
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_add, mul_zero, sub_zero] using!
      ((c.mul j).const_mul Δ).sub
        ((swing_limit_zero z d.rightP d.rightQ).const_mul (z * (1 - 110 * δ)))
  have step (s : ℝ) (hs : 0 < s) : HasDerivAt H (deriv H s) s ∧ deriv H s ≤ 0 := by
    obtain ⟨y, d, h⟩ := f.radial.exterior_step f.regular f.source f.pos hm hz f.subcritical
      f.floor f.bound f.bounds nd bd hs
    obtain ⟨v, e, k⟩ := f.swing_step hs
    have j : HasDerivAt H (Δ * y - z * (1 - 110 * δ) * v) s :=
      (d.const_mul Δ).sub (e.const_mul _)
    rw [j.deriv]
    refine ⟨j, ?_⟩
    have g := mul_pos hz (sub_pos.mpr ed)
    have t := mul_nonneg (sub_nonneg.mpr (f.bounds _ hs).1)
      (density_positive (f.pos _ hs) a.Q).le
    unfold Δ at *
    linarith only [mul_le_mul_of_nonneg_left h hd, mul_le_mul_of_nonneg_left k g.le,
      mul_nonneg g.le t]
  have u := from_right hr l (fun s hs => (step s hs).1) (fun s hs => (step s (hr.trans_le hs)).2)
  rw [mul_assoc (a.E / m - root z)]
  exact sub_nonneg.mp u

end Zitter.BoundElectron
