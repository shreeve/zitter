/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundAccumulated

/-!
# How much redistributing the probability can change a magnetic reading
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z r : ℝ} {a : Orbital} {V : ℝ → ℝ}

/-- A pointwise bound for a cumulative observable, from the derivative
of P Q and monotonicity of the central potential. -/
theorem Fits.accumulated_control (f : Fits m z V a) (hr : 0 < r) :
    (a.E - V r) * accumulated a r ≤ a.P r * a.Q r := by
  let F := a.E - V r
  let H := fun s => a.P s * a.Q s - F * accumulated a s
  have d (s : ℝ) (hs : 0 < s) :
      HasDerivAt H ((V r - V s) * balance a.P a.Q s +
        (F * betaMean a.P a.Q - m) * density a.P a.Q s) s := by
    refine (((f.radial.upper _ hs).mul (f.radial.lower _ hs)).sub
      ((f.accumulated_deriv hs).const_mul F)).congr_deriv ?_
    unfold F scalarExcess balance density
    ring
  have n (s : ℝ) (hs : 0 < s) : 0 ≤ balance a.P a.Q s :=
    sub_nonneg.mpr (pow_le_pow_left₀ (f.lower _ hs).1 (f.components s hs).2.le 2)
  apply sub_nonneg.mp
  change 0 ≤ H r
  rcases le_total m (F * betaMean a.P a.Q) with b|b
  · have l : Tendsto H (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, sub_zero] using
        (f.regular.leftP.mul f.regular.leftQ).sub (f.accumulated_left.const_mul F)
    exact from_left hr l d (fun s hs t =>
      add_nonneg (mul_nonneg (sub_nonneg.mpr (f.source.potential hs hr t)) (n s hs))
        (mul_nonneg (sub_nonneg.mpr b) (density_positive (f.pos s hs) _).le))
  have l : Tendsto H atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using
      (f.regular.rightP.mul f.regular.rightQ).sub (f.accumulated_right.const_mul F)
  exact from_right hr l d (fun s t =>
    add_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (f.source.potential hr (hr.trans_le t) t))
        (n s (hr.trans_le t)))
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr b)
        (density_positive (f.pos s (hr.trans_le t)) _).le))

theorem Fits.angular_control (f : Fits m z V a) (hr : 0 < r) :
    m * fraction a.P a.Q r + speed a.P a.Q r / r ≤ a.E - V r := by
  have p := f.pos _ hr
  have i := f.radial.component_monotone f.regular f.source f.concave f.pos f.energy f.bound
  have t := (f.radial.lower r hr).fun_div (f.radial.upper r hr) p.ne'
  have w := i.derivWithin_nonneg (x := r)
  rw [derivWithin_of_isOpen isOpen_Ioi hr, t.deriv] at w
  have k := (le_div_iff₀ (sq_pos_of_pos p)).mp w
  apply le_of_mul_le_mul_right _ (density_positive p a.Q)
  rw [add_mul, mul_assoc m, fraction_scale p, div_mul_eq_mul_div, speed_scale p]
  unfold balance density flow
  field_simp at k ⊢
  linarith only [k]

theorem Fits.accumulated_bound (f : Fits m z V a) (hr : 0 < r) :
    2 * (a.E - V r) * (accumulated a r / density a.P a.Q r) ≤ speed a.P a.Q r := by
  rw [speed, ← mul_div_assoc, div_le_div_iff_of_pos_right (density_positive (f.pos r hr) _)]
  linarith only [f.accumulated_control hr]

end Zitter.BoundElectron
