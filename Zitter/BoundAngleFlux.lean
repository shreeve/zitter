/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundAngleCoefficient

/-!
# Exact supporting-plane identity with a nonnegative remainder
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z t r : ℝ} {V W : ℝ → ℝ} {a b : Orbital}

/-- Tangent of the difference of the component angles. -/
def angleGap (a b : Orbital) (r : ℝ) :=
  (a.P r * b.Q r - a.Q r * b.P r) / mixed a b r

def angleFlux (a b : Orbital) (r : ℝ) := density b.P b.Q r * angleGap a b r

theorem Fits.angle_limit (f : Fits m z V a) (g : Fits m t W b) {l : Filter ℝ}
    (p : ∀ᶠ r in l, 0 < r) (d : Tendsto (density b.P b.Q) l (𝓝 0)) :
    Tendsto (angleFlux a b) l (𝓝 0) := by
  refine squeeze_zero_norm' ?_ d
  filter_upwards [p] with s hs
  have i := f.pair_pos g hs
  have u := f.pos s hs
  have v := g.pos s hs
  have w := f.small_pos hs
  have x := g.small_pos hs
  rw [angleFlux, Real.norm_eq_abs, abs_mul, abs_of_pos (density_positive v b.Q)]
  apply mul_le_of_le_one_right (density_positive v b.Q).le
  rw [angleGap, abs_div, abs_of_pos i, div_le_one i, abs_le, mixed]
  constructor
  · linarith only [mul_pos u x, mul_pos w x,
      mul_le_mul_of_nonneg_right (f.components s hs).2.le v.le]
  · linarith only [mul_pos w v, mul_pos w x,
      mul_le_mul_of_nonneg_left (g.components s hs).2.le u.le]

/-- The coefficient of the squared tangent is strictly positive. Its structure
comes from differentiating the mixed normalization as well as the Wronskian. -/
theorem Fits.angle_flux (f : Fits m z V a) (g : Fits m t W b) (hr : 0 < r) :
    HasDerivAt (angleFlux a b)
      ((b.E - a.E + V r - W r) * density b.P b.Q r -
        angleCoefficient m V W a b r * angleGap a b r ^ 2) r := by
  have i := f.pair_pos g hr
  have u := ((f.radial.upper r hr).mul (g.radial.upper r hr)).fun_add
    ((f.radial.lower r hr).mul (g.radial.lower r hr))
  have l : HasDerivAt (mixed a b) _ r := u
  refine ((g.radial.density_deriv hr).mul
    ((f.radial.wronskian g.radial hr).div l i.ne')).congr_deriv ?_
  unfold angleCoefficient angleGap
  simp only [Pi.div_apply]
  field_simp
  unfold mixed density balance flow
  ring

theorem Fits.angle_zero (f : Fits m z V a) (g : Fits m t W b)
    (h : ∀ r, 0 < r → angleGap a b r = 0) :
    a.E = b.E ∧ EqOn V W (Ioi 0) := by
  refine f.common_ratio g (fun r hr => ?_)
  have d := (div_eq_zero_iff.mp (h r hr)).resolve_right (f.pair_pos g hr).ne'
  linarith only [d]

end Zitter.BoundElectron
