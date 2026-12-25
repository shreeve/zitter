/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFourthArea

/-!
# Convexity of the spatial probability density in squared radius
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z r : ℝ} {V : ℝ → ℝ} {a : Orbital}

/-- Negated derivative of the spatial density divided by r. Thus half
of this quantity is the magnitude of its slope in squared radius. -/
def steepness (m : ℝ) (a : Orbital) (r : ℝ) :=
  4 * ((a.Q r / r ^ 2) ^ 2 + m * (a.P r / r) * (a.Q r / r ^ 2))

theorem Fits.spatial_step (f : Fits m z V a) (hr : 0 < r) :
    HasDerivAt (spatialPair a a) (-(r * steepness m a r)) r := by
  have e : spatialPair a a = fun r => density a.P a.Q r / r ^ 2 := by
    funext x
    simp only [spatialPair, mixed, density, sq]
  rw [e]
  refine ((f.radial.density_deriv hr).fun_div ((hasDerivAt_id' r).pow 2)
    (pow_ne_zero 2 hr.ne')).congr_deriv ?_
  simp only [steepness, density, balance, flow, Pi.pow_apply, Nat.cast_ofNat,
    Nat.reduceSub, pow_one]
  field_simp
  ring

theorem Fits.steepness_step (f : Fits m z V a) (hr : 0 < r) :
    0 < steepness m a r ∧ HasDerivAt (steepness m a) (deriv (steepness m a) r) r ∧
      deriv (steepness m a) r < 0 := by
  let X := fun s => a.P s / s
  let Y := fun s => a.Q s / s ^ 2
  let u := -(m + a.E - V r) * a.Q r / r
  let v := ((a.E - m - V r) * a.P r * r - 3 * a.Q r) / r ^ 3
  have p := f.pos r hr
  have q := f.small_pos hr
  have hm := f.mass
  have i : 0 < X r := div_pos p hr
  have j : 0 < Y r := div_pos q (sq_pos_of_pos hr)
  have s : u < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (neg_neg_of_pos (by linarith [f.energy, (f.bounds _ hr).2])) q) hr
  have t : v ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (f.kinetic hr)) (by positivity)
  have dx : HasDerivAt X u r := by
    refine ((f.radial.upper _ hr).fun_div (hasDerivAt_id' r) hr.ne').congr_deriv ?_
    unfold u
    field_simp
    ring
  have dy : HasDerivAt Y v r := by
    refine ((f.radial.lower _ hr).fun_div ((hasDerivAt_id' r).pow 2)
      (pow_ne_zero 2 hr.ne')).congr_deriv ?_
    simp only [v, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  have d : HasDerivAt (steepness m a) _ r :=
    ((dy.pow 2).add ((dx.const_mul m).mul dy)).const_mul 4
  rw [d.deriv]
  refine ⟨by unfold steepness; positivity, d, ?_⟩
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  exact mul_neg_of_pos_of_neg (by norm_num) (add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) t)
    (add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hm s) j)
      (mul_nonpos_of_nonneg_of_nonpos (mul_pos hm i).le t)))

end Zitter.BoundElectron
