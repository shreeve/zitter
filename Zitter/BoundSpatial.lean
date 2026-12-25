/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundKinetic

/-!
# Strict radial decrease of the overlap density of two different nuclei
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z t r : ℝ} {V W : ℝ → ℝ} {a b : Orbital}

/-- The spatial density in a two-state radial Lagrange identity. -/
def spatialPair (a b : Orbital) (r : ℝ) := mixed a b r / r ^ 2

theorem Fits.pair_pos (f : Fits m z V a) (g : Fits m t W b) (hr : 0 < r) :
    0 < mixed a b r :=
  add_pos (mul_pos (f.pos r hr) (g.pos r hr)) (mul_pos (f.small_pos hr) (g.small_pos hr))

theorem Fits.skew (f : Fits m z V a) (g : Fits m t W b) (hr : 0 < r)
    (u : 0 ≤ a.P r * b.Q r - a.Q r * b.P r) :
    r * (a.E - V r - (b.E - W r)) * (a.P r * b.Q r - a.Q r * b.P r) <
      4 * a.Q r * b.Q r + 2 * m * r * (a.P r * b.Q r + a.Q r * b.P r) := by
  have p := mul_pos (f.pos r hr) (g.small_pos hr)
  have q := mul_pos (f.small_pos hr) (g.pos r hr)
  have k := mul_pos f.mass hr
  have i := mul_nonneg (mul_pos hr
    (sub_pos.mpr (lt_of_le_of_lt (g.bounds _ hr).2 g.energy))).le u
  have j := mul_pos (mul_pos hr
    (sub_pos.mpr (lt_of_le_of_lt (f.bounds _ hr).2 f.energy))) q
  linarith only [i, j, mul_le_mul_of_nonneg_right (f.kinetic hr) (g.small_pos hr).le,
    mul_pos k p, mul_pos k q, mul_pos (f.small_pos hr) (g.small_pos hr)]

/-- The mixed spatial density, including both lower components, has negative
derivative even when the two potentials cross, have arbitrarily deep cores,
or have a point singularity. No ordering of either pair is needed. -/
theorem Fits.spatial_derivative (f : Fits m z V a) (g : Fits m t W b) (hr : 0 < r) :
    HasDerivAt (spatialPair a b) (deriv (spatialPair a b) r) r ∧
      deriv (spatialPair a b) r < 0 := by
  let N := r * (a.E - V r - (b.E - W r)) * (a.P r * b.Q r - a.Q r * b.P r) -
      (4 * a.Q r * b.Q r + 2 * m * r * (a.P r * b.Q r + a.Q r * b.P r))
  have n : N < 0 := by
    unfold N
    rcases le_total (a.Q r * b.P r) (a.P r * b.Q r) with h|h
    · exact sub_neg.mpr (f.skew g hr (sub_nonneg.mpr h))
    have t := g.skew f hr (sub_nonneg.mpr (by linarith only [h]))
    linarith only [t]
  have d : HasDerivAt (spatialPair a b) (N / r ^ 3) r := by
    have u := ((f.radial.upper r hr).mul (g.radial.upper r hr)).fun_add
      ((f.radial.lower r hr).mul (g.radial.lower r hr))
    refine (u.fun_div ((hasDerivAt_id' r).pow 2) (pow_ne_zero 2 hr.ne')).congr_deriv ?_
    simp only [N, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  rw [d.deriv]
  exact ⟨d, div_neg_of_neg_of_pos n (by positivity)⟩

theorem Fits.spatial_decreasing (f : Fits m z V a) (g : Fits m t W b) :
    StrictAntiOn (spatialPair a b) (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun _ hr => (f.spatial_derivative g hr).1.continuousAt.continuousWithinAt)
    (fun _ hr => (f.spatial_derivative g (interior_subset hr)).2)

end Zitter.BoundElectron
