/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSpatial

/-!
# An area comparison principle for crossing nuclear potentials
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z t C : ℝ} {V W H : ℝ → ℝ} {a b : Orbital}

theorem area_limit {l : Filter ℝ} (p : ∀ᶠ r in l, 0 < r)
    (u : ∀ r, 0 < r → 0 ≤ H r ∧ H r ≤ C * r ^ 2)
    (d : ∀ r, 0 < r → 0 < mixed a b r)
    (i : Tendsto a.P l (𝓝 0)) (j : Tendsto a.Q l (𝓝 0))
    (k : Tendsto b.P l (𝓝 0)) (n : Tendsto b.Q l (𝓝 0)) :
    Tendsto (fun r => a.P r * b.Q r - a.Q r * b.P r + H r * spatialPair a b r) l (𝓝 0) := by
  have v : Tendsto (mixed a b) l (𝓝 0) := by
    simpa only [mul_zero, add_zero] using! (i.mul k).add (j.mul n)
  have x : Tendsto (fun r => H r * spatialPair a b r) l (𝓝 0) := by
    have h := v.const_mul C
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
    · filter_upwards [p] with r hr using mul_nonneg (u _ hr).1
        (div_nonneg (d _ hr).le (sq_nonneg _))
    · filter_upwards [p] with r hr
      rw [spatialPair, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hr)]
      exact (mul_le_mul_of_nonneg_right (u _ hr).2 (d r hr).le).trans_eq (by ring)
  simpa only [mul_zero, sub_zero, add_zero] using ((i.mul n).sub (j.mul k)).add x

/-- Let H be the cumulative volume-weighted difference of the potentials.
Nonnegative area at all radii orders the two least energies. A strictly positive
area at even one radius makes the comparison strict. -/
theorem Fits.area_order (f : Fits m z V a) (g : Fits m t W b)
    (u : ∀ r, 0 < r → 0 ≤ H r ∧ H r ≤ C * r ^ 2)
    (d : ∀ r, 0 < r → HasDerivAt H (r ^ 2 * (W r - V r)) r) :
    a.E ≤ b.E ∧ (a.E = b.E → ∀ r, 0 < r → H r = 0) := by
  let F := fun r => a.P r * b.Q r - a.Q r * b.P r + H r * spatialPair a b r
  let D := fun r => (b.E - a.E) * mixed a b r + H r * deriv (spatialPair a b) r
  have v := fun r hr => f.pair_pos g (r := r) hr
  have h (r : ℝ) (hr : 0 < r) : HasDerivAt F (D r) r := by
    refine ((f.radial.wronskian g.radial hr).fun_add
      ((d r hr).mul (f.spatial_derivative g hr).1)).congr_deriv ?_
    rw [show r ^ 2 * (W r - V r) * spatialPair a b r =
        (W r - V r) * mixed a b r by unfold spatialPair; field_simp]
    unfold D mixed
    ring
  have l : Tendsto F (𝓝[>] 0) (𝓝 0) := area_limit self_mem_nhdsWithin u v
    f.regular.leftP f.regular.leftQ g.regular.leftP g.regular.leftQ
  have j : Tendsto F atTop (𝓝 0) := area_limit (eventually_gt_atTop _) u v
    f.regular.rightP f.regular.rightQ g.regular.rightP g.regular.rightQ
  rcases lt_or_ge a.E b.E with x|x
  · exact ⟨x.le, fun e => (x.ne e).elim⟩
  have y (r : ℝ) (hr : 0 < r) : D r ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr x) (v _ hr).le)
      (mul_nonpos_of_nonneg_of_nonpos (u r hr).1 (f.spatial_derivative g hr).2.le)
  have e (r : ℝ) (hr : 0 < r) : D r = 0 := by
    have n : 0 ≤ -F r := from_left (H := fun r => -F r) hr (by simpa using l.neg)
      (fun _ q => (h _ q).neg) (fun _ q _ => neg_nonneg.mpr (y _ q))
    have localMin : IsLocalMin F r := by
      filter_upwards [lt_mem_nhds hr] with s hs
      exact (neg_nonneg.mp n).trans (from_right hs j h
        (fun z t => y z ((mem_Ioi.mp hs).trans_le t)))
    exact localMin.hasDerivAt_eq_zero (h _ hr)
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ (v 1 one_pos)
    have w := e 1 one_pos
    unfold D at w
    linarith only [w, mul_nonpos_of_nonneg_of_nonpos (u 1 one_pos).1
      (f.spatial_derivative g one_pos).2.le]
  · intro he r hr
    have w := e r hr
    unfold D at w
    rw [he, sub_self, zero_mul, zero_add, mul_eq_zero] at w
    exact w.resolve_right (f.spatial_derivative g hr).2.ne

end Zitter.BoundElectron
