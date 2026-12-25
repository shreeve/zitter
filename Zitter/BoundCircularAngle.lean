/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundChannelMinimum

/-!
# A pointwise angle bound for the negative angular branch
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Wronskian of the negative-branch solution with its point counterpart.
The point charge is k*s. -/
theorem Channel.circular_cross (h : Channel (-k) 1 E V P Q)
    (ha : 0 < s) (hu : s < 1) (hr : 0 < r) :
    let C := coulombFactor (k * root s) s
    HasDerivAt (fun x => C x * (ratio s * P x - Q x))
      (C r * (P r + ratio s * Q r) * (V r - point (k * s) r - (E - root s))) r := by
  intro C
  refine ((coulombFactor_slope (k * root s) s hr).mul
    (((h.upper r hr).const_mul (ratio s)).sub (h.lower r hr))).congr_deriv ?_
  dsimp only [C, point, Pi.sub_apply]
  field_simp
  linear_combination coulombFactor (k * root s) s r *
    ((k * P r - r * Q r) * ratio_right s -
      (k * Q r + r * P r) * ratio_left ha hu)

/-- The angle of the lowest negative-index state can never exceed the
Coulomb angle at any reference energy below it. This bound needs
no comparison of the two charges or even the two potentials. -/
theorem Channel.circular_bound (h : Channel (-k) 1 E V P Q) (l : Regular P Q)
    (hk : 0 < k) (ha : 0 < s) (hu : s < 1)
    (p : ∀ x, 0 < x → 0 < P x ∧ 0 ≤ Q x) (j : Source V)
    (i : root s ≤ E) (hr : 0 < r) :
    Q r / P r ∈ Icc 0 (ratio s) := by
  let C := coulombFactor (k * root s) s
  have q (x : ℝ) (hx : 0 < x) : 0 ≤ C x * (P x + ratio s * Q x) :=
    mul_nonneg (coulombFactor_pos _ _ hx).le (add_nonneg (p x hx).1.le
      (mul_nonneg (ratio_pos ha).le (p x hx).2))
  let H := fun x => -x * V x + x * (E - root s)
  have d : MonotoneOn H (Ioi 0) := fun _ hx _ hy t =>
    add_le_add (j.charge hx hy t) (mul_le_mul_of_nonneg_right t (sub_nonneg.mpr i))
  have b (x : ℝ) (hx : 0 < x) :
      (V x - point (k * s) x - (E - root s)) * x = k * s - H x := by
    unfold H point
    field_simp
    ring
  have w := coulombFactor_limits (mul_pos hk (root_pos ha hu)) ha
  have a : 0 ≤ C r * (ratio s * P r - Q r) := by
    rcases le_total (H r) (k * s) with t|t
    · apply from_left hr _ (fun _ hx => h.circular_cross ha hu hx)
      · intro x hx xr
        refine mul_nonneg (q x hx) (nonneg_of_mul_nonneg_left ?_ hx)
        rw [b x hx]
        exact sub_nonneg.mpr ((d hx hr xr).trans t)
      simpa using! w.1.mul ((l.leftP.const_mul (ratio s)).sub l.leftQ)
    apply from_right hr _ (fun _ hx => h.circular_cross ha hu hx)
    · intro x xr
      have hx := hr.trans_le xr
      refine mul_nonpos_of_nonneg_of_nonpos (q x hx) (nonpos_of_mul_nonpos_left ?_ hx)
      rw [b x hx]
      exact sub_nonpos.mpr (t.trans (d hr hx xr))
    simpa using! w.2.mul ((l.rightP.const_mul (ratio s)).sub l.rightQ)
  exact ⟨div_nonneg (p r hr).2 (p r hr).1.le, (div_le_iff₀ (p r hr).1).mpr
    (sub_nonneg.mp (nonneg_of_mul_nonneg_right a (coulombFactor_pos _ _ hr)))⟩

end Zitter.BoundElectron
