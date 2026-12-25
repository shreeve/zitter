/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundConcavity

/-!
# All angular channels of the central Dirac equation
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

/-- Partial-wave equations in the same lower-component convention as
`Radial`. The physical indices are nonzero integers. We use real indices of
absolute value at least one so that the comparison applies more broadly.
Separation into partial waves is a stated input beyond the 1s channel. -/
structure Channel (k m E : ℝ) (V P Q : ℝ → ℝ) : Prop where
  index : k ≤ -1 ∨ 1 ≤ k
  upper : ∀ r : ℝ, 0 < r → HasDerivAt P (-k * P r / r - (m + E - V r) * Q r) r
  lower : ∀ r : ℝ, 0 < r → HasDerivAt Q ((E - m - V r) * P r + k * Q r / r) r

variable {m z k E r : ℝ} {V P Q : ℝ → ℝ} {a : Orbital}

theorem Radial.channel (g : Radial m E V P Q) : Channel (-1) m E V P Q := by
  refine ⟨Or.inl le_rfl, fun r hr => (g.upper r hr).congr_deriv ?_,
    fun r hr => (g.lower r hr).congr_deriv ?_⟩ <;> ring

theorem no_zero_channel : ¬ Channel 0 m E V P Q := by
  intro h
  rcases h.index with e | e <;> norm_num at e

/-- The angular square completion uses this denominator. Its right derivative
exists even for singular continuous charge laws or atoms at a positive radius. -/
def angularScale (m E : ℝ) (V : ℝ → ℝ) (r : ℝ) := (m + E) * r + effective V r

theorem angularScale_eq (m E : ℝ) (V : ℝ → ℝ) (r : ℝ) :
    angularScale m E V r = (m + E - V r) * r := by unfold angularScale effective; ring

theorem Fits.scale_pos (f : Fits m z V a) (hr : 0 < r) :
    0 < angularScale m a.E V r := by
  rw [angularScale_eq]
  exact mul_pos (by linarith [f.energy, f.mass, (f.bounds r hr).2]) hr

theorem Fits.scale_right (f : Fits m z V a) (hr : 0 < r) :
    ∃ u, 0 < u ∧ HasDerivWithinAt (angularScale m a.E V) u (Ici r) r := by
  have e : r ∈ interior (Ioi (0 : ℝ)) := mem_interior_iff_mem_nhds.mpr (lt_mem_nhds hr)
  have a' : DifferentiableWithinAt ℝ (effective V) (Ioi r) r := by
    simpa using (f.concave.neg.differentiableWithinAt_Ioi_of_mem_interior e).neg
  have j : MonotoneOn (effective V) (Ioi r) :=
    f.source.charge.mono (Ioi_subset_Ioi hr.le)
  refine ⟨(m + a.E) * 1 + derivWithin (effective V) (Ioi r) r,
    add_pos_of_pos_of_nonneg (by linarith [f.mass, f.energy]) j.derivWithin_nonneg, ?_⟩
  exact (((hasDerivAt_id' r).const_mul (m + a.E)).hasDerivWithinAt.add
    a'.hasDerivWithinAt).Ici_of_Ioi

/-- A continuous function vanishing at both ends of the ray cannot have an
everywhere nonpositive right derivative unless that derivative vanishes. -/
theorem right_rigidity {F : ℝ → ℝ} (l : Tendsto F (𝓝[>] 0) (𝓝 0))
    (u : Tendsto F atTop (𝓝 0)) (c : ContinuousOn F (Ioi 0))
    (d : ∀ r, 0 < r → ∃ x, HasDerivWithinAt F x (Ici r) r ∧ x ≤ 0) :
    ∀ r, 0 < r → ∀ x, HasDerivWithinAt F x (Ici r) r → x = 0 := by
  have h : AntitoneOn F (Ioi 0) := by
    intro s hs t _ i
    have p : Icc s t ⊆ Ioi 0 := fun _ h => (mem_Ioi.mp hs).trans_le h.1
    have j (r : ℝ) (hr : r ∈ Ico s t) :
        HasDerivWithinAt F (derivWithin F (Ici r) r) (Ici r) r ∧
        derivWithin F (Ici r) r ≤ 0 := by
      obtain ⟨x, dx, hx⟩ := d r (p (Ico_subset_Icc_self hr))
      rw [dx.derivWithin (uniqueDiffWithinAt_Ici r)]
      exact ⟨dx, hx⟩
    exact image_le_of_deriv_right_le_deriv_boundary (c.mono p)
      (fun r hr => (j r hr).1) (B := fun _ => F s) le_rfl continuousOn_const
      (fun r _ => (hasDerivAt_const r (F s)).hasDerivWithinAt)
      (fun r hr => (j r hr).2) (right_mem_Icc.mpr i)
  have y (r : ℝ) (hr : 0 < r) : F r = 0 := by
    apply le_antisymm
    · apply le_of_tendsto_of_tendsto tendsto_const_nhds l
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
        with s hs i using h hs hr (le_of_lt i)
    · apply le_of_tendsto_of_tendsto u tendsto_const_nhds
      filter_upwards [eventually_ge_atTop r] with s hs using h hr (hr.trans_le hs) hs
  intro r hr x hx
  have v : HasDerivAt F 0 r := (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hr] with s hs using y s hs)
  exact (hx.derivWithin (uniqueDiffWithinAt_Ici r)).symm.trans
    (v.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici r))

end Zitter.BoundElectron
