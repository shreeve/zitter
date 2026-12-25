/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityTop

/-!
# Counting levels below a trial energy without a long-range tail
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {n : ℕ}

theorem Shot.reaches (h : Shot k e V F) (v : Electric z V Z) (he : e ∈ Ico 0 1)
    (q : ∀ M, ∃ x, M ≤ x ∧ π / 4 + n * π ≤ F x) :
    ∃ E ≤ e, ∃ G, Mode k n E V G := by
  obtain ⟨c,R,p,u,a,l⟩ := phase_cut h.index v.subcritical
  obtain ⟨E,i,j,G,d,w⟩ := v.select h.index n ⟨he.1,he.2.le⟩ h q
    (fun t => (he.2.ne t).elim) l p u a
  refine ⟨E,j,G,⟨h.index,d,c,p,u,?_⟩,i,tail_limit v n d ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT a] with r hr
    have b := w _ hr.1
    exact abs_le.mpr ⟨by linarith only [b.1.1,p],by linarith only [b.2.2 hr.2]⟩
  filter_upwards [eventually_gt_atTop 0,v.vanish.eventually
    (lt_mem_nhds (sub_neg.mpr i.2))] with x hx z₀
  exact ⟨(w x hx).2.1.resolve_right (by linarith only [z₀]), (w x hx).1.2⟩

theorem Shot.absent (h : Shot k e V F) (v : Electric z V Z) (he : e ∈ Ico 0 1)
    (a : ¬ ∃ E ≤ e, ∃ G, Mode k n E V G) : ∀ᶠ x in atTop, F x ≤ n * π := by
  have b : ¬ ∀ M, ∃ x, M ≤ x ∧ π / 4 + n * π ≤ F x :=
    fun t => a (h.reaches v he t)
  push Not at b
  obtain ⟨R,m⟩ := b
  obtain ⟨y,j⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    (v.vanish.eventually (lt_mem_nhds (sub_neg.mpr he.2))))
  by_contra u
  refine a ⟨e,le_rfl,F,h,he,tail_limit v n h.step ?_⟩
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop y] with r hr i
  refine ⟨?_,(m r hr).le⟩
  by_contra! t
  apply u
  filter_upwards [eventually_ge_atTop r] with s hs
  refine (phase_down (j r i).1 hs h.step (fun x hx => ?_)).1 t.le
  rw [← zero_add ((n : ℝ) * π),shift_field,phaseField]
  simp only [mul_zero,sin_zero,cos_zero,add_zero]
  linarith only [(j x (i.trans hx.1)).2]

/-- At least n+1 discrete levels in the open gap are at or below e
precisely when the regular shot eventually lies above n times pi. -/
theorem Shot.count (h : Shot k e V F) (v : Electric z V Z) (he : e ∈ Ico 0 1) (n : ℕ) :
    (∃ E ≤ e, ∃ G, Mode k n E V G) ↔ ∀ᶠ x in atTop, n * π < F x := by
  constructor
  · rintro ⟨E,i,G,g⟩
    have b : (n : ℝ) * π < edge E + n * π := by linarith only [(edge_bounds g.energy).1]
    filter_upwards [eventually_gt_atTop 0,g.far.eventually (lt_mem_nhds b)] with x hx j
    exact j.trans_le (g.order h i hx)
  intro q
  by_contra a
  obtain ⟨_,i,j⟩ := (q.and (h.absent v he a)).exists
  exact i.not_ge j

end Zitter.BoundElectron.Parity
