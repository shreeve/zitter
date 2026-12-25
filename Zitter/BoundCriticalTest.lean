/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCriticalEscape
import Zitter.BoundCriticalJoint

/-!
# Exactly when an attraction of finite range binds a specified radial level
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {n : ℕ}

theorem Shot.high (h : Shot k e V F) (v : Electric z V Z) (he : e ∈ Ico 0 1)
    (ha : 0 < a) (p : π / 4 + n * π < F a) :
    ∃ E ≤ e, ∃ G, Mode k n E V G := by
  have w := v.phase _ h.index
  have t : 0 < phaseField k e V a (π / 4) := by
    by_contra! l
    obtain ⟨c,_,u,q⟩ := h.origin
    obtain ⟨b,i,j⟩ := (q.and (Ioc_mem_nhdsGT ha)).exists
    apply p.not_ge
    refine (phase_down j.1 j.2 h.step (fun _ hx => ?_)).1 ?_
    · rw [shift_field]
      exact (w.upper he.1 (j.1.trans_le hx.1) hx.2).1 l
    linarith only [(abs_le.mp i).2,(start_range k).2,u,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) pi_pos.le]
  apply h.reaches v he
  intro M
  refine ⟨max a M,le_max_right _ _,(phase_up ha (le_max_left _ _) h.step (fun _ hx => ?_)).1 p.le⟩
  rw [shift_field]
  exact (w.upper he.1 ha hx.1).2 t.le

theorem Electric.crossing (v : Electric z V Z) (hk : k ≤ -1 ∨ 1 ≤ k)
    (hr : 0 < r) (j : π / 4 + n * π < trial k 1 V r) :
    ∃ e F, Mode k n e V F := by
  have t := (v.trial_continuous hk (le_refl 0) hr) 1 (right_mem_Icc.mpr zero_le_one)
  have p : Tendsto (fun e => trial k e V r) (𝓝[<] 1) (𝓝 (trial k 1 V r)) :=
    t.tendsto.mono_left (nhdsWithin_le_iff.mpr (by
      filter_upwards [Ioo_mem_nhdsLT one_pos] with x hx using Ioo_subset_Icc_self hx))
  obtain ⟨x,i,q⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsLT one_pos)).and (p.eventually (lt_mem_nhds j))).exists
  obtain ⟨e,_,F,h⟩ := (v.trial_spec hk i.2.le).high v ⟨i.1.le,i.2⟩ hr q
  exact ⟨e,F,h⟩

/-- A threshold match itself is excluded. A state with energy strictly
inside the gap exists if and only if the regular threshold shot exceeds
the free boundary angle, evaluated just once at the cutoff radius. -/
theorem Electric.finite_test (v : Electric z V Z) (hk : k ≤ -1 ∨ 1 ≤ k)
    (ha : 0 < a) (p : ∀ x, a ≤ x → V x = 0) (n : ℕ) :
    (∃ e F, Mode k n e V F) ↔ target k n a < trial k 1 V a := by
  have t := v.trial_spec hk le_rfl
  constructor
  · rintro ⟨e,F,h⟩
    exact (h.outside ha p).trans (h.before t h.energy.2 ha)
  intro j
  obtain ⟨x,hx,q⟩ := t.escape ha (fun x hx => (p x hx).le) j
  exact v.crossing hk (ha.trans_le hx) q

/-- The same test on a field of unbounded support. Crossing anywhere
is sufficient. Failure to bind requires the bound at every radius. -/
theorem Electric.test (v : Electric z V Z) (hk : k ≤ -1 ∨ 1 ≤ k) (n : ℕ) :
    (∃ e F, Mode k n e V F) ↔ ∃ r, 0 < r ∧ target k n r < trial k 1 V r := by
  have t := v.trial_spec hk le_rfl
  constructor
  · rintro ⟨e,F,h⟩
    have m := (h.far.sub (target_limit k n)).eventually
      (lt_mem_nhds (sub_pos.mpr (lt_add_of_pos_left _ (edge_bounds h.energy).1)))
    obtain ⟨r,hr,i⟩ := ((eventually_gt_atTop 0).and m).exists
    exact ⟨r,hr,(sub_pos.mp i).trans (h.before t h.energy.2 hr)⟩
  rintro ⟨r,hr,i⟩
  obtain ⟨x,hx,q⟩ := t.escape hr (fun _ hx => (v.box _ (hr.trans_le hx)).2) i
  exact v.crossing hk (hr.trans_le hx) q

end Zitter.BoundElectron.Parity
