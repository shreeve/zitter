/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParitySpinTie

/-!
# Strict comparison in the outer region of a short-range field
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {n : ℕ}

theorem Electric.outer_force (v : Electric z V Z) (i : e < 1)
    (w : ∃ x, 0 < x ∧ 0 < Z x) :
    ∃ r, 0 < r ∧ e - 1 < V r ∧ 0 < Z r := by
  obtain ⟨a,ha,p⟩ := w
  obtain ⟨x,hx,j⟩ := right_fall (v.gauss a ha).neg
    (neg_lt_zero.mpr (div_pos p (sq_pos_of_pos ha))) (lt_add_one a)
  have q := (neg_lt_neg_iff.mp j).trans_le (v.box x (ha.trans hx.1)).2
  obtain ⟨s,l,t⟩ := exists_between (max_lt q (sub_neg.mpr i))
  obtain ⟨b,hb,g⟩ := ((eventually_ge_atTop a).and (v.vanish.eventually (lt_mem_nhds t))).exists
  obtain ⟨R,u,f⟩ := intermediate_value_Icc hb (v.cont.mono (fun _ hy => ha.trans_le hy.1))
    (show s ∈ Icc (V a) (V b) from ⟨(max_lt_iff.mp l).1.le,g.le⟩)
  have hR := ha.trans_le u.1
  have y : ∃ r, R ≤ r ∧ 0 < Z r := by
    by_contra! m
    apply t.not_ge
    rw [← f]
    apply le_of_tendsto v.vanish
    filter_upwards [eventually_ge_atTop R] with r hr
    apply neg_le_neg_iff.mp
    exact right_segment (F := fun x => -V x) hr
      (v.cont.neg.mono (fun _ hy => hR.trans_le hy.1))
      (fun _ hy => (v.gauss _ (hR.trans_le hy.1)).neg)
      (fun _ hy => neg_nonneg.mpr
        (div_nonpos_of_nonpos_of_nonneg (m _ hy.1) (sq_nonneg _)))
  obtain ⟨r,hr,d⟩ := y
  have o := (v.phase 1 (.inr le_rfl)).potential hR (hR.trans_le hr) hr
  rw [f] at o
  exact ⟨r,hR.trans_le hr,((max_lt_iff.mp l).2.trans_le o),d⟩

theorem Mode.outer (h : Mode k n e V F) (v : Electric z V Z) (hr : 0 < r)
    (p : e - 1 < V r) : F r ∈ Ioo (n * π) (π / 2 + n * π) := by
  refine ⟨?_,(h.bounds v hr).2.2.trans_lt (by linarith only [pi_pos])⟩
  by_contra! i
  have j : edge e + n * π ≤ n * π := by
    apply le_of_tendsto h.far
    filter_upwards [eventually_ge_atTop r] with x hx
    refine (phase_down hr hx h.step (fun y hy => ?_)).1 i
    rw [← zero_add ((n : ℝ) * π),shift_field,phaseField]
    simp only [mul_zero,sin_zero,cos_zero,add_zero]
    linarith only [p,(v.phase _ h.index).potential hr (hr.trans_le hy.1) hy.1]
  linarith only [j,(edge_bounds h.energy).1]

theorem outer_product (a : x ∈ Ioo (n * π) (π / 2 + n * π))
    (b : y ∈ Ioo (n * π) (π / 2 + n * π)) :
    0 < cos x * cos y ∧ -π < x - y := by
  have j {t : ℝ} (p : t ∈ Ioo (n * π) (π / 2 + n * π)) :
      0 < cos (t - n * π) :=
    cos_pos_of_mem_Ioo ⟨by linarith only [p.1,pi_pos],by linarith only [p.2]⟩
  refine ⟨?_,by linarith only [a.1,b.2,pi_pos]⟩
  have f (t : ℝ) : cos t = (-1 : ℝ) ^ n * cos (t - n * π) := by
    rw [← cos_add_nat_mul_pi,sub_add_cancel]
  rw [f x,f y,mul_mul_mul_comm,← sq]
  exact mul_pos (sq_pos_of_ne_zero (by simp)) (mul_pos (j a) (j b))

end Zitter.BoundElectron.Parity
