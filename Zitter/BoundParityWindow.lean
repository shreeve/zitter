/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityRelative

/-!
# The relative angle can only cross a multiple of pi upwards
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


theorem Pair.cross (h : Pair k e V F G) (p : sin a = 0) (hr : 0 < r)
    (t : relative k F G r = a) : 0 < speed k F G r := by
  rw [speed,t,p,zero_div,mul_zero,zero_add]
  exact div_pos h.pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (sq_nonneg _))

theorem Pair.window (h : Pair k e V F G) :
    ∀ᶠ r in 𝓝[>] 0, relative k F G r ∈ Ioo 0 π := by
  filter_upwards [h.initial,h.start,self_mem_nhdsWithin] with r hr j i
  have a := arctan_pos.mpr (div_pos h.pos (mem_Ioi.mp i))
  have b := arctan_lt_pi_div_two (k/r)
  have p := (relative_sign h.pos F G r).mp hr
  unfold relative at *
  refine ⟨?_,by linarith only [a,j.2.2]⟩
  by_contra! u
  exact p.not_ge (sin_nonpos_of_nonpos_of_neg_pi_le u
    (by linarith only [b,j.2.1,pi_pos]))

theorem Pair.ahead (h : Pair k e V F G) (hr : 0 < r) : 0 < relative k F G r := by
  obtain ⟨s,p,i⟩ := (h.window.and (Ioo_mem_nhdsGT hr)).exists
  exact upwards i.1 i.2.le (fun _ hx => h.relative_step hx)
    (fun _ hx => h.cross sin_zero hx) p.1

theorem Pair.below (h : Pair k e V F G) (p : ∀ x, 0 < x → response k F G x < 0)
    (hr : 0 < r) : relative k F G r < π := by
  by_contra! w
  obtain ⟨s,q,i⟩ := (h.window.and (Ioo_mem_nhdsGT hr)).exists
  obtain ⟨x,hx,j,_⟩ := first_contact i.1 i.2.le (fun _ hy => h.relative_step hy) q.2 w
  have t := (relative_sign h.pos F G x).mp (p x (i.1.trans hx.1))
  rw [j,sin_pi] at t
  exact lt_irrefl _ t

theorem Pair.past (h : Pair k e V F G) (hr : 0 < r) (i : r < s)
    (p : π ≤ relative k F G r) : π < relative k F G s :=
  crosses hr i (fun _ hx => h.relative_step hx) (fun _ hx => h.cross sin_pi hx) p

theorem Pair.trapped (h : Pair k e V F G)
    (p : ∀ᶠ x in atTop, relative k F G x < π) (hr : 0 < r) : response k F G r < 0 := by
  rw [relative_sign h.pos]
  refine sin_pos_of_pos_of_lt_pi (h.ahead hr) ?_
  by_contra! w
  obtain ⟨s,i,j⟩ := ((eventually_gt_atTop r).and p).exists
  exact j.not_ge (h.past hr i w).le

end Zitter.BoundElectron.Parity
