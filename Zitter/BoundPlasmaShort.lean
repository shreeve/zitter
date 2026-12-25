/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaBarrier

/-!
# The shortest screening lengths bind no state in the chosen channel
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}


theorem short_rail (hk : k ≤ -1 ∨ 1 ≤ k) (hr : 0 < r) (i : r ≤ 1 / 4) :
    ∃ a, |a| ≤ r ∧ 0 < margin k a ∧ startAngle k + π / 4 ≤ arctan (a / r) := by
  rcases hk with j|j
  · refine ⟨r,(abs_of_pos hr).le,mul_pos_of_neg_of_neg (neg_lt_zero.mpr hr)
      (by linarith only [i,j]),?_⟩
    rw [startAngle,ite_eq_left (show k < 0 by linarith only [j]),zero_add,div_self hr.ne',
      arctan_one]
  refine ⟨-r,by rw [abs_neg,abs_of_pos hr],mul_pos (neg_pos.mpr (neg_lt_zero.mpr hr))
    (by linarith only [i,j]),?_⟩
  rw [startAngle,ite_eq_right (show ¬ k < 0 by linarith only [j]),neg_div,
    div_self hr.ne',arctan_neg,arctan_one]
  linarith only

theorem Cloud.small (h : Cloud z B C) (hk : k ≤ -1 ∨ 1 ≤ k) :
    ∃ d, 0 < d ∧ ∀ n : ℕ, ¬ Binds k n (B d) := by
  obtain ⟨c,R,hc,cu,hR,b⟩ := phase_cut hk h.subcritical
  let r := min R (1 / 4)
  have hr : 0 < r := lt_min hR (by norm_num)
  obtain ⟨a,i,j,w⟩ := short_rail hk hr (min_le_right R _)
  let d := margin k a / 2 / z
  have p := h.pos
  have hd : 0 < d := by unfold d; positivity
  have v := h.electric hd
  have f := v.trial_spec hk le_rfl
  have l := (f.band v (a := 0) le_rfl (right_mem_Icc.mpr zero_le_one) hc cu hR
    (by simpa using b) ⟨hr,min_le_left R _⟩).2
  refine ⟨d,hd,fun n => f.excludes hr i j (fun _ hx => ?_) ?_⟩
  · exact (h.short hd (hr.trans_le hx)).trans_eq (mul_div_cancel₀ _ p.ne')
  rw [rail]
  linarith only [l,cu,w,show 0 ≤ (n : ℝ) * π by positivity]

theorem Cloud.large (h : Cloud z B C) (hk : k ≤ -1 ∨ 1 ≤ k) (n : ℕ) :
    ∃ d, 0 < d ∧ Binds k n (B d) := by
  have u := h.subcritical
  have p := h.pos
  obtain ⟨e,F,f⟩ := (point_field p u).exists_mode hk n
  have t := (f.far.sub (target_limit k n)).eventually
    (lt_mem_nhds (sub_pos.mpr (lt_add_of_pos_left _ (edge_bounds f.energy).1)))
  obtain ⟨s,hs,j⟩ := ((eventually_gt_atTop 0).and t).exists
  let d := z / (1 - e)
  have hd := div_pos p (sub_pos.mpr f.energy.2)
  have v := h.electric hd
  refine ⟨d,hd,(v.test hk n).mpr ⟨s,hs,(sub_pos.mp j).trans_le
    (f.local_order (v.trial_spec hk le_rfl) (fun _ hx => ?_) hs)⟩⟩
  have w := h.deep hd hx.1
  rw [div_div_cancel₀ p.ne'] at w
  linarith only [w]

end Zitter.BoundElectron.Parity
