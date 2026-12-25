/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParitySpinBarrier

/-!
# The upper energy cannot belong to the lower total angular momentum
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {n : ℕ}

theorem SpinPair.no_lead (h : SpinPair k e V F G) (v : Electric z V Z) (ha : 0 < a)
    (p : ∀ᶠ r in atTop, a < G r - F r) : False := by
  obtain ⟨r,hr,i⟩ := ((eventually_gt_atTop 0).and p).exists
  have j := cos_lt_cos_of_nonneg_of_le_pi le_rfl (i.trans (h.below v hr)).le ha
  rw [cos_zero] at j
  have b := sub_pos.mpr j
  obtain ⟨s,⟨hs,g⟩,f⟩ := (((eventually_gt_atTop 0).and p).and
    (eventually_gt_atTop ((2 * k + 1) / (1 - cos a)))).exists
  have y := h.below v hs
  have q := h.barrier v hs (ha.trans g) y (fun _ hx => (h.below v hx.1).le)
  have l := cos_le_cos_of_nonneg_of_le_pi ha.le y.le g.le
  have w := mul_le_mul_of_nonneg_left (sin_le_one (G s - F s))
    (show 0 ≤ 2 * k + 1 by linarith only [h.index])
  linarith only [q,w,(div_lt_iff₀ b).mp f,mul_le_mul_of_nonneg_left l hs.le,mul_pos hs b]

theorem spin_le (v : Electric z V Z) (hk : 1 ≤ k)
    (f : Mode k n e V F) (g : Mode (-(k + 1)) n E V H) : e ≤ E := by
  by_contra! i
  obtain ⟨G,l⟩ := v.launch g.index ⟨f.energy.1,f.energy.2.le⟩
  have h : SpinPair k e V F G := ⟨hk,⟨f.energy.1,f.energy.2.le⟩,f.toShot,l⟩
  have d := g.far.sub f.far
  rw [add_sub_add_right_eq_sub] at d
  have q := sub_pos.mpr (edge_strict g.energy f.energy i)
  refine h.no_lead v (half_pos q) ?_
  filter_upwards [eventually_gt_atTop 0,d.eventually (lt_mem_nhds (half_lt_self q))] with r hr y
  exact lt_of_lt_of_le y (sub_le_sub_right (g.order l i.le hr) _)

theorem Ion.outside (v : Ion z V Z) (R : ℝ) :
    ∃ x, R < x ∧ 0 < x ∧ 0 < Z x := by
  let s := max 1 R + 1
  have p : 1 ≤ s := (le_max_left _ _).trans (le_add_of_nonneg_right one_pos.le)
  have a : 0 < s := one_pos.trans_le p
  obtain ⟨y,hy,t⟩ := v.tail
  have b : V s < 0 := by
    have i := hy.trans_le (t s p)
    unfold effective at i
    by_contra! j
    exact i.not_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a.le) j)
  by_contra! f
  apply b.not_ge
  apply le_of_tendsto v.vanish
  filter_upwards [eventually_ge_atTop s] with r hr
  have i : ContinuousOn (fun x => -V x) (Icc s r) :=
    v.cont.neg.mono (fun _ hx => a.trans_le hx.1)
  apply neg_le_neg_iff.mp
  refine right_segment (F := fun x => -V x) hr i (fun x hx => (v.gauss x (a.trans_le hx.1)).neg) ?_
  intro x hx
  apply neg_nonneg.mpr
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  exact f _ (((le_max_right 1 R).trans_lt (lt_add_one _)).trans_le hx.1) (a.trans_le hx.1)

end Zitter.BoundElectron.Parity
