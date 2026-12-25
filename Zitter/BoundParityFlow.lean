/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParitySelect

/-!
# A nonzero regular solution is in the positive-flow sector at infinity
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

theorem density_later (h : Channel k 1 e V P Q) (ha : 0 < a) (i : a ≤ r)
    (p : 0 < density P Q a) : 0 < density P Q r := by
  let K := 2 * |k| / a + 2
  have j (x : ℝ) (hx : x ∈ Icc a r) :
      -(-2 * k * (balance P Q x / x) - 2 * 1 * flow P Q x) ≤ K * |-density P Q x| := by
    have xp := ha.trans_le hx.1
    have u := (div_le_div_of_nonneg_right (balance_abs P Q x) xp.le).trans
      (div_le_div_of_nonneg_left (show 0 ≤ density P Q x by unfold density; positivity) ha hx.1)
    have y : k * (balance P Q x / x) ≤ |k| * (density P Q x / a) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_div,abs_of_pos xp]
      exact mul_le_mul_of_nonneg_left u (abs_nonneg _)
    rw [abs_neg,abs_of_nonneg (show 0 ≤ density P Q x by unfold density; positivity)]
    unfold K
    simp only [div_eq_mul_inv] at y ⊢
    linarith only [y,(le_abs_self _).trans (flow_abs P Q x)]
  have t := scalar_barrier (F := fun x => -density P Q x) ha i
    (fun _ hx => (h.density_step hx).neg) j
  exact lt_of_not_ge (fun y => p.not_ge (neg_nonneg.mp (t.2 (neg_nonneg.mpr y))))

theorem tail_live (h : Channel k 1 e V P Q) (b : Regular P Q) :
    ∀ᶠ r in atTop, 0 < density P Q r := by
  obtain ⟨x,i,w⟩ := b.live
  have l : 0 < density P Q x := by
    unfold density
    rcases w with j|j
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero j) (sq_nonneg _)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero j)
  filter_upwards [eventually_ge_atTop x] with y hy using density_later h i hy l

theorem tail_flow (v : Electric z V Z) (h : Channel k 1 e V P Q) (b : Regular P Q)
    (he : e ∈ Ico (0 : ℝ) 1) : ∀ᶠ r in atTop, 0 < flow P Q r := by
  have j : ∀ᶠ r in atTop, 2 * (e - V r) * balance P Q r - 2 * 1 * density P Q r < 0 := by
    filter_upwards [eventually_gt_atTop 0,tail_live h b,
      v.vanish.eventually (lt_mem_nhds (sub_neg.mpr he.2))] with r hr p u
    have a := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (balance_abs P Q r))
      (sub_nonneg.mpr ((v.box r hr).2.trans he.1))
    change e - 1 < V r at u
    linarith only [a,mul_lt_mul_of_pos_right u p]
  obtain ⟨a,i⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and j)
  have l (r : ℝ) (hr : a ≤ r) : 0 ≤ flow P Q r := by
    refine from_right (i _ hr).1 ?_ (fun _ hx => h.flow_step hx)
      (fun _ w => (i _ (hr.trans w)).2.le)
    simpa using! (b.rightP.const_mul 2).mul b.rightQ
  filter_upwards [eventually_gt_atTop a] with r hr
  refine (l _ hr.le).lt_of_ne ?_
  intro w
  have m : IsLocalMin (flow P Q) r := by
    filter_upwards [lt_mem_nhds hr] with x hx using w.ge.trans (l _ (le_of_lt hx))
  exact (i r hr.le).2.ne (m.hasDerivAt_eq_zero (h.flow_step (i _ hr.le).1))

end Zitter.BoundElectron.Parity
