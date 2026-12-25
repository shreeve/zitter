/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCriticalShell

/-!
# One-way crossing of the threshold as the neutral shell expands
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {n : ℕ}

theorem rim_rises (p : 0 < z) (u : z < 1) (hk : k ≤ -1 ∨ 1 ≤ k)
    (hr : 0 < r) (i : r < s) (w : target k n r ≤ rim z k r) :
    target k n s < rim z k s := by
  have v := point_field p u
  have f := v.trial_spec hk (sub_le_self 1 (div_pos p hr).le)
  have g := v.trial_spec hk (sub_le_self 1 (div_pos p (hr.trans i)).le)
  unfold rim at *
  refine g.over_free hr i.le ?_ (w.trans_lt (f.before g
    (sub_lt_sub_left (div_lt_div_of_pos_left p hr i) 1) hr))
  intro x hx
  rw [point,neg_div]
  linarith only [div_le_div_of_nonneg_left p.le (hr.trans_le hx.1) hx.2]

theorem small_rim (p : 0 < z) (u : z < 1) (hk : k ≤ -1 ∨ 1 ≤ k) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ rim z k r < target k n r := by
  obtain ⟨c,R,hc,cu,hR,h⟩ := phase_cut hk u
  let r := min R (1 / 4)
  have hr : 0 < r := lt_min hR (by norm_num)
  have v := neutral_field p u r
  have b := ((v.trial_spec hk le_rfl).band v (a := 0) le_rfl
    (right_mem_Icc.mpr zero_le_one) hc cu hR (by simpa using h)
    ⟨hr,min_le_left R _⟩).2
  refine ⟨r,hr,?_⟩
  rw [← shift_at_shell p u hk hr]
  have t : 0 ≤ (n : ℝ) * π := by positivity
  rcases hk with j|j
  · have w : 1 ≤ freeScale k / r := by
      rw [le_div_iff₀ hr,one_mul]
      exact (min_le_right R _).trans (le_max_of_le_right (by linarith only [j]))
    have i := arctan_mono w
    rw [arctan_one] at i
    rw [startAngle,ite_eq_left (show k < 0 by linarith)] at b
    unfold target
    linarith only [i,b,t,cu]
  · rw [target_plus j]
    rw [startAngle,ite_eq_right (by linarith)] at b
    linarith only [b,t,cu,pi_pos]

theorem large_rim (p : 0 < z) (u : z < 1) (hk : k ≤ -1 ∨ 1 ≤ k) (n : ℕ) :
    ∀ᶠ r : ℝ in atTop, target k n r < rim z k r := by
  have v := point_field p u
  obtain ⟨F,f⟩ := v.mode hk n
  have i : Tendsto (fun r : ℝ => 1 - z / r) atTop (𝓝 1) := by
    simpa using! (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := z)).div_atTop tendsto_id)
  have q := (f.far.sub (target_limit k n)).eventually
    (lt_mem_nhds (sub_pos.mpr (lt_add_of_pos_left _ (edge_bounds f.energy).1)))
  filter_upwards [eventually_gt_atTop (0 : ℝ),i.eventually (lt_mem_nhds f.energy.2),q]
    with r hr er tr
  unfold rim
  exact (sub_pos.mp tr).trans_le (f.order (v.trial_spec hk
    (sub_le_self 1 (div_pos p hr).le)) (mem_Ioi.mp er).le hr)

end Zitter.BoundElectron.Parity
