/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCriticalParity

/-!
# Strict spin form immediately inside a moving shell
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


theorem SpinPair.point_positive (h : SpinPair k e (point z) F G) (p : 0 < z)
    (u : z < 1) (hr : 0 < r) (j : 0 < G r - F r) : 0 < spin k e (point z) F G r := by
  have v := (point_field p u).toElectric
  have t : ∀ᶠ x in 𝓝[<] r, 0 < x ∧ 0 < G x - F x := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (eventually_mem_set.mpr (lt_mem_nhds hr)).and
      (((h.minus.step _ hr).continuousAt.sub (h.plus.step _ hr).continuousAt).eventually
        (lt_mem_nhds j))
  obtain ⟨a,ha,b⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp t
  obtain ⟨i,w⟩ := b (left_mem_Ico.mpr ha)
  have f := h.sign v i w.le (fun _ hx => (h.below v hx.1).le)
  have d := spin_step h.minus.channel h.plus.channel v i
  rw [polar_area,← neg_sub (G a) (F a),sin_neg] at d
  have q := sin_pos_of_pos_of_lt_pi w (h.below v i)
  obtain ⟨s,hs,c⟩ := right_fall d.neg (neg_lt_zero.mpr (mul_pos_of_neg_of_neg
    (neg_lt_zero.mpr (div_pos p (sq_pos_of_pos i)))
    (mul_neg_of_pos_of_neg (radiusProduct_pos _ _ _ _) (neg_lt_zero.mpr q)))) ha
  apply lt_of_lt_of_le (f.trans_lt (neg_lt_neg_iff.mp c))
  apply h.segment v (i.trans hs.1) hs.2
  intro x hx
  have m := hs.1.le.trans hx.1
  refine ⟨?_,(h.below v (i.trans_le m)).le⟩
  rcases hx.2.eq_or_lt with rfl|l
  · exact j.le
  · exact (b ⟨m,l⟩).2.le

theorem Shot.at_zero (h : Shot k 0 (point z) F) (u : z < 1) (hr : 0 < r) :
    F r ≤ startAngle k + π / 4 := by
  obtain ⟨c,_,i,a⟩ := h.origin
  obtain ⟨x,hx,b⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hr)).and a).exists
  exact (phase_down hx.1 hx.2 h.step (fun _ hy =>
    phase_zero h.index u (hx.1.trans_le hy.1) le_rfl)).1 (by
      linarith only [(abs_le.mp b).2,i])

theorem spin_far (p : 0 < z) (u : z < 1) (hk : 1 ≤ k) (n : ℕ) :
    z ≤ critical z (-(k + 1)) n := by
  have a : -(k + 1) ≤ -1 ∨ 1 ≤ -(k + 1) := .inl (by linarith only [hk])
  by_contra! l
  have b := (critical_lt p u a p n).mp l
  rw [target_minus (show 1 ≤ k + 1 by linarith only [hk]),rim,div_self p.ne',sub_self] at b
  have i := ((point_field p u).trial_spec a zero_le_one).at_zero u p
  rw [startAngle,ite_eq_left (show -(k + 1) < 0 by linarith only [hk])] at i
  have t := arctan_mono (show 1 ≤ (k + 1 - 1 / 2) / z from
    (le_div_iff₀ p).mpr (by linarith only [hk,u]))
  rw [arctan_one] at t
  linarith only [b,i,t,show 0 ≤ (n : ℝ) * π by positivity]

end Zitter.BoundElectron.Parity
