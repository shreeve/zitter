/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityTail

/-!
# The phase must eventually exceed the lower vertical axis
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

theorem Shot.floor (h : Shot k e V F) (v : Electric z V Z) (p : 0 < e) :
    ∀ᶠ r in atTop, -(π / 2) ≤ F r := by
  have i (x : ℝ) (hx : 0 < x) : 0 ≤ phaseField k e V x (-(π / 2)) := by
    rw [phaseField,show 2 * (-(π / 2)) = -π by ring,cos_neg,sin_neg,cos_pi,sin_pi]
    linarith only [p,(v.box x hx).2]
  suffices s : ∃ r, 0 < r ∧ -(π / 2) ≤ F r by
    obtain ⟨x,xp,l⟩ := s
    filter_upwards [eventually_ge_atTop x] with y hy
    exact (phase_up xp hy h.step (fun _ hx => i _ (xp.trans_le hx.1))).1 l
  obtain ⟨c,_,u,t⟩ := h.origin
  obtain ⟨a,ha,y⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and t).exists
  change 0 < a at ha
  have j := (abs_le.mp y).1
  rcases h.index with hn|hn
  · rw [startAngle,ite_eq_left (by linarith only [hn] : k < 0)] at j
    exact ⟨a,ha,by linarith only [j,u,pi_pos]⟩
  rw [startAngle,ite_eq_right (by linarith only [hn] : ¬ k < 0)] at j
  let w := -(π / 2) - π / 4
  have l (r : ℝ) (hr : a ≤ r) : w ≤ F r := by
    refine (phase_up ha hr h.step ?_).1 (by unfold w; linarith only [j,u])
    intro x hx
    rw [phaseField, show 2 * w = π / 2 - 2 * π by unfold w; ring,
      sin_sub_two_pi,cos_sub_two_pi,sin_pi_div_two,cos_pi_div_two]
    have t₁ := ha.trans_le hx.1
    linarith only [p,(v.box x t₁).2,div_pos (zero_lt_one.trans_le hn) t₁]
  by_contra! z₀
  have s (r : ℝ) (hr : a ≤ r) : e ≤ phaseField k e V r (F r) := by
    have t₁ := ha.trans_le hr
    have b := z₀ r t₁
    have d : -(π / 2) ≤ 2 * F r + π := by
      have y := l r hr
      unfold w at y
      linarith only [y]
    have c₀ : 2 * F r + π ≤ 0 := by linarith only [b]
    have s₀ := sin_nonpos_of_nonpos_of_neg_pi_le c₀ (by linarith only [d,pi_pos])
    have t₂ := cos_nonneg_of_neg_pi_div_two_le_of_le d (by linarith only [c₀,pi_pos])
    rw [sin_add_pi] at s₀
    rw [cos_add_pi] at t₂
    unfold phaseField
    linarith only [t₂,(v.box _ t₁).2,mul_nonneg (div_nonneg (zero_le_one.trans hn) t₁.le)
      (neg_nonpos.mp s₀)]
  have y₁ := log_right (F := fun r => -F r) p ha (fun _ hr => (h.step _ hr).neg)
    (fun _ hr => neg_le_neg (s _ hr))
  obtain ⟨r,hr,i₁⟩ := ((eventually_gt_atTop 0).and (y₁.eventually (eventually_lt_atBot 0))).exists
  change -F r < 0 at i₁
  linarith only [z₀ _ hr,i₁,pi_pos]

end Zitter.BoundElectron.Parity
