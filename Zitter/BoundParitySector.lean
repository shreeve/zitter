/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityFloor

/-!
# Each bound state has one of the constructed labels
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

theorem identify_sector (a : -(π / 2) ≤ x) (p : 0 < sin (2 * x)) :
    ∃ n : ℕ, x ∈ Ioo (n * π) (π / 2 + n * π) := by
  have i : 0 < x := by
    by_contra! t
    exact p.not_ge (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith only [t])
      (by linarith only [a]))
  let n := ⌊x / π⌋₊
  have l : (n : ℝ) * π ≤ x := (le_div_iff₀ pi_pos).mp (Nat.floor_le (by positivity))
  have u : x < ((n : ℝ) + 1) * π := (div_lt_iff₀ pi_pos).mp (Nat.lt_floor_add_one _)
  refine ⟨n,l.lt_of_ne ?_,?_⟩
  · intro t
    rw [← t,← mul_assoc] at p
    have h : 2 * (n : ℝ) * π = 0 + (n : ℝ) * (2 * π) := by ring
    rw [h,sin_add_nat_mul_two_pi,sin_zero] at p
    exact lt_irrefl _ p
  by_contra! t
  have y := sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ 2 * x - n * (2 * π) - π by linarith only [t]) (by linarith only [u])
  rw [sin_sub_pi,sin_sub_nat_mul_two_pi] at y
  exact p.not_ge (neg_nonneg.mp y)

theorem Shot.sector (h : Shot k e V F) (v : Electric z V Z)
    (i : e ∈ channelLevels k V) (u : e < 1) : ∃ n : ℕ, Mode k n e V F := by
  have p := v.above_zero h.index i
  have j := h.tail_sin v ⟨p.le,u⟩ i
  obtain ⟨R,l⟩ := eventually_atTop.mp (((eventually_gt_atTop 0).and (h.floor v p)).and j)
  obtain ⟨n,b,c⟩ := identify_sector (l R le_rfl).1.2 (l R le_rfl).2
  refine ⟨n,h,⟨p.le,u⟩,?_⟩
  let G := fun r => F r - n * π
  have d (r : ℝ) (hr : 0 < r) : HasDerivAt G (phaseField k e V r (G r)) r := by
    refine ((h.step _ hr).sub_const _).congr_deriv ?_
    rw [← shift_field k e V r (G r) n]
    simp [G]
  have a : ∀ᶠ r in atTop, G r ∈ Icc 0 (π / 2) := by
    filter_upwards [eventually_ge_atTop R] with r hr
    have w : ContinuousOn F (Icc R r) :=
      h.cont.mono (fun _ hx => (l R le_rfl).1.1.trans_le hx.1)
    constructor
    · apply sub_nonneg.mpr
      by_contra! t
      obtain ⟨x,hx,f⟩ := intermediate_value_Icc' hr w
        (show (n : ℝ) * π ∈ Icc (F r) (F R) from ⟨t.le,b.le⟩)
      have y := (l x hx.1).2
      rw [f,show 2 * (n * π) = 0 + (n : ℝ) * (2 * π) by ring,
        sin_add_nat_mul_two_pi,sin_zero] at y
      exact lt_irrefl _ y
    apply sub_le_iff_le_add.mpr
    by_contra! t
    obtain ⟨x,hx,f⟩ := intermediate_value_Icc hr w
      (show π / 2 + n * π ∈ Icc (F R) (F r) from ⟨c.le,t.le⟩)
    have y := (l x hx.1).2
    rw [f,show 2 * (π / 2 + n * π) = π + (n : ℝ) * (2 * π) by ring,
      sin_add_nat_mul_two_pi,sin_pi] at y
    exact lt_irrefl _ y
  simpa [G] using! (edge_limit v d a).add_const (n * π)

end Zitter.BoundElectron.Parity
