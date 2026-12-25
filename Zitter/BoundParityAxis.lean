/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParitySimple

/-!
# The phase label counts crossings of the upper-component axis
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {n : ℕ}

theorem axis_index (l : -(π / 2) < x) (u : x < π / 2 + n * π)
    (w : cos x = 0) : ∃ i : Fin n, x = π / 2 + (i.val : ℝ) * π := by
  have h : sin (x - π / 2) = 0 := by
    rw [sin_sub_pi_div_two,w,neg_zero]
  obtain ⟨z,j⟩ := sin_eq_zero_iff.mp h
  have p : (0 : ℤ) ≤ z := by
    by_contra! t
    have i : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    linarith only [l,j,mul_le_mul_of_nonneg_right i pi_pos.le]
  have i : z.toNat < n := by
    by_contra! a
    have b : (n : ℝ) ≤ z := by exact_mod_cast (show (n : ℤ) ≤ z by omega)
    linarith only [u,j,mul_le_mul_of_nonneg_right b pi_pos.le,pi_pos]
  refine ⟨⟨z.toNat,i⟩,?_⟩
  have y : (z.toNat : ℝ) = z := by exact_mod_cast (Int.toNat_of_nonneg p)
  dsimp
  rw [y]
  linarith only [j]

theorem vertical (p : 0 ≤ e) (v : Electric z V Z) (i : ℕ)
    (hr : 0 < r) (j : F r = π / 2 + (i : ℝ) * π) : 0 < phaseField k e V r (F r) := by
  rw [j,shift_field,phaseField,mul_div_cancel₀ _ two_ne_zero,cos_pi,sin_pi,mul_zero,add_zero]
  linarith only [p,(v.box _ hr).2]

theorem Shot.axis (h : Shot k e V F) (a : 0 ≤ b)
    (t : Tendsto F atTop (𝓝 (b + n * π))) (i : Fin n) :
    ∃ r : ℝ, 0 < r ∧ F r = π / 2 + (i.val : ℝ) * π := by
  have j : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have a : π / 2 + (i.val : ℝ) * π < b + n * π := by
    linarith only [mul_le_mul_of_nonneg_right j pi_pos.le,a,pi_pos]
  obtain ⟨c,_,u,q⟩ := h.origin
  obtain ⟨x,hx,p⟩ := (q.and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨y,w,b⟩ := ((eventually_gt_atTop x).and (t.eventually (lt_mem_nhds a))).exists
  have t : F x ≤ π / 2 + (i.val : ℝ) * π := by
    linarith only [(abs_le.mp hx).2,u,(start_range k).2,pi_pos,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) pi_pos.le]
  obtain ⟨r,hr,l⟩ := intermediate_value_Icc w.le (h.cont.mono
    (fun _ hz => p.1.trans_le hz.1)) (show π / 2 + (i.val : ℝ) * π ∈
      Icc (F x) (F y) from ⟨t,b.le⟩)
  exact ⟨r,p.1.trans_le hr.1,l⟩

end Zitter.BoundElectron.Parity
