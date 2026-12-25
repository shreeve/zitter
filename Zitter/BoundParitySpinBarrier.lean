/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParitySpinSign

/-!
# A barrier that prevents one spin partner overtaking by a full turn
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


theorem cosine_product (x y : ℝ) : 2 * (cos x * cos y) ≤ 1 + cos (x - y) := by
  have h := cos_le_one (x + y)
  rw [cos_add] at h
  rw [cos_sub]
  linarith only [h]

theorem half_barrier (p : 0 < x) (u : x < π)
    (w : 2 * r * sin x ≤ a * (1 + cos x)) : 2 * r * (1 - cos x) ≤ a * sin x := by
  have j := sin_pos_of_pos_of_lt_pi p u
  apply le_of_mul_le_mul_right _ j
  have i := mul_le_mul_of_nonneg_right w (sub_nonneg.mpr (cos_le_one x))
  linear_combination i - a * sin_sq_add_cos_sq x

theorem SpinPair.barrier (h : SpinPair k e V F G) (v : Electric z V Z) (hr : 0 < r)
    (p : 0 < G r - F r) (u : G r - F r < π) (w : ∀ x ∈ Ioc 0 r, G x - F x ≤ π) :
    2 * r * (1 - cos (G r - F r)) ≤ (2 * k + 1) * sin (G r - F r) := by
  have b : 0 ≤ 2 * k + 1 := by linarith only [h.index]
  apply half_barrier p u
  linarith only [h.inequality v hr p w,
    mul_le_mul_of_nonneg_left (cosine_product (G r) (F r)) b]

theorem SpinPair.initial (h : SpinPair k e V F G) :
    ∃ t < π, ∀ᶠ r in 𝓝[>] 0, G r - F r < t := by
  obtain ⟨c,_,u,w⟩ := h.plus.origin
  obtain ⟨b,_,p,q⟩ := h.minus.origin
  have j := h.index
  simp only [startAngle,ite_eq_left (show -(k + 1) < 0 by linarith),sub_zero] at q
  simp only [startAngle,ite_eq_right (show ¬k < 0 by linarith)] at w
  obtain ⟨t,i,l⟩ := exists_between (show π / 2 + c + b < π by linarith only [u,p])
  refine ⟨t,l,?_⟩
  filter_upwards [w,q] with r hr hs
  linarith only [(abs_le.mp hr).1,(abs_le.mp hs).2,i]

theorem near_pi (ha : 0 < a) (k : ℝ) (i : t < π) :
    ∃ b ∈ Ioo 0 π, t < b ∧ (2 * k + 1) * sin b < 2 * a * (1 - cos b) := by
  have h : ∀ᶠ x in 𝓝 π, (2 * k + 1) * sin x < 2 * a * (1 - cos x) := by
    apply (continuousAt_const.mul continuous_sin.continuousAt).eventually_lt
      (continuousAt_const.mul (continuousAt_const.sub continuous_cos.continuousAt))
    simp only [Pi.mul_apply,Pi.sub_apply,sin_pi,cos_pi]
    linarith only [ha]
  obtain ⟨x,p,l⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsLT (max_lt pi_pos i))).exists
  exact ⟨x,⟨(max_lt_iff.mp l.1).1,l.2⟩,(max_lt_iff.mp l.1).2,p⟩

theorem SpinPair.below (h : SpinPair k e V F G) (v : Electric z V Z)
    (hr : 0 < r) : G r - F r < π := by
  by_contra! j
  obtain ⟨t,i,w⟩ := h.initial
  obtain ⟨a,ha,p⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp w
  obtain ⟨b,u,l,q⟩ := near_pi ha k i
  have y : a < r := lt_of_not_ge (fun f => j.not_gt
    ((show G r - F r < t from p ⟨hr,f⟩).trans i))
  obtain ⟨s,hs,f,_,m⟩ := first_contact ha y.le (F := fun x => G x - F x)
    (fun _ hx => (h.minus.step _ hx).sub (h.plus.step _ hx))
    ((show G a - F a < t from p ⟨ha,le_rfl⟩).trans l) (u.2.le.trans j)
  have d := h.barrier v ((mem_Ioi.mp ha).trans hs.1) (f.symm ▸ u.1) (f.symm ▸ u.2)
    (fun x hx => by
      rcases le_total x a with z|z
      · exact ((show G x - F x < t from p ⟨hx.1,z⟩).trans i).le
      exact (m _ ⟨z,hx.2⟩).trans u.2.le)
  rw [f] at d
  exact q.not_ge ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.1.le two_pos.le)
    (sub_nonneg.mpr (cos_le_one _))).trans d)

end Zitter.BoundElectron.Parity
