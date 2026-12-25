/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParitySegment

/-!
# A sign that survives the upper-component nodes
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


def radiusProduct (k : ℝ) (F G : ℝ → ℝ) (r : ℝ) :=
  exp (logLength (-(k + 1)) G r) * exp (logLength k F r)

theorem radiusProduct_pos (k : ℝ) (F G : ℝ → ℝ) (r : ℝ) :
    0 < radiusProduct k F G r := mul_pos (exp_pos _) (exp_pos _)

theorem spin_eq (k e : ℝ) (V F G : ℝ → ℝ) (r : ℝ) :
    spin k e V F G r = radiusProduct k F G r *
      ((2 * k + 1) * (cos (G r) * cos (F r)) / r - factor e V r * sin (G r - F r)) := by
  rw [spin,spinForm,polar_area,← neg_sub (G r) (F r),sin_neg]
  unfold radiusProduct large
  ring

theorem SpinPair.segment (h : SpinPair k e V F G) (v : Electric z V Z)
    (ha : 0 < a) (i : a ≤ r) (w : ∀ x ∈ Icc a r, G x - F x ∈ Icc 0 π) :
    spin k e V F G a ≤ spin k e V F G r := by
  refine right_segment i ((spin_continuous h.minus.channel h.plus.channel v).mono
    (fun _ hx => ha.trans_le hx.1)) (fun _ hx =>
      spin_step h.minus.channel h.plus.channel v (ha.trans_le hx.1)) ?_
  intro x hx
  obtain ⟨p,u⟩ := w x (Ico_subset_Icc_self hx)
  rw [polar_area,← neg_sub (G x) (F x),sin_neg]
  exact mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.mpr (div_nonneg (v.field _ (ha.trans_le hx.1)).1 (sq_nonneg _)))
    (mul_nonpos_of_nonneg_of_nonpos (radiusProduct_pos _ _ _ _).le
      (neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi p u)))

theorem SpinPair.sign (h : SpinPair k e V F G) (v : Electric z V Z) (hr : 0 < r)
    (p : 0 ≤ G r - F r) (w : ∀ x ∈ Ioc 0 r, G x - F x ≤ π) : 0 ≤ spin k e V F G r := by
  refine barrier_segment hr (h.minus.cont.sub h.plus.cont) w p (h.left v) ?_
    (fun _ ha i => h.segment v ha i)
  intro x hx i
  change G x - F x = 0 at i
  rw [spin_eq,i,sin_zero,mul_zero,sub_zero,sub_eq_zero.mp i]
  have a := h.index
  exact mul_nonneg (radiusProduct_pos _ _ _ _).le
    (div_nonneg (mul_nonneg (by linarith only [a]) (mul_self_nonneg _)) hx.le)

theorem SpinPair.inequality (h : SpinPair k e V F G) (v : Electric z V Z) (hr : 0 < r)
    (p : 0 < G r - F r) (w : ∀ x ∈ Ioc 0 r, G x - F x ≤ π) :
    r * sin (G r - F r) ≤ (2 * k + 1) * (cos (G r) * cos (F r)) := by
  have a := h.sign v hr p.le w
  rw [spin_eq] at a
  have b := nonneg_of_mul_nonneg_right a (radiusProduct_pos _ _ _ _)
  have j := sin_nonneg_of_nonneg_of_le_pi p.le (w _ ⟨hr,le_rfl⟩)
  rw [mul_comm]
  exact (le_div_iff₀ hr).mp ((le_mul_of_one_le_left j (v.one h.energy.1 hr)).trans
    (sub_nonneg.mp b))

end Zitter.BoundElectron.Parity
