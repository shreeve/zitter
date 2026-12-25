/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundRippleTune

/-!
# The two possible directions at the ends of the tuning interval
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped unitInterval

variable {a b c d t z Z q k r ρ x y : ℝ} {U V W H F G : ℝ → ℝ}

theorem ThreeLobes.middle_negative (h : ThreeLobes ρ a b c d F G H)
    (p : I × I) (hr : 0 < r) (i : r ∈ Icc b c) :
    ripple F G H p r ≤ 0 := by
  rw [ripple_formula,h.inner.off hr (Or.inr i.1),h.outer.off hr (Or.inl i.2),
    mul_zero,mul_zero,add_zero]
  exact sub_nonpos.mpr (mul_nonneg (sub_nonneg.mpr p.2.property.2) (h.middle.nonneg r hr))

theorem ThreeLobes.outside_positive (h : ThreeLobes ρ a b c d F G H)
    (p : I × I) (hr : 0 < r) (i : r ≤ b ∨ c ≤ r) :
    0 ≤ ripple F G H p r := by
  rw [ripple_formula,h.middle.off hr i,mul_zero,sub_zero]
  exact add_nonneg (mul_nonneg (mul_nonneg p.2.property.1 p.1.property.1)
    (h.inner.nonneg _ hr)) (mul_nonneg (mul_nonneg p.2.property.1
      (sub_nonneg.mpr p.1.property.2)) (h.outer.nonneg _ hr))

theorem ThreeLobes.ne (h : ThreeLobes ρ a b c d F G H)
    (p : I × I) (t : p.2 < 1) (q : ℝ) :
    ¬ EqOn (point q + ripple F G H p) (point q) (Ioi 0) := by
  obtain ⟨r,hr,g⟩ := h.middle.live
  have y : 0 < 1 - (p.2 : ℝ) := sub_pos.mpr t
  intro w
  have i := w (mem_Ioi.mpr hr)
  rw [Pi.add_apply,h.middle_value _ hr g] at i
  linarith only [i,mul_pos y g]

theorem ThreeLobes.left (h : ThreeLobes ρ a b c d F G H) (t : I) (q : ℝ) :
    NoRise (point q) (point q + ripple F G H (0,t)) := by
  intro x y hx i j
  have p : c < x := by
    by_contra! b
    simp only [Pi.add_apply,ripple_formula,show ((0 : I) : ℝ) = 0 from rfl,mul_zero,zero_mul,
      h.outer.off hx (Or.inl b),add_zero,lt_add_iff_pos_right,sub_pos] at j
    exact j.not_ge (mul_nonneg (sub_nonneg.mpr t.property.2) (h.middle.nonneg x hx))
  exact le_add_of_nonneg_right (h.outside_positive _ (hx.trans_le i) (Or.inr (p.le.trans i)))

theorem ThreeLobes.right (h : ThreeLobes ρ a b c d F G H) (t : I) (q : ℝ) :
    NoRise (point q + ripple F G H (1,t)) (point q) := by
  intro x y hx i j
  have p : b < x := by
    by_contra! k
    exact j.not_ge (le_add_of_nonneg_right (h.outside_positive _ hx (Or.inl k)))
  have hy := hx.trans_le i
  simp only [Pi.add_apply,ripple_formula,show ((1 : I) : ℝ) = 1 from rfl,sub_self,mul_zero,zero_mul,
    h.inner.off hy (Or.inr (p.le.trans i)),add_zero,add_le_iff_nonpos_right,sub_nonpos]
  exact mul_nonneg (sub_nonneg.mpr t.property.2) (h.middle.nonneg y hy)

end Zitter.BoundElectron
