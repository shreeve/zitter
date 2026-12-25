/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundRippleContinuous

/-!
# Tuning the higher energy by varying the middle perturbation
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped unitInterval

variable {a b c d t z Z q k r ρ x y : ℝ} {U V W H F G : ℝ → ℝ}

theorem ThreeLobes.rising (h : ThreeLobes ρ a b c d F G H) (x : I) :
    ∀ r, 0 < r → -G r ≤ mixField x H F r := by
  intro r hr
  exact (neg_nonpos.mpr (h.middle.nonneg r hr)).trans (add_nonneg
    (mul_nonneg (sub_nonneg.mpr x.property.2) (h.outer.nonneg r hr))
    (mul_nonneg x.property.1 (h.inner.nonneg r hr)))

theorem ThreeLobes.positive (h : ThreeLobes ρ a b c d F G H) (x : I) :
    (∀ r, 0 < r → 0 ≤ mixField x H F r) ∧ (∃ r, 0 < r ∧ 0 < mixField x H F r) := by
  have A (r : ℝ) (hr : 0 < r) := mul_nonneg (sub_nonneg.mpr x.property.2)
    (h.outer.nonneg r hr)
  have B (r : ℝ) (hr : 0 < r) := mul_nonneg x.property.1 (h.inner.nonneg r hr)
  refine ⟨fun _ hr => add_nonneg (A _ hr) (B _ hr),?_⟩
  rcases lt_or_eq_of_le x.property.1 with i|i
  · obtain ⟨r,hr,j⟩ := h.inner.live
    exact ⟨r,hr,add_pos_of_nonneg_of_pos (A _ hr) (mul_pos i j)⟩
  obtain ⟨r,hr,j⟩ := h.outer.live
  exact ⟨r,hr,add_pos_of_pos_of_nonneg (mul_pos (by linarith only [i]) j) (B _ hr)⟩

theorem ThreeLobes.middle_value (h : ThreeLobes ρ a b c d F G H) (p : I × I)
    (hr : 0 < r) (g : 0 < G r) : ripple F G H p r = -((1 - (p.2 : ℝ)) * G r) := by
  obtain ⟨i,j⟩ := h.middle.inside r hr g
  simp [ripple_formula,h.inner.off hr (Or.inr i.le),h.outer.off hr (Or.inl j.le)]

theorem ThreeLobes.rise (h : ThreeLobes ρ a b c d F G H)
    (hk : k ≤ -1 ∨ 1 ≤ k) (p : ρ < q) (u : q + ρ < 1) (x : I) :
    StrictMono fun t : I => bandLevel k (point q + ripple F G H (x,t)) := by
  intro y z i
  apply ((h.field (x,y)).band p u).strict ((h.field (x,z)).band p u) hk
  · intro r hr
    apply add_le_add_right
    have b := mul_nonneg (sub_nonneg.mpr (show (y : ℝ) ≤ (z : ℝ) from i.le))
      (sub_nonneg.mpr (h.rising x r hr))
    change (1 - (y : ℝ)) * -G r + (y : ℝ) * mixField x H F r ≤
      (1 - (z : ℝ)) * -G r + (z : ℝ) * mixField x H F r
    linarith only [b]
  obtain ⟨r,hr,g⟩ := h.middle.live
  refine ⟨r,hr,?_⟩
  rw [Pi.add_apply,Pi.add_apply,h.middle_value _ hr g,h.middle_value _ hr g]
  exact add_lt_add_right (neg_lt_neg (mul_lt_mul_of_pos_right
    (sub_lt_sub_left (show (y : ℝ) < (z : ℝ) from i) _) g)) _

theorem ThreeLobes.bracket (h : ThreeLobes ρ a b c d F G H)
    (hk : k ≤ -1 ∨ 1 ≤ k) (p : ρ < q) (u : q + ρ < 1) (x : I) :
    bandLevel k (point q + ripple F G H (x,0)) < bandLevel k (point q) ∧
    bandLevel k (point q) < bandLevel k (point q + ripple F G H (x,1)) := by
  have w := (screen_point (h.inner.strength.trans p)
    ((lt_add_of_pos_right q h.inner.strength).trans u)).toForceBand
  have e : ripple F G H (x,0) = -G := by ext; simp [ripple,mixField]
  have f : ripple F G H (x,1) = mixField x H F := by ext; simp [ripple,mixField]
  constructor
  · apply ((h.field (x,0)).band p u).strict w hk
    · intro r hr
      simpa only [e,Pi.add_apply,Pi.neg_apply,add_le_iff_nonpos_right,neg_nonpos]
        using h.middle.nonneg r hr
    obtain ⟨r,hr,g⟩ := h.middle.live
    exact ⟨r,hr,by simpa [e] using g⟩
  apply w.strict ((h.field (x,1)).band p u) hk
  · intro r hr
    simpa only [f,Pi.add_apply,le_add_iff_nonneg_right] using (h.positive x).1 r hr
  obtain ⟨r,hr,g⟩ := (h.positive x).2
  exact ⟨r,hr,by simpa [f] using g⟩

end Zitter.BoundElectron
