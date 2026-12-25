/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityVariation

/-!
# A first arrival at a horizontal level
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


/-- A first contact from below on a compact interval. -/
theorem first_contact (ha : 0 < a) (ab : a ≤ b)
    (d : ∀ x, 0 < x → HasDerivAt F (G x) x)
    (u : F a < t) (w : t ≤ F b) :
    ∃ r ∈ Ioc a b, F r = t ∧ 0 ≤ G r ∧ ∀ x ∈ Icc a r, F x ≤ t := by
  have c : ContinuousOn F (Icc a b) :=
    fun _ hg => (d _ (ha.trans_le hg.1)).continuousAt.continuousWithinAt
  let S : Set (Icc a b) := {x | F x = t}
  have m : IsCompact S :=
    (isClosed_eq (continuousOn_iff_continuous_domRestrict.mp c) continuous_const).isCompact
  obtain ⟨x,hx,f⟩ := intermediate_value_Icc ab c (show t ∈ Icc (F a) (F b) from ⟨u.le,w⟩)
  obtain ⟨r,q,y⟩ := m.exists_isMinOn (show S.Nonempty from ⟨⟨x,hx⟩,f⟩)
    (continuous_subtypeVal.continuousOn)
  change F r = t at q
  have hr := r.property.1.lt_of_ne (by intro h; rw [h,q] at u; exact lt_irrefl _ u)
  have j (s : ℝ) (hs : s ∈ Icc a r.val) : F s ≤ t := by
    by_contra! p
    have g := c.mono (Icc_subset_Icc_right (hs.2.trans r.property.2))
    obtain ⟨z,hz,l⟩ := intermediate_value_Icc hs.1 g
      (show t ∈ Icc (F a) (F s) from ⟨u.le,p.le⟩)
    have o : r.val ≤ z := y (a := ⟨z,hz.1,hz.2.trans (hs.2.trans r.property.2)⟩) l
    exact p.ne (by rw [show s = r.val from le_antisymm hs.2 (o.trans hz.2),q])
  refine ⟨r,⟨hr,r.property.2⟩,q,?_,j⟩
  apply ge_of_tendsto ((d r (ha.trans hr)).tendsto_slope.mono_left (nhdsLT_le_nhdsNE _))
  filter_upwards [Ico_mem_nhdsLT hr] with s hs
  rw [slope_def_field,q]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (j _ (Ico_subset_Icc_self hs)))
    (sub_nonpos.mpr hs.2.le)

theorem upwards (ha : 0 < a) (ab : a ≤ b)
    (d : ∀ x, 0 < x → HasDerivAt F (G x) x)
    (c : ∀ x, 0 < x → F x = t → 0 < G x) (p : t < F a) : t < F b := by
  by_contra! h
  obtain ⟨x,hx,i,j,_⟩ := first_contact ha ab (F := fun x => -F x) (fun x hx => (d x hx).neg)
    (neg_lt_neg p) (neg_le_neg h)
  exact (c x (ha.trans hx.1) (neg_injective i)).not_ge (neg_nonneg.mp j)

theorem crosses (ha : 0 < a) (ab : a < b)
    (d : ∀ x, 0 < x → HasDerivAt F (G x) x)
    (c : ∀ x, 0 < x → F x = t → 0 < G x) (p : t ≤ F a) : t < F b := by
  rcases p.eq_or_lt with j|j
  · obtain ⟨s,hs,i⟩ := right_fall (d a ha).neg.hasDerivWithinAt
      (neg_lt_zero.mpr (c a ha j.symm)) ab
    exact upwards (ha.trans hs.1) hs.2 d c (j.trans_lt (neg_lt_neg_iff.mp i))
  exact upwards ha ab.le d c j

end Zitter.BoundElectron.Parity
