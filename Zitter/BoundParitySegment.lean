/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParitySpinLimit

/-!
# Comparison by a right derivative between successive angular barriers
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


theorem right_segment (i : a ≤ b) (c : ContinuousOn F (Icc a b))
    (d : ∀ x ∈ Ico a b, HasDerivWithinAt F (G x) (Ici x) x)
    (p : ∀ x ∈ Ico a b, 0 ≤ G x) : F a ≤ F b :=
  image_le_of_deriv_right_le_deriv_boundary (f := fun _ => F a)
    continuousOn_const (fun x _ => (hasDerivAt_const x (F a)).hasDerivWithinAt)
    (B := F) le_rfl c d p (right_mem_Icc.mpr i)

theorem last_passage (i : a ≤ b) (c : ContinuousOn F (Icc a b))
    (l : F a ≤ 0) (p : 0 ≤ F b) :
    ∃ r ∈ Icc a b, F r = 0 ∧ ∀ x ∈ Icc r b, 0 ≤ F x := by
  let S : Set (Icc a b) := {x | F x = 0}
  have m : IsCompact S :=
    (isClosed_eq (continuousOn_iff_continuous_domRestrict.mp c) continuous_const).isCompact
  obtain ⟨x,hx,f⟩ := intermediate_value_Icc i c (show (0 : ℝ) ∈ Icc (F a) (F b) from ⟨l,p⟩)
  obtain ⟨r,q,y⟩ := m.exists_isMaxOn (show S.Nonempty from ⟨⟨x,hx⟩,f⟩)
    (continuous_subtypeVal.continuousOn)
  change F r = 0 at q
  refine ⟨r,r.property,q,?_⟩
  intro s hs
  by_contra! t
  have g := c.mono (Icc_subset_Icc_left (r.property.1.trans hs.1))
  obtain ⟨z,hz,w⟩ := intermediate_value_Icc hs.2 g
    (show (0 : ℝ) ∈ Icc (F s) (F b) from ⟨t.le,p⟩)
  have o : z ≤ r.val := y (a := ⟨z,r.property.1.trans (hs.1.trans hz.1),hz.2⟩) w
  exact t.ne (by rw [show s = r.val from le_antisymm (hz.1.trans o) hs.1,q])

theorem barrier_segment (hr : 0 < r) (c : ContinuousOn F (Ioi 0))
    (u : ∀ x ∈ Ioc 0 r, F x ≤ π) (p : 0 ≤ F r)
    (t : Tendsto H (𝓝[>] 0) (𝓝 0)) (q : ∀ x, 0 < x → F x = 0 → 0 ≤ H x)
    (d : ∀ a, 0 < a → a ≤ r → (∀ x ∈ Icc a r, F x ∈ Icc 0 π) → H a ≤ H r) :
    0 ≤ H r := by
  by_cases l : ∀ x ∈ Ioc 0 r, 0 ≤ F x
  · apply le_of_tendsto t
    filter_upwards [Ioc_mem_nhdsGT hr] with x hx
    exact d _ hx.1 hx.2 (fun y hy => ⟨l _ ⟨hx.1.trans_le hy.1,hy.2⟩,u _ ⟨hx.1.trans_le hy.1,hy.2⟩⟩)
  push Not at l
  obtain ⟨a,ha,i⟩ := l
  obtain ⟨b,hb,j,g⟩ := last_passage ha.2 (c.mono (fun _ hx => ha.1.trans_le hx.1)) i.le p
  have b₀ := ha.1.trans_le hb.1
  exact (q _ b₀ j).trans (d b b₀ hb.2 (fun _ hx => ⟨g _ hx,u _ ⟨b₀.trans_le hx.1,hx.2⟩⟩))

end Zitter.BoundElectron.Parity
