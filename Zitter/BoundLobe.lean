/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFieldChange

/-!
# Three separated changes of voltage
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped unitInterval

variable {a b c d t z Z q k r ρ x y : ℝ} {U V W H F G : ℝ → ℝ}

/-- A nonzero nonnegative perturbation supported between a and b.
Intervals may touch at the endpoints where the voltages vanish. -/
structure Lobe (ρ a b : ℝ) (F : ℝ → ℝ) : Prop extends FieldChange ρ F where
  pos : 0 < a
  nonneg : ∀ r, 0 < r → 0 ≤ F r
  inside : ∀ r, 0 < r → 0 < F r → r ∈ Ioo a b
  live : ∃ r, 0 < r ∧ 0 < F r

theorem Lobe.width (f : Lobe ρ a b F) : a < b := by
  obtain ⟨r,i,j⟩ := f.live
  exact (f.inside r i j).1.trans (f.inside r i j).2

theorem Lobe.strength (f : Lobe ρ a b F) : 0 < ρ := by
  obtain ⟨r,i,j⟩ := f.live
  have t := (lt_div_iff₀ i).mp ((j.trans_le (le_abs_self _)).trans_le (f.bound r i))
  simpa using t

theorem Lobe.off (f : Lobe ρ a b F) (hr : 0 < r) (i : r ≤ a ∨ b ≤ r) : F r = 0 := by
  refine le_antisymm (not_lt.mp ?_) (f.nonneg r hr)
  intro t
  exact i.elim (f.inside r hr t).1.not_ge (f.inside r hr t).2.not_ge

theorem Lobe.bounded (f : Lobe ρ b c F) (ha : 0 < a) (w : a ≤ b)
    (r : ℝ) (hr : 0 < r) : |F r| ≤ ρ / a := by
  rcases le_total r a with s|s
  · rw [f.off hr (Or.inl (s.trans w)),abs_zero]
    exact (div_pos f.strength ha).le
  exact (f.bound _ hr).trans (div_le_div_of_nonneg_left f.strength.le ha s)

theorem lobe_zero (ρ a b : ℝ) : ¬ Lobe ρ a b (fun _ => 0) := by
  intro h
  obtain ⟨_,_,t⟩ := h.live
  exact (lt_irrefl _ t)

/-- At (x,t) the change is t x F - (1-t) G + t (1-x) H.
F is innermost. The weights' magnitudes sum to one. -/
def ripple (F G H : ℝ → ℝ) (p : I × I) :=
  mixField p.2 (-G) (mixField p.1 H F)

theorem ripple_formula (F G H : ℝ → ℝ) (p : I × I) (r : ℝ) :
    ripple F G H p r = (p.2 : ℝ) * (p.1 : ℝ) * F r -
      (1 - (p.2 : ℝ)) * G r + (p.2 : ℝ) * (1 - (p.1 : ℝ)) * H r := by
  simp only [ripple,mixField,Pi.neg_apply]
  ring

structure ThreeLobes (ρ a b c d : ℝ) (F G H : ℝ → ℝ) : Prop where
  inner : Lobe ρ a b F
  middle : Lobe ρ b c G
  outer : Lobe ρ c d H

theorem ThreeLobes.field (h : ThreeLobes ρ a b c d F G H) (p : I × I) :
    FieldChange ρ (ripple F G H p) :=
  h.middle.neg.mix (h.outer.mix h.inner.toFieldChange p.1) p.2

theorem ThreeLobes.off (h : ThreeLobes ρ a b c d F G H) (p : I × I)
    (hr : 0 < r) (w : r ≤ a ∨ d ≤ r) : ripple F G H p r = 0 := by
  have u := h.inner.width
  have v := h.middle.width
  have t := h.outer.width
  rcases w with i|i
  · simp [ripple_formula,h.inner.off hr (Or.inl i),h.middle.off hr (Or.inl (i.trans u.le)),
      h.outer.off hr (Or.inl (i.trans (u.trans v).le))]
  simp [ripple_formula,h.inner.off hr (Or.inr ((v.trans t).le.trans i)),
    h.middle.off hr (Or.inr (t.le.trans i)),h.outer.off hr (Or.inr i)]

theorem ThreeLobes.agree (h : ThreeLobes ρ a b c d F G H) (p : I × I) (q : ℝ) :
    ∀ᶠ r in 𝓝[>] 0, (point q + ripple F G H p) r = point q r := by
  filter_upwards [Ioc_mem_nhdsGT h.inner.pos] with r hr
  rw [Pi.add_apply,h.off p hr.1 (Or.inl hr.2),add_zero]

end Zitter.BoundElectron
