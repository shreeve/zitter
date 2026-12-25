/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityCut

/-!
# An infinite discrete sequence in every angular channel
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

theorem Electric.select (v : Electric z V Z) (hk : k ≤ -1 ∨ 1 ≤ k) (n : ℕ)
    (he : e ∈ Icc 0 1) (w : Shot k e V G)
    (q : ∀ M, ∃ x, M ≤ x ∧ π / 4 + n * π ≤ G x)
    (top : e = 1 → ∃ y : ℝ, 0 < y ∧ ∀ x, 1 ≤ x → y ≤ effective V x)
    (h : 2 * R + z ≤ |k| * sin (2 * c)) (hc : 0 < c) (cu : c < π / 4) (hR : 0 < R) :
    ∃ E ∈ Ico (0 : ℝ) 1, E ≤ e ∧ ∃ F : ℝ → ℝ,
      (∀ r, 0 < r → HasDerivAt F (phaseField k E V r (F r)) r) ∧
      ∀ r, 0 < r → F r ∈ Icc (startAngle k) (π / 4 + n * π) ∧
        (n * π ≤ F r ∨ 0 ≤ E - 1 - V r) ∧ (r ≤ R → F r ≤ startAngle k + c) := by
  obtain ⟨f, i, d, u⟩ := phase_family k one_pos v.pos v.box v.cont
  let S := (Icc (0 : ℝ) e) ×ˢ Icc (startAngle k) (π / 4 + n * π)
  let T := fun r : Ioi (0 : ℝ) => {x : ℝ × ℝ | f x r ∈ Icc (startAngle k) (π / 4 + n * π) ∧
    (n * π ≤ f x r ∨ 0 ≤ x.1 - 1 - V r) ∧ ((r : ℝ) ≤ R → f x r ≤ startAngle k + c)}
  have a : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have j (t : Ioi (0 : ℝ)) : IsClosed (T t) := by
    have v₁ := u t t.property
    have v₂ : IsClosed {x : ℝ × ℝ | (t : ℝ) ≤ R → f x t ≤ startAngle k + c} := by
      by_cases l : (t : ℝ) ≤ R
      · simp only [l, true_implies]
        exact isClosed_le v₁ continuous_const
      simp [l]
    exact (isClosed_Icc.preimage v₁).inter
      (((isClosed_le continuous_const v₁).union (isClosed_le continuous_const
        ((continuous_fst.sub continuous_const).sub continuous_const))).inter v₂)
  have fin (l : Finset (Ioi (0 : ℝ))) : (S ∩ ⋂ r ∈ l, T r).Nonempty := by
    obtain ⟨A, B, hA, r, cover⟩ := cover_radii l
    obtain ⟨E, he, y, dy, z₁⟩ := v.shoot hk n he w q h hc cu hR hA (r.1.trans r.2)
    let x := (E, y 1)
    refine ⟨x, ⟨he, (z₁ 1 r).1⟩, mem_iInter₂.mpr ?_⟩
    intro t ht
    have e := ray_phase_unique one_pos (d x) dy (i x) t.property
    change f x t ∈ Icc (startAngle k) (π / 4 + n * π) ∧ (n * π ≤ f x t ∨ 0 ≤ E - 1 - V t) ∧
      ((t : ℝ) ≤ R → f x t ≤ startAngle k + c)
    rw [e]
    exact z₁ _ (cover t ht)
  obtain ⟨x, hx, tx⟩ := a.inter_iInter_nonempty T j fin
  have t (r : ℝ) (hr : 0 < r) : x ∈ T ⟨r, hr⟩ := mem_iInter.mp tx _
  have b : x.1 < 1 := by
    refine (hx.1.2.trans he.2).lt_of_ne ?_
    intro i₁
    have y := d x
    rw [i₁] at y
    obtain ⟨s,hs,j₁⟩ := ((eventually_gt_atTop 0).and
      ((phase_threshold (top (le_antisymm he.2 (i₁ ▸ hx.1.2))) y).eventually
         (eventually_gt_atTop (π / 4 + n * π)))).exists
    exact (t _ hs).1.2.not_gt j₁
  exact ⟨x.1, ⟨hx.1.1,b⟩,hx.1.2,f x,d x,t⟩

/-- Each phase label is attained. The input does not assume that
there are any discrete levels. -/
theorem Ion.exists_mode (v : Ion z V Z) (hk : k ≤ -1 ∨ 1 ≤ k) (n : ℕ) :
    ∃ e F, Mode k n e V F := by
  obtain ⟨c,R,p,u,q,l⟩ := phase_cut hk v.subcritical
  obtain ⟨G,g⟩ := v.launch hk (right_mem_Icc.mpr zero_le_one)
  have j (M : ℝ) := ((eventually_ge_atTop M).and
    ((phase_threshold v.tail g.step).eventually (eventually_ge_atTop (π / 4 + n * π)))).exists
  obtain ⟨e,i,_,F,d,w⟩ := v.select hk n (right_mem_Icc.mpr zero_le_one) g j
    (fun _ => v.tail) l p u q
  refine ⟨e,F,⟨hk,d,c,p,u,?_⟩,i,tail_limit v.toElectric n d ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT q] with r hr
    have a := w _ hr.1
    exact abs_le.mpr ⟨by linarith only [a.1.1,p],by linarith only [a.2.2 hr.2]⟩
  filter_upwards [eventually_gt_atTop 0,v.vanish.eventually
    (lt_mem_nhds (sub_neg.mpr i.2))] with r hr h
  exact ⟨(w r hr).2.1.resolve_right (by linarith only [h]), (w r hr).1.2⟩

end Zitter.BoundElectron.Parity
