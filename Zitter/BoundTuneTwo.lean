/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMustAlternate

/-!
# Tuning two scalar parameters on a closed square
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped unitInterval

/-- In each slice a strictly increasing continuous reading brackets
the target. The tuning parameter is then an interior point and depends
continuously on the slice. -/
theorem tune_slices (f : I × I → ℝ) (v : ℝ) (hf : Continuous f)
    (m : ∀ x : I, StrictMono fun t : I => f (x,t))
    (b : ∀ x : I, f (x,0) < v ∧ v < f (x,1)) :
    ∃ g : I → I, Continuous g ∧ ∀ x, g x ∈ Ioo (0 : I) 1 ∧ f (x,g x) = v := by
  have p (x : I) : ∃ t, f (x,t) = v :=
    intermediate_value_univ₂ (f := fun t : I => f (x,t)) (g := fun _ => v)
      (hf.comp (continuous_const.prodMk continuous_id)) continuous_const
      (b x).1.le (b x).2.le
  choose g t using p
  refine ⟨g,?_,fun x => ⟨?_,t x⟩⟩
  · apply continuous_of_isClosed_graph
    have s : Function.graph g = {a | f a = v} := by
      ext ⟨x,y⟩
      simp only [Function.mem_graph,mem_ofPred_eq]
      exact ⟨fun h => by rw [← h]; exact t x,fun h => (m x).injective ((t x).trans h.symm)⟩
    rw [s]
    exact isClosed_eq hf continuous_const
  exact ⟨(m x).lt_iff_lt.mp (by simpa only [t x] using (b x).1),
    (m x).lt_iff_lt.mp (by simpa only [t x] using (b x).2)⟩

/-- Feed the second reading only after adjusting the first exactly.
Opposite strict inequalities at the ends guarantee interior parameters. -/
theorem tune_two (f h : I × I → ℝ) (v u : ℝ) (hf : Continuous f) (hh : Continuous h)
    (m : ∀ x : I, StrictMono fun t : I => f (x,t))
    (b : ∀ x : I, f (x,0) < v ∧ v < f (x,1))
    (lo : ∀ t ∈ Ioo (0 : I) 1, f (0,t) = v → h (0,t) < u)
    (hi : ∀ t ∈ Ioo (0 : I) 1, f (1,t) = v → u < h (1,t)) :
    ∃ a : I × I, a.1 ∈ Ioo (0 : I) 1 ∧ a.2 ∈ Ioo (0 : I) 1 ∧ f a = v ∧ h a = u := by
  obtain ⟨g,c,p⟩ := tune_slices f v hf m b
  have i := lo _ (p _).1 (p _).2
  have j := hi _ (p _).1 (p _).2
  obtain ⟨x,w⟩ := intermediate_value_univ₂ (f := fun x : I => h (x,g x)) (g := fun _ => u)
    (hh.comp (continuous_id.prodMk c)) continuous_const i.le j.le
  refine ⟨(x,g x),?_,(p x).1,(p x).2,w⟩
  change 0 < x ∧ x < 1
  have a : 0 ≤ x := bot_le
  have d : x ≤ 1 := le_top
  exact ⟨a.lt_of_ne (by rintro rfl; exact i.ne w),d.lt_of_ne (by rintro rfl; exact j.ne' w)⟩

end Zitter.BoundElectron
