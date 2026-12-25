/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFermiCompare

/-!
# A sharp interval for a second observable along the energy contour
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m n a b c d z u v x y r s t E B : ℝ}

theorem shape_sweep (hz : 0 < z) {R : ℝ → ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1,
      0 < R t ∧ (orbital (dilate (fermiShape z t) (R t)) m).E = E ∧
      ∀ s : ℝ, 0 < s → (orbital (dilate (fermiShape z t) s) m).E = E → s = R t)
    (F : Measure ℝ≥0 → ℝ)
    (c : ContinuousOn (fun t => F (dilate (fermiShape z t) (R t))) (Icc 0 1))
    (q : ∀ μ ν : Measure ℝ≥0, IsFiniteMeasure μ → IsFiniteMeasure ν →
      μ.real univ = z → ν.real univ = z → (orbital μ m).E = (orbital ν m).E →
      μ ≠ ν → Crosses μ ν → F μ < F ν) :
    StrictAntiOn (fun t => F (dilate (fermiShape z t) (R t))) (Icc 0 1) ∧
    ∀ y, (∃ a c, 0 < a ∧ 0 < c ∧ (orbital (fermiSource z a c) m).E = E ∧
        F (fermiSource z a c) = y) ↔ y ∈ Ioo (F (fermiSource z (R 1) 0)) (F (filled z (R 0))) := by
  let X := fun t => dilate (fermiShape z t) (R t)
  let G := fun t => F (X t)
  have p (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (X t).real univ = z := by
    unfold X
    rw [dilate_total, shape_total hz ht.1]
  have j (x y : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
      (d : X x ≠ X y) (o : Crosses (X x) (X y)) : G x < G y :=
    q _ _ inferInstance inferInstance (p _ hx) (p _ hy)
      ((h _ hx).2.1.trans (h _ hy).2.1.symm) d o
  have v := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have u := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have w := soft_sharp hz one_pos (h _ u).1 (h _ v).1
  have k (x y : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
      (i : x < y) : G x ≠ G y := by
    obtain ⟨d, o|o⟩ := shape_compare hz hx.1 i (h _ hy).1 (h _ hx).1
    · exact (j _ _ hy hx d o).ne'
    exact (j _ _ hx hy d.symm o).ne
  have a : StrictAntiOn G (Icc 0 1) := by
    refine ContinuousOn.strictAntiOn_of_injOn_Icc zero_le_one
      (j _ _ u v w.1 w.2).le c (fun x hx y hy e => ?_)
    exact le_antisymm (le_of_not_gt (fun l => k y x hy hx l e.symm))
      (le_of_not_gt (fun l => k x y hx hy l e))
  refine ⟨a, fun y => ?_⟩
  have g : G 0 = F (filled z (R 0)) := congrArg F (sharp_shape hz (h _ v).1)
  have f : G 1 = F (fermiSource z (R 1) 0) := by
    simp only [G, X, soft_shape hz one_pos (h _ u).1, mul_one, sub_self, mul_zero]
  rw [← g, ← f]
  constructor
  · rintro ⟨b, d, hb, hd, e, rfl⟩
    obtain ⟨i, l⟩ := shape_cover hz hb hd
    have t := Ioo_subset_Icc_self i
    have eq := (h _ t).2.2 (b + d) (by positivity) (by rwa [l])
    have r := congrArg (dilate (fermiShape z (b / (b + d)))) eq.symm
    rw [l] at r
    rw [← r]
    exact ⟨a t u i.2, a v t i.1⟩
  intro i
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc' zero_le_one (show ContinuousOn G (Icc 0 1)
    from c) (Ioo_subset_Icc_self i)
  have r := ht.1.lt_of_ne (fun d => i.2.ne (e.symm.trans (congrArg G d.symm)))
  have s := ht.2.lt_of_ne (fun d => i.1.ne (by rw [← e, d]))
  refine ⟨R t * t, R t * (1 - t), mul_pos (h _ ht).1 r,
    mul_pos (h _ ht).1 (sub_pos.mpr s), ?_⟩
  rw [← soft_shape hz r (h _ ht).1]
  exact ⟨(h _ ht).2.1, e⟩

end Zitter.BoundElectron
