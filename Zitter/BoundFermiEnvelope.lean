/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFermiBox

/-!
# Fermi fits with measurement intervals
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m n a b c d z u v x y r s t E B : ℝ}

variable {l h g G : ℝ}

theorem envelope_overlap {P Q : ℝ → ℝ}
    (p : StrictAntiOn P (Icc 0 1)) (q : StrictAntiOn Q (Icc 0 1))
    (k : ContinuousOn P (Icc 0 1)) (j : ContinuousOn Q (Icc 0 1))
    (r : ∀ t ∈ Icc (0 : ℝ) 1, P t ≤ Q t) (w : g ≤ G) :
    (∃ t ∈ Ioo (0 : ℝ) 1, P t ≤ G ∧ g ≤ Q t) ↔ P 1 < G ∧ g < Q 0 := by
  have v := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have u := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  constructor
  · rintro ⟨t, a, b, c⟩
    have x := Ioo_subset_Icc_self a
    exact ⟨(p x u a.2).trans_le b, c.trans_lt (q v x a.1)⟩
  rintro ⟨a, b⟩
  rcases lt_or_ge G (P 0) with i|i
  · obtain ⟨t, ht, e⟩ := intermediate_value_Ioo' zero_le_one k
      (show G ∈ Ioo (P 1) (P 0) from ⟨a, i⟩)
    exact ⟨t, ht, e.le, (w.trans_eq e.symm).trans (r t (Ioo_subset_Icc_self ht))⟩
  obtain ⟨x, d, f⟩ := exists_between (max_lt (q v u zero_lt_one) b)
  obtain ⟨t, ht, e⟩ := intermediate_value_Ioo' zero_le_one j
    (show x ∈ Ioo (Q 1) (Q 0) from ⟨(le_max_left _ _).trans_lt d, f⟩)
  exact ⟨t, ht, (p v (Ioo_subset_Icc_self ht) ht.1).le.trans i,
    ((le_max_right _ _).trans_lt d).le.trans_eq e.symm⟩

theorem shape_trace (hm : 0 < m) (hz : 0 < z) (hu : z < 1)
    (a : m * root z < E) (b : E < m)
    (F : Measure ℝ≥0 → ℝ)
    (d : (∃ B, B ≠ 0 ∧ F = fun ν => magneticG ν B m) ∨
      (∃ n, m < n ∧ F = fun ν => (orbital ν n).E)) :
    ∃ R : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1,
        0 < R t ∧ (orbital (dilate (fermiShape z t) (R t)) m).E = E) ∧
      StrictAntiOn (fun t => F (dilate (fermiShape z t) (R t))) (Icc 0 1) ∧
      ContinuousOn (fun t => F (dilate (fermiShape z t) (R t))) (Icc 0 1) := by
  obtain ⟨R, c, k, _, _, u, v⟩ := fermi_intervals hm hz hu a b
  let X := fun t => dilate (fermiShape z t) (R t)
  have p (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (X t).real univ = z := by
    unfold X
    rw [dilate_total, shape_total hz ht.1]
  have j (n : ℝ) (hn : 0 < n) : ContinuousOn (fun t => (orbital (X t) n).E) (Icc 0 1) :=
    field_continuous X hn hz hu p (fun _ hr => shape_path hz c (fun _ ht => (k _ ht).1) hr)
  rcases d with ⟨B, hB, rfl⟩|⟨n, i, rfl⟩
  · exact ⟨R, k, (u B hB).1, magnetic_path X hm hB
      (fun t ht => by rw [p t ht]; exact ⟨hz, hu⟩) j⟩
  exact ⟨R, k, (v n i).1, j n (hm.trans i)⟩

end Zitter.BoundElectron
