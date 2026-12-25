/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFermiEnvelope

/-!
# A two-endpoint consistency test with error bars
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m n a b c d z u v x y r s t E B : ℝ}

variable {l h g G : ℝ}

/-- Calibrate the c=0 edge at the lower energy, the uniform ball at the
upper. These two predictions suffice even for finite intervals. -/
theorem fermi_box (hm : 0 < m) (hz : 0 < z) (hu : z < 1)
    (a : m * root z < l) (b : h < m) (e : l ≤ h)
    (F : Measure ℝ≥0 → ℝ)
    (d : (∃ B, B ≠ 0 ∧ F = fun ν => magneticG ν B m) ∨
      (∃ n, m < n ∧ F = fun ν => (orbital ν n).E)) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧
      (orbital (fermiSource z u 0) m).E = l ∧ (orbital (filled z v) m).E = h ∧
      ∀ g G, g ≤ G →
        ((∃ x y, 0 < x ∧ 0 < y ∧ (orbital (fermiSource z x y) m).E ∈ Icc l h ∧
          F (fermiSource z x y) ∈ Icc g G) ↔
          F (fermiSource z u 0) < G ∧ g < F (filled z v)) := by
  obtain ⟨U, p, s, c⟩ := shape_trace hm hz hu a (e.trans_lt b) F d
  obtain ⟨V, q, j, k⟩ := shape_trace hm hz hu (a.trans_le e) b F d
  have w := p _ (right_mem_Icc.mpr zero_le_one)
  have r := q _ (left_mem_Icc.mpr zero_le_one)
  have f : dilate (fermiShape z 1) (U 1) = fermiSource z (U 1) 0 := by
    rw [soft_shape hz one_pos w.1, mul_one, sub_self, mul_zero]
  have y := sharp_shape hz r.1
  refine ⟨U 1, V 0, w.1, r.1, by rw [← f, w.2], by rw [← y, r.2], fun g G i => ?_⟩
  have o (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      F (dilate (fermiShape z t) (U t)) ≤ F (dilate (fermiShape z t) (V t)) := by
    have zt := shape_total hz ht.1
    have z₁ := hz.trans_eq zt.symm
    have z₂ := zt.trans_lt hu
    have n := shape_no_core hz ht.1
    obtain ⟨x, l₁⟩ := p t ht
    obtain ⟨v, l₂⟩ := q t ht
    exact (scale_readouts _ hm z₁ z₂ n F d).1 x v
      (((dilation_energy _ hm z₁ z₂ n).2.1.le_iff_le x v).mp (l₁.trans_le (e.trans_eq l₂.symm)))
  rw [← f, ← y, ← envelope_overlap s j c k o i]
  have test (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :=
    shape_box hm hz hu ht F d (p t (Ioo_subset_Icc_self ht)).1 (q t (Ioo_subset_Icc_self ht)).1
      (p t (Ioo_subset_Icc_self ht)).2 (q t (Ioo_subset_Icc_self ht)).2 e i
  constructor
  · rintro ⟨x, y, hx, hy, w⟩
    have t := (shape_cover hz hx hy).1
    exact ⟨_, t, (test _ t).mp ⟨x, y, hx, hy, rfl, w⟩⟩
  rintro ⟨t, ht, w⟩
  obtain ⟨x, y, hx, hy, _, zt⟩ := (test _ ht).mpr w
  exact ⟨x, y, hx, hy, zt⟩

end Zitter.BoundElectron
