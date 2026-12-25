/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFermiSweep

/-!
# Exact compatibility intervals for two-parameter Fermi fits
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m n a b c d z u v x y r s t E B : ℝ}

/-- Once energy fixes the scale, both g and every heavier 1s energy
strictly decrease with a/(a+c). The strict inequalities at the ends
encode the assumptions a > 0 and c > 0. -/
theorem fermi_intervals (hm : 0 < m) (hz : 0 < z) (hu : z < 1)
    (l : m * root z < E) (u : E < m) :
    ∃ R : ℝ → ℝ, ContinuousOn R (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < R t ∧ (orbital (dilate (fermiShape z t) (R t)) m).E = E) ∧
    (orbital (filled z (R 0)) m).E = E ∧ (orbital (fermiSource z (R 1) 0) m).E = E ∧
    (∀ B, B ≠ 0 →
      StrictAntiOn (fun t => magneticG (dilate (fermiShape z t) (R t)) B m) (Icc 0 1) ∧
      ∀ g, (∃ a c, 0 < a ∧ 0 < c ∧ (orbital (fermiSource z a c) m).E = E ∧
        magneticG (fermiSource z a c) B m = g) ↔
        g ∈ Ioo (magneticG (fermiSource z (R 1) 0) B m) (magneticG (filled z (R 0)) B m)) ∧
    (∀ n, m < n →
      StrictAntiOn (fun t => (orbital (dilate (fermiShape z t) (R t)) n).E) (Icc 0 1) ∧
      ∀ y, (∃ a c, 0 < a ∧ 0 < c ∧ (orbital (fermiSource z a c) m).E = E ∧
        (orbital (fermiSource z a c) n).E = y) ↔
        y ∈ Ioo (orbital (fermiSource z (R 1) 0) n).E (orbital (filled z (R 0)) n).E) := by
  obtain ⟨R, k, h⟩ := shape_calibration hm hz hu l u
  let X := fun t => dilate (fermiShape z t) (R t)
  have v := h _ (left_mem_Icc.mpr zero_le_one)
  have w := h _ (right_mem_Icc.mpr zero_le_one)
  have p (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (X t).real univ = z := by
    unfold X
    rw [dilate_total, shape_total hz ht.1]
  have d (n : ℝ) (hn : 0 < n) : ContinuousOn (fun t => (orbital (X t) n).E) (Icc 0 1) :=
    field_continuous X hn hz hu p (fun _ hr => shape_path hz k (fun _ ht => (h _ ht).1) hr)
  refine ⟨R, k, fun _ ht => ⟨(h _ ht).1, (h _ ht).2.1⟩, ?_, ?_, fun B hB => ?_, fun n i => ?_⟩
  · rw [← sharp_shape hz v.1, v.2.1]
  · simpa only [soft_shape hz one_pos w.1, mul_one, sub_self, mul_zero] using w.2.1
  · refine shape_sweep hz h (fun μ => magneticG μ B m)
      (magnetic_path X hm hB (fun t ht => by rw [p _ ht]; exact ⟨hz, hu⟩) d) ?_
    intro μ ν _ _ a b e t o
    have q := o.magnetic hm hB (by rwa [a]) (by rwa [a]) (by rwa [b]) (by rwa [b]) e.le
    exact q.1.lt_of_ne (q.2.not.mpr t)
  refine shape_sweep hz h (fun μ => (orbital μ n).E) (d _ (hm.trans i)) ?_
  intro μ ν _ _ a b e t o
  have q := o.heavier hm i (by rwa [a]) (by rwa [a]) (by rwa [b]) (by rwa [b]) t e.le
  rw [e, sub_self, sub_neg] at q
  exact q

end Zitter.BoundElectron
