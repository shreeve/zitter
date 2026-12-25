/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFermiIntervals

/-!
# Testing rectangles of measurement uncertainty without linearizing
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m n a b c d z u v x y r s t E B : ℝ}

variable {l h g G : ℝ}

/-- With the shape fixed, it suffices to test the two opposite
corners of the rectangle. Both bounds are inclusive. -/
theorem scale_box {P Q : ℝ → ℝ} (p : StrictMonoOn P (Ioi 0))
    (q : MonotoneOn Q (Ioi 0)) (k : ContinuousOn Q (Ioi 0))
    (hu : 0 < u) (hv : 0 < v) (i : P u = l) (j : P v = h)
    (e : l ≤ h) (w : g ≤ G) :
    (∃ s : ℝ, 0 < s ∧ P s ∈ Icc l h ∧ Q s ∈ Icc g G) ↔
      Q u ≤ G ∧ g ≤ Q v := by
  constructor
  · rintro ⟨s, a, ⟨b, c⟩, d, f⟩
    exact ⟨(q hu a ((p.le_iff_le hu a).mp (i.trans_le b))).trans f,
      d.trans (q a hv ((p.le_iff_le a hv).mp (c.trans_eq j.symm)))⟩
  rintro ⟨b, c⟩
  have r := (p.le_iff_le hu hv).mp (i.trans_le (e.trans_eq j.symm))
  have t : Icc u v ⊆ Ioi 0 := fun _ hs => hu.trans_le hs.1
  obtain ⟨s, hs, d⟩ := intermediate_value_Icc r (k.mono t)
    (show max g (Q u) ∈ Icc (Q u) (Q v) from
      ⟨le_max_right _ _, max_le c (q hu hv r)⟩)
  exact ⟨s, t hs, ⟨i.symm.trans_le (p.monotoneOn hu (t hs) hs.1),
    (p.monotoneOn (t hs) hv hs.2).trans_eq j⟩, (le_max_left _ _).trans_eq d.symm,
    d.trans_le (max_le w b)⟩

theorem scale_readouts (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (a : μ {0} = 0)
    (F : Measure ℝ≥0 → ℝ)
    (d : (∃ B, B ≠ 0 ∧ F = fun ν => magneticG ν B m) ∨
      (∃ n, m < n ∧ F = fun ν => (orbital ν n).E)) :
    MonotoneOn (fun s => F (dilate μ s)) (Ioi 0) ∧
      ContinuousOn (fun s => F (dilate μ s)) (Ioi 0) := by
  have c (n : ℝ) (hn : 0 < n) :
      ContinuousOn (fun s => (orbital (dilate μ s) n).E) (Ioi 0) :=
    (dilation_energy μ hn hz hu a).1.mono Ioi_subset_Ici_self
  rcases d with ⟨B, hB, rfl⟩|⟨n, i, rfl⟩
  · refine ⟨?_, magnetic_path _ hm hB
      (fun _ _ => by rw [dilate_total]; exact ⟨hz, hu⟩) c⟩
    intro x hx y hy i
    rcases i.eq_or_lt with rfl|j
    · exact le_rfl
    dsimp only
    rw [magnetic_dilate μ hm hz hu hx hB, magnetic_dilate μ hm hz hu hy hB]
    exact (magnetic_mass μ (mul_pos hx hm) (mul_lt_mul_of_pos_right j hm) hz hu hB).1
  exact ⟨(dilation_energy μ (hm.trans i) hz hu a).2.1.monotoneOn, c n (hm.trans i)⟩

theorem shape_box (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (F : Measure ℝ≥0 → ℝ)
    (d : (∃ B, B ≠ 0 ∧ F = fun ν => magneticG ν B m) ∨
      (∃ n, m < n ∧ F = fun ν => (orbital ν n).E))
    (a : 0 < u) (b : 0 < v) (i : (orbital (dilate (fermiShape z t) u) m).E = l)
    (j : (orbital (dilate (fermiShape z t) v) m).E = h) (e : l ≤ h) (w : g ≤ G) :
    (∃ x y, 0 < x ∧ 0 < y ∧ x / (x + y) = t ∧
      (orbital (fermiSource z x y) m).E ∈ Icc l h ∧ F (fermiSource z x y) ∈ Icc g G) ↔
      F (dilate (fermiShape z t) u) ≤ G ∧ g ≤ F (dilate (fermiShape z t) v) := by
  have r := shape_total hz ht.1.le
  have m₁ := hz.trans_eq r.symm
  have m₂ := r.trans_lt hu
  have k := shape_no_core hz ht.1.le
  have q := scale_readouts _ hm m₁ m₂ k F d
  rw [← scale_box (dilation_energy _ hm m₁ m₂ k).2.1 q.1 q.2 a b i j e w]
  constructor
  · rintro ⟨x, y, p, o, rfl, f⟩
    exact ⟨x + y, by positivity, by rwa [(shape_cover hz p o).2]⟩
  rintro ⟨s, hs, e⟩
  refine ⟨s * t, s * (1 - t), mul_pos hs ht.1, mul_pos hs (sub_pos.mpr ht.2), ?_, ?_⟩
  · rw [show s * t + s * (1 - t) = s by ring, mul_comm, mul_div_cancel_right₀ _ hs.ne']
  rwa [← soft_shape hz ht.1 hs]

end Zitter.BoundElectron
