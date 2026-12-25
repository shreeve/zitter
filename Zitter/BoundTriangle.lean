/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundBlendCross

/-!
# Simultaneous energy and magnetic interpolation
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B E G u v t : ℝ} {μ ν ω : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω]

/-- A two-reading intermediate value theorem. At the lower vertex the
energy is below target, at the other two vertices it is above. The two
side crossings must bracket the magnetic target. -/
theorem triangle_level (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < z) (hu : z < 1)
    (h : μ.real univ = z) (k : ν.real univ = z) (j : ω.real univ = z)
    (a : (orbital μ m).E < E) (b : E < (orbital ν m).E) (d : E < (orbital ω m).E)
    (l : ∀ t ∈ Icc (0 : ℝ) 1, (orbital (blend μ ν t) m).E = E →
      magneticG (blend μ ν t) B m ≤ G)
    (r : ∀ t ∈ Icc (0 : ℝ) 1, (orbital (blend μ ω t) m).E = E →
      G ≤ magneticG (blend μ ω t) B m) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
      (orbital (blend μ (blend ν ω s) t) m).E = E ∧
      magneticG (blend μ (blend ν ω s) t) B m = G := by
  have c (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      E < (orbital (blend ν ω s) m).E := by
    have y := lt_min b d
    have v := blend_concave hm hz hu k j hs
    linarith only [v, y, mul_le_mul_of_nonneg_left (min_le_left (orbital ν m).E
      (orbital ω m).E) (sub_nonneg.mpr hs.2), mul_le_mul_of_nonneg_left
      (min_le_right (orbital ν m).E (orbital ω m).E) hs.1]
  have x (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :=
    blend_energy hm hz hu h (blend_total hs k j) a.le (c _ hs).le
  choose! U w using x
  let F := fun s t => (orbital (blend μ (blend ν ω s) t) m).E
  have p (u : ℝ → ℝ) (e : ContinuousOn u (Icc (0 : ℝ) 1))
      (q : ∀ s ∈ Icc (0 : ℝ) 1, u s ∈ Icc (0 : ℝ) 1) (n : ℝ) (hn : 0 < n) :
      ContinuousOn (fun s => (orbital (blend μ (blend ν ω s) (u s)) n).E) (Icc 0 1) := by
    apply field_continuous (fun s => blend μ (blend ν ω s) (u s)) hn hz hu
      (fun s hs => blend_total (q _ hs) h (blend_total hs k j))
    intro y hy
    refine ContinuousOn.congr (f := fun s => (1 - u s) * shells μ y +
      u s * ((1 - s) * shells ν y + s * shells ω y)) ?_ ?_
    · exact ((continuousOn_const.sub e).mul continuousOn_const).add (e.mul
        (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
          (continuousOn_id.mul continuousOn_const)))
    intro s hs
    dsimp only
    rw [blend_potential _ _ (q _ hs) hy, blend_potential _ _ hs hy]
  have v : ContinuousOn U (Icc 0 1) := crossing_continuous (F := F) w
    (fun t ht => p (fun _ => t) continuousOn_const (fun _ _ => ht) m hm)
    (fun s hs _ hy _ ht q y => blend_cross hm hz hu h (blend_total hs k j) hy ht q y (c _ hs))
  let H := fun s => blend μ (blend ν ω s) (U s)
  have n (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (H s).real univ = z :=
    blend_total (w _ hs).1 h (blend_total hs k j)
  have g := magnetic_path H hm hB (S := Icc (0 : ℝ) 1)
    (fun s hs => by rw [n s hs]; exact ⟨hz, hu⟩) (p U v (fun s hs => (w _ hs).1))
  have i := w 0 (left_mem_Icc.mpr zero_le_one)
  have o := w 1 (right_mem_Icc.mpr zero_le_one)
  have y : G ∈ Icc (magneticG (H 0) B m) (magneticG (H 1) B m) := by
    unfold H
    rw [blend_start] at i
    rw [blend_stop] at o
    rw [blend_start, blend_stop]
    exact ⟨l _ i.1 i.2, r _ o.1 o.2⟩
  obtain ⟨s, hs, gs⟩ := intermediate_value_Icc zero_le_one g y
  exact ⟨s, hs, _, (w _ hs).1, (w _ hs).2, gs⟩

end Zitter.BoundElectron
