/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTriangle

/-!
# Continuity of a magnetic reading at a moving energy crossing
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B E G u v t : ℝ} {μ ν ω : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω]

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {L X : ι → Measure ℝ≥0} [∀ i, IsFiniteMeasure (L i)] [∀ i, IsFiniteMeasure (X i)]

omit [l.IsCountablyGenerated] in
theorem blend_field_limit {w : ι → ℝ} (c : Tendsto w l (𝓝 t))
    (k : ∀ᶠ i in l, w i ∈ Icc (0 : ℝ) 1) (it : t ∈ Icc (0 : ℝ) 1)
    (p : ∀ r : ℝ, 0 < r → Tendsto (fun i => shells (L i) r) l (𝓝 (shells μ r)))
    (q : ∀ r : ℝ, 0 < r → Tendsto (fun i => shells (X i) r) l (𝓝 (shells ν r)))
    (r : ℝ) (hr : 0 < r) :
    Tendsto (fun i => shells (blend (L i) (X i) (w i)) r) l (𝓝 (shells (blend μ ν t) r)) := by
  rw [blend_potential _ _ it hr]
  refine (((c.const_sub 1).mul (p r hr)).add (c.mul (q r hr))).congr' ?_
  filter_upwards [k] with i hi using (blend_potential _ _ hi hr).symm

/-- At the limit the right endpoint has exactly the required energy,
and the rest of the edge lies strictly below. This decides which side
of a magnetic target all nearby energy crossings lie on. -/
theorem edge_limit (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < z) (hu : z < 1)
    (h : μ.real univ = z) (k : ν.real univ = z)
    (a : ∀ t ∈ Ico (0 : ℝ) 1, (orbital (blend μ ν t) m).E < E)
    (j : ∀ᶠ i in l, (L i).real univ = z ∧ (X i).real univ = z ∧
      (orbital (L i) m).E < E ∧ E < (orbital (X i) m).E)
    (p : ∀ r : ℝ, 0 < r → Tendsto (fun i => shells (L i) r) l (𝓝 (shells μ r)))
    (q : ∀ r : ℝ, 0 < r → Tendsto (fun i => shells (X i) r) l (𝓝 (shells ν r)))
    {P : ℝ → Prop} (u : ∀ᶠ y in 𝓝 (magneticG ν B m), P y) :
    ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) 1, (orbital (blend (L i) (X i) t) m).E = E →
      P (magneticG (blend (L i) (X i) t) B m) := by
  have d (i : ι) (h : (L i).real univ = z ∧ (X i).real univ = z ∧
      (orbital (L i) m).E < E ∧ E < (orbital (X i) m).E) :=
    blend_energy hm hz hu h.1 h.2.1 h.2.2.1.le h.2.2.2.le
  choose! w b using d
  have i := j.mono (fun i hi => (b i hi).1)
  have x (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun y => (orbital (blend (L y) (X y) r) m).E) l
        (𝓝 (orbital (blend μ ν r) m).E) := by
    have n := blend_total hr h k
    refine field_limit (fun y => blend (L y) (X y) r) _ hm (by rwa [n]) n.le hu ?_
      (blend_field_limit tendsto_const_nhds (Eventually.of_forall fun _ => hr) hr p q)
    filter_upwards [j] with y hy
    rw [blend_total hr hy.1 hy.2.1]
    exact ⟨hz, le_rfl⟩
  have t : Tendsto w l (𝓝 1) := by
    refine tendsto_order.mpr ⟨?_, fun y hy => i.mono (fun _ hi => hi.2.trans_lt hy)⟩
    intro y hy
    rcases lt_or_ge y 0 with v|v
    · exact i.mono fun _ hi => v.trans_le hi.1
    have m' : y ∈ Icc (0 : ℝ) 1 := ⟨v, hy.le⟩
    filter_upwards [j, (x y m').eventually (gt_mem_nhds (a y ⟨v, hy⟩))] with n hn g
    obtain ⟨s, r⟩ := b n hn
    by_contra! h'
    rcases h'.eq_or_lt with h'|h'
    · exact (mem_Iio.mp g).ne (h' ▸ r)
    exact (mem_Iio.mp g).asymm (blend_cross hm hz hu hn.1 hn.2.1 s m' h' r.ge hn.2.2.2)
  have c := blend_field_limit t i (right_mem_Icc.mpr zero_le_one) p q
  simp only [blend_stop] at c
  have v := reading_limit (fun y => blend (L y) (X y) (w y)) ν hm hB (by rwa [k]) k.le hu
    (l := l) (by
      filter_upwards [j] with y hy
      rw [blend_total (b y hy).1 hy.1 hy.2.1]
      exact ⟨hz, le_rfl⟩) c
  filter_upwards [j, v.eventually u] with n hn g
  intro r hr h'
  obtain ⟨s, v'⟩ := b n hn
  rcases lt_trichotomy r (w n) with x|x|x
  · exact ((blend_cross hm hz hu hn.1 hn.2.1 hr s x h'.ge hn.2.2.2).ne v'.symm).elim
  · rwa [x]
  exact ((blend_cross hm hz hu hn.1 hn.2.1 s hr x v'.ge hn.2.2.2).ne h'.symm).elim

end Zitter.BoundElectron
