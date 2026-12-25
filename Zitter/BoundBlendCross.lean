/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFieldLimit

/-!
# Solving for the energy on a chord of charge distributions
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B E G u v t : ℝ} {μ ν ω : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω]

theorem blend_start (μ ν : Measure ℝ≥0) : blend μ ν 0 = μ := by simp [blend]

theorem blend_stop (μ ν : Measure ℝ≥0) : blend μ ν 1 = ν := by simp [blend]

theorem blend_concave (hm : 0 < m) (hz : 0 < z) (hu : z < 1)
    (h : μ.real univ = z) (k : ν.real univ = z) (i : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * (orbital μ m).E + t * (orbital ν m).E ≤ (orbital (blend μ ν t) m).E := by
  rcases i.1.eq_or_lt with a|a
  · simp [← a, blend_start]
  rcases i.2.eq_or_lt with b|b
  · simp [b, blend_stop]
  have f := orbital_spec μ hm (by rwa [h]) (by rwa [h])
  have g := orbital_spec ν hm (by rwa [k]) (by rwa [k])
  have p := blend_total i h k
  have j := orbital_spec (blend μ ν t) hm (by rwa [p]) (by rwa [p])
  exact (f.concavity j g ⟨a, b⟩ (fun r hr => blend_potential _ _ i hr)).1

/-- A level below the terminal energy can be crossed at most once.
The energy need not be increasing near the terminal distribution. -/
theorem blend_cross (hm : 0 < m) (hz : 0 < z) (hu : z < 1)
    (h : μ.real univ = z) (k : ν.real univ = z)
    (i : u ∈ Icc (0 : ℝ) 1) (j : v ∈ Icc (0 : ℝ) 1) (w : u < v)
    (a : E ≤ (orbital (blend μ ν u) m).E) (b : E < (orbital ν m).E) :
    E < (orbital (blend μ ν v) m).E := by
  rcases j.2.eq_or_lt with q|q
  · rwa [q, blend_stop]
  let t := (v - u) / (1 - u)
  have c := sub_pos.mpr (w.trans q)
  have d : 0 < t := div_pos (sub_pos.mpr w) c
  have e : t < 1 := (div_lt_one c).mpr (by linarith only [q])
  have p := blend_total i h k
  have s := blend_total j h k
  have f := orbital_spec (blend μ ν u) hm (by rwa [p]) (by rwa [p])
  have l := orbital_spec (blend μ ν v) hm (by rwa [s]) (by rwa [s])
  have g := orbital_spec ν hm (by rwa [k]) (by rwa [k])
  have x := (f.concavity l g (t := t) ⟨d, e⟩ (by
    intro r hr
    rw [blend_potential _ _ i hr, blend_potential _ _ j hr]
    unfold t
    field_simp
    ring)).1
  linarith only [x, mul_lt_mul_of_pos_left b d, mul_le_mul_of_nonneg_left a (sub_nonneg.mpr e.le)]

theorem crossing_continuous {F : ℝ → ℝ → ℝ} {w : ℝ → ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, w x ∈ Icc 0 1 ∧ F x (w x) = E)
    (c : ∀ y ∈ Icc (0 : ℝ) 1, ContinuousOn (fun x => F x y) (Icc (0 : ℝ) 1))
    (s : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
      y < z → E ≤ F x y → E < F x z) : ContinuousOn w (Icc 0 1) := by
  have l (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      y < w x ↔ F x y < E := by
    obtain ⟨p, q⟩ := h _ hx
    constructor
    · intro i
      exact lt_of_not_ge (fun k => (s x hx y hy _ p i k).ne q.symm)
    intro i
    by_contra! k
    rcases k.eq_or_lt with r|r
    · exact i.ne (r ▸ q)
    exact i.not_ge (s x hx _ p y hy r q.ge).le
  have u (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      w x < y ↔ E < F x y := by
    obtain ⟨p, q⟩ := h _ hx
    refine ⟨fun v => s x hx _ p y hy v q.ge, fun i => ?_⟩
    rcases lt_trichotomy y (w x) with j|j|j
    · exact (i.asymm ((l x hx y hy).mp j)).elim
    · exact (i.ne (by rw [j, q])).elim
    exact j
  intro x hx
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro y hy
    rcases lt_or_ge y 0 with i|i
    · filter_upwards [self_mem_nhdsWithin] with v hv using i.trans_le (h _ hv).1.1
    have t : y ∈ Icc (0 : ℝ) 1 := ⟨i, (hy.trans_le (h _ hx).1.2).le⟩
    filter_upwards [self_mem_nhdsWithin, (c _ t _ hx).tendsto.eventually
      (gt_mem_nhds ((l x hx y t).mp hy))] with v hv j using (l v hv y t).mpr j
  intro y hy
  rcases lt_or_ge 1 y with i|i
  · filter_upwards [self_mem_nhdsWithin] with v hv using (h _ hv).1.2.trans_lt i
  have t : y ∈ Icc (0 : ℝ) 1 := ⟨((h _ hx).1.1.trans_lt hy).le, i⟩
  filter_upwards [self_mem_nhdsWithin, (c _ t _ hx).tendsto.eventually
    (lt_mem_nhds ((u x hx y t).mp hy))] with v hv j using (u v hv y t).mpr j

end Zitter.BoundElectron
