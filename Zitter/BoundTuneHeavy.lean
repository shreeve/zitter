/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundHeavy

/-!
# Realizing any compatible pair of 1s energies with two shells
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m n z w B E Y R : ℝ} {H S : ℝ≥0} {μ ν : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem remote_band (hm : 0 < m) (hz : 0 < z) (hu : z < 1)
    (p : 0 < w) (q : w ≤ z) (h : 0 < (H : ℝ)) :
    (orbital (endpoints z w H) m).E ∈
      Icc (m * root (z - w) - z / (H : ℝ)) (m * root (z - w)) := by
  have i := endpoints_total p.le q H
  have f := orbital_spec (endpoints z w H) hm (by rwa [i]) (by rwa [i])
  rcases q.eq_or_lt with x|x
  · subst w
    have j : endpoints z z H = singleShell z H := by simp [endpoints, singleShell]
    have k := shell_shallow hm hz hu h
    rw [shellEnergy, Real.toNNReal_coe] at k
    rw [sub_self, show root 0 = 1 by simp [root], mul_one]
    exact ⟨by rwa [j], f.bound.le⟩
  have n := sub_pos.mpr x
  have y : z - w < 1 := by linarith
  have g := orbital_spec (singleShell (z - w) 0) hm (by rwa [single_total n.le])
    (by rwa [single_total n.le])
  have k := (f.offset_order g (c := z / (H : ℝ)) (fun r hr => by
    rw [endpoints_potential p.le q H hr, singleShell, shells_atom _ n hr, point, neg_div,
      div_eq_mul_inv, div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_left (inv_anti₀ h (le_max_right r (H : ℝ))) p.le,
      mul_le_mul_of_nonneg_right q (inv_nonneg.mpr h.le)])).1
  rw [g.radial.energy_of_point g.regular g.pos g.energy g.bound g.source n y (shells_atom _ n)] at k
  exact ⟨by linarith only [k], endpoints_energy hm p x hu H⟩

theorem tune_heavy (hm : 0 < m) (i : m < n) (hz : 0 < z) (hu : z < 1)
    (l : m * root z < E) (p : 0 < R) (e : shellEnergy m z R = E)
    (a : E / m < Y / n) (b : Y ≤ shellEnergy n z R) :
    ∃ H : ℝ≥0, R ≤ (H : ℝ) ∧ ∃ w ∈ Ioc 0 z,
      (orbital (endpoints z w H) m).E = E ∧ (orbital (endpoints z w H) n).E = Y := by
  obtain ⟨w, c, j, h⟩ := tune_path hm hz hu l p e
  let μ := fun x : ℝ => endpoints z (w x) x.toNNReal
  have hn := hm.trans i
  have s : ContinuousOn (fun x => (orbital (μ x) n).E) (Ici R) :=
    endpoint_continuous (R := id) (w := w) hn hz hu (fun _ hx => p.trans_le hx)
      (fun _ hx => ⟨(h _ hx).1.1.le, (h _ hx).1.2⟩) continuousOn_id c
  have r : Y ≤ (orbital (μ R) n).E := by
    have v : μ R = singleShell z R.toNNReal := by simp [μ, endpoints, singleShell, j]
    rw [v]
    exact b
  obtain ⟨T, u, q, f⟩ := far_radius m z E R (2 / 3 * (1 + 2 * (Y / n))) hm hz
    (by linarith only [a])
  have y : (orbital (μ T) n).E < Y := by
    have v := h T u
    have k := (remote_band hm hz hu v.1.1 v.1.2
      (H := T.toNNReal) (by rwa [Real.coe_toNNReal _ q.le])).1
    rw [v.2, Real.coe_toNNReal _ q.le] at k
    have t := (remote_band hn hz hu v.1.1 v.1.2
      (H := T.toNNReal) (by rwa [Real.coe_toNNReal _ q.le])).2
    have x : (E + z / T) / m < Y / n := by unfold inferred at f; linarith only [f]
    have l : root (z - w T) < Y / n :=
      lt_of_le_of_lt ((le_div_iff₀' hm).mpr (by linarith only [k])) x
    exact t.trans_lt ((lt_div_iff₀' hn).mp l)
  obtain ⟨S, x, t⟩ := intermediate_value_Icc' u (s.mono Icc_subset_Ici_self)
    (show Y ∈ Icc (orbital (μ T) n).E (orbital (μ R) n).E from ⟨y.le, r⟩)
  exact ⟨S.toNNReal, by rw [Real.coe_toNNReal _ (p.trans_le x.1).le]; exact x.1,
    w S, (h _ x.1).1, (h _ x.1).2, t⟩

end Zitter.BoundElectron
