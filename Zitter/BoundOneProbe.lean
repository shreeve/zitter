/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundVariation

/-!
# One magnetic reading controls every spatial detection probability
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m E a b : ℝ} {P Q V : ℝ → ℝ}

/-- Absolute error in an arbitrary three-dimensional acceptance probability.
The comparison may use any point ion at least as tightly bound as the
original equally massive electron. The estimate is linear in the fraction
of the point binding correction lost from the uniform magnetic reading. -/
theorem Radial.detector_error (h : Radial m E V P Q) (d : Regular P Q) (l : Localized P Q)
    (v : Source V) (p : ∀ r, 0 < r → 0 < P r)
    (hm : 0 < m) (ha : 0 < a) (hu : a < 1) (hb : b ≠ 0)
    (he : m * root a ≤ E) (hE : E < m) {s : Set Position} (hs : MeasurableSet s) :
    |chance (spinor P Q spinUp) s - chance (spinor (ground m a) (small m a) spinUp) s| ≤
      2 * ((readout m b V P Q - diracG a) / (2 - diracG a)) := by
  have u := (h.law_bound d l v p hm ha hu he hE).2
  have g := ground_radial m ha hu
  have w := ground_regular hm ha hu
  have j := g.floor_localized w hm ha hu
  have n := h.weight_pos d l
  have t := (chance_from_radial l j n (g.weight_pos w j) hs).trans u
  have eq : (readout m b V P Q - diracG a) / (2 - diracG a) =
      (betaMean P Q - root a) / (1 - root a) := by
    rw [h.readout_eq d l hm hb, h.magnetic_identity d l, diracG]
    have hp := sub_pos.mpr (root_lt_one ha hu)
    have hq : 0 < 2 - 2 / 3 * (1 + 2 * root a) := by linarith
    rw [div_eq_div_iff hq.ne' hp.ne']
    ring
  rw [eq]
  apply le_of_mul_le_mul_left _ (show 0 < 2 * weight P Q by positivity)
  exact t.trans_eq (by ring)

/-- Single-probe theorem. At fixed total nuclear charge, no radius,
charge profile or magnetic dipole input is needed. Only the static Dirac
contribution to the g factor may be used here. -/
theorem one_probe_probability (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (hm : 0 < m) (ha : -m < E) (hb : b ≠ 0)
    (h : Eigen m E (shells μ) (spinor P Q spinUp))
    (d : Regular P Q) (p : ∀ r, 0 < r → 0 < P r) :
    let z := μ.real univ
    let g := readout m b (shells μ) P Q
    let ref := spinor (ground m z) (small m z) spinUp
    let ψ := spinor P Q spinUp
    IsLeast (levels m (shells μ)) E ∧ diracG z ≤ g ∧ g < 2 ∧
    (diracG z = g ↔ μ (Ioi 0) = 0) ∧
    (∀ s : Set Position, MeasurableSet s →
      |chance ψ s - chance ref s| ≤ 2 * ((g - diracG z) / (2 - diracG z))) := by
  have t := h.radial
  have v := spherical_source μ
  have he := t.lower_bound d hz hu ha (shells_above_point μ)
  have hE := (mul_pos hm (root_pos hz hu)).trans_le he
  have u := t.below_mass d v.1 p hm
  have l := t.localized d v.1 v.2 p hE u
  have w := (energy_magnetism_size h d l v.1 p hE u hb).1
  have e := (le_div_iff₀ hm).mpr (by rw [mul_comm]; exact he :
    root (μ.real univ) * m ≤ E)
  have le : diracG (μ.real univ) ≤ readout m b (shells μ) P Q := by
    rw [diracG]
    linarith
  have x := t.inferred_mean d l hm hb
  unfold inferred at x
  refine ⟨t.least_nodeless d v.1 p hE u, le, by linarith [t.beta_lt_one d l p],
    ⟨?_, fun z => (t.point_readout d v.1 p hE u hz hu (shells_supported_zero μ z) hb).symm⟩,
    fun _ hs => t.detector_error d l v.1 p hm hz hu hb he u hs⟩
  intro eq
  have y : E = m * root (μ.real univ) := by
    apply le_antisymm _ he
    have i : E / m ≤ root (μ.real univ) := by unfold diracG at eq; linarith
    rw [mul_comm]
    exact (div_le_iff₀ hm).mp i
  rw [y] at t
  obtain ⟨_, _, j⟩ := t.unique_floor d hm hz hu (shells_above_point μ)
  exact (shell_rigidity μ).mp ⟨_, fun r hr => (j r hr).2.2⟩

end Zitter.BoundElectron
