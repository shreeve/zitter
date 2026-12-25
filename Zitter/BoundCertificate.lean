/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundEstimate

/-!
# A quantitative reconstruction guarantee from two magnetic probes
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m E a b g : ℝ} {V P Q F : ℝ → ℝ}

theorem ceiling_pos (hl : 4 / 3 < g) (hr : g < 2) : 0 < ceiling g := by
  have u : 1 / 2 < inferred g := by unfold inferred; linarith
  have x : inferred g < 1 := by unfold inferred; linarith
  have y : 0 < inferred g := by linarith
  have z : 0 < 2 * inferred g - 1 := by linarith
  unfold ceiling
  have := root_pos y x
  positivity

/-- A finite, subcritical, nonnegative distribution of spherical electric
shells, regular endpoints, a nodeless upper component and the Cartesian
Dirac equation above -m. The two first-order magnetic probes are the same
as in spherical_hyperfine. A bounded magnetic distribution is allowed.

The fraction by which the electronic dipole signal misses its g-dependent
maximum controls the loss of fidelity with an explicit Coulomb ground state,
including both radial components. No charge radius is an input. -/
theorem two_probe_fidelity (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hz : 0 < μ.real univ) (hs : 4 * (μ.real univ) ^ 2 < 3)
    (hm : 0 < m) (he : -m < E) (hb : b ≠ 0)
    (h : Eigen m E (shells μ) (spinor P Q spinUp))
    (d : Regular P Q) (p : ∀ r, 0 < r → 0 < P r)
    (fm : Measurable F) (hf : ∀ r, 0 < r → 0 ≤ F r ∧ F r ≤ 1) :
    let g := readout m b (shells μ) P Q
    let H := hyperfine m F (spinor P Q spinUp)
    let a := root (inferred g)
    let f := fidelity P Q (ground m a) (small m a)
    0 < ceiling g ∧ 0 ≤ H ∧ H ≤ ceiling g ∧ 0 ≤ f ∧ f ≤ 1 ∧
    1 - f ≤ 8 / 3 * (1 - H / ceiling g) := by
  obtain ⟨_, lo, up, l, _, gl, gr, _, _, nn, le, hi, _⟩ :=
    spherical_hyperfine μ hz hs hm he hb h d p fm hf
  have hc := ceiling_pos gl gr
  let g := readout m b (shells μ) P Q
  let a := root (inferred g)
  have u : 1 / 2 < inferred g := by unfold g inferred; linarith
  have y : 0 < inferred g := by linarith
  have w : inferred g < 1 := by unfold g inferred; linarith
  have ha : 0 < a := root_pos y w
  have hu : a < 1 := root_lt_one y w
  have eq : root a = inferred g := root_involution y w
  have hg : 1 / 2 < root a := by rw [eq]; exact u
  have v := spherical_source μ
  have hE : 0 < E := by linarith
  have e : E ≤ m * root a := by
    rw [eq, mul_comm, ← div_le_iff₀ hm]
    unfold inferred g
    linarith [(energy_magnetism_size h d l v.1 p hE up hb).1]
  have t := h.radial
  have q : betaMean P Q = root a := (t.inferred_mean d l hm hb).symm.trans eq.symm
  have k := (t.flow_order d v.1 v.2 p hE up).2
  have j := t.leakage_bound d l hm p k ha hu q hg
  have i := t.inverse_int d l hm p k (show 1 / 2 < betaMean P Q by rw [q]; exact hg)
    (n := 2) le_rfl
  have ij := t.project_estimate d l hm hE e ha hu hg hs (shells_above_point μ) j.1
  have res := overlap_arithmetic hm ha hu (t.weight_pos d l) hg ij j.2
  have grnd := ground_radial m ha hu
  have br := ground_regular hm ha hu
  have f := fidelity_range t d l grnd br (grnd.floor_localized br hm ha hu)
  have eqH : hyperfine m (fun _ => 1) (spinor P Q spinUp) =
      invMoment 2 (flow P Q) / weight P Q / (2 * m ^ 2) := by
    rw [hyperfine, (t.point_probe i).2, contact]
    ring
  have eqC : ceiling g = a ^ 3 / (root a * (2 * root a - 1)) := by rw [eq]; rfl
  rw [← eqH, ← eqC] at res
  refine ⟨hc, nn, le.trans hi, f.1, f.2, res.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (div_le_div_of_nonneg_right le hc.le) _) (by norm_num)

/-- If the dipole factor reaches 99.9 percent of the ceiling, the normalized
squared overlap is at least 374/375. -/
theorem fidelity_example {A H f : ℝ} (hA : 0 < A)
    (h : 1 - f ≤ 8 / 3 * (1 - H / A)) (v : 999 / 1000 * A ≤ H) :
    374 / 375 ≤ f := by
  linarith [(le_div_iff₀ hA).mpr v]

end Zitter.BoundElectron
