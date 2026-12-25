/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundExamples

/-!
# Sharpness at every allowed magnetic reading
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m a b E g : ℝ} {P Q : ℝ → ℝ}

theorem point_hyperfine (hm : 0 < m) (ha : 0 < a) (hs : 4 * a ^ 2 < 3) (hb : b ≠ 0) :
    let P := ground m a
    let Q := small m a
    readout m b (point a) P Q = diracG a ∧
    hyperfine m (fun _ => 1) (spinor P Q spinUp) = ceiling (diracG a) ∧
    ceiling (diracG a) = a ^ 3 / (root a * (2 * root a - 1)) := by
  obtain ⟨hu, hh⟩ := subcritical ha hs
  have h := ground_radial m ha hu
  have d := ground_regular hm ha hu
  have l := h.floor_localized d hm ha hu
  have rd := (h.readout_eq d l hm hb).trans (h.ground_g d hm ha hu)
  have hg : 4 / 3 < readout m b (point a) (ground m a) (small m a) := by
    rw [rd, diracG]
    linarith
  have t : Tendsto (point a) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := -a)).div_atTop tendsto_id
  have eq := (zeeman_hyperfine (h.eigen upper_up) d l (source_point ha) (point_concave a)
    t (fun _ hr => ground_pos m a hr) (mul_pos hm (root_pos ha hu))
    (mul_lt_of_lt_one_right hm (root_lt_one ha hu)) hb hg (F := fun _ => 1)
    measurable_const (fun _ _ => ⟨zero_le_one, le_rfl⟩)).2.2.2.2.2
  have x : inferred (diracG a) = root a := by unfold inferred diracG; ring
  rw [rd, x, root_involution ha hu] at eq
  exact ⟨rd, eq.mpr (fun _ _ => rfl), by rw [ceiling, x, root_involution ha hu]⟩

/-- For every allowed reading, the comparison ion exists and is unique in
coupling. Its mass can be fixed in advance. The coupling is real, so it need
not be an integer multiple of the fine-structure constant. -/
theorem optimal_reference (hm : 0 < m) (hb : b ≠ 0) (hl : 4 / 3 < g) (hg : g < 2) :
    let a := root (inferred g)
    let P := ground m a
    let Q := small m a
    0 < a ∧ 4 * a ^ 2 < 3 ∧
    IsLeast (levels m (point a)) (m * inferred g) ∧
    Eigen m (m * inferred g) (point a) (spinor P Q spinUp) ∧
    Regular P Q ∧ (∀ r, 0 < r → 0 < P r) ∧
    readout m b (point a) P Q = g ∧
    hyperfine m (fun _ => 1) (spinor P Q spinUp) = ceiling g ∧
    ∀ z, 0 < z → z < 1 → diracG z = g → z = a := by
  have hp : 1 / 2 < inferred g := by unfold inferred; linarith
  have h0 : 0 < inferred g := by linarith
  have hu : inferred g < 1 := by unfold inferred; linarith
  let a := root (inferred g)
  have ha : 0 < a := root_pos h0 hu
  have ha' : a < 1 := root_lt_one h0 hu
  have hs : 4 * a ^ 2 < 3 := by unfold a; nlinarith [root_sq h0 hu]
  have e : root a = inferred g := root_involution h0 hu
  have q : diracG a = g := by rw [diracG, e, inferred]; ring
  have t := point_hyperfine hm ha hs hb
  dsimp only at t
  rw [q] at t
  have low := least_cartesian hm ha ha'
  have ev := (ground_radial m ha ha').eigen upper_up
  rw [e] at low ev
  refine ⟨ha, hs, low, ev, ground_regular hm ha ha', fun _ hr => ground_pos _ _ hr,
    t.1, t.2.1, ?_⟩
  intro z hz hz' eq
  have ez : inferred g = root z := by rw [← eq, inferred, diracG]; ring
  exact (root_involution hz hz').symm.trans (congrArg root ez.symm)

/-- Fix mass and Zeeman response. For any positive amount of charge at
nonzero radius the actual point-dipole signal is strictly smaller than
the signal of the uniquely matched point ion. -/
theorem same_g_weaker_core (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hz : 0 < μ.real univ) (hs : 4 * (μ.real univ) ^ 2 < 3) (nz : μ (Ioi 0) ≠ 0)
    (hm : 0 < m) (ha : -m < E) (hb : b ≠ 0)
    (h : Eigen m E (shells μ) (spinor P Q spinUp))
    (d : Regular P Q) (p : ∀ r, 0 < r → 0 < P r) :
    let g := readout m b (shells μ) P Q
    let a := root (inferred g)
    let U := ground m a
    let W := small m a
    readout m b (point a) U W = g ∧
    hyperfine m (fun _ => 1) (spinor P Q spinUp) <
      hyperfine m (fun _ => 1) (spinor U W spinUp) := by
  obtain ⟨_, hl, hg, _, hi, eq⟩ := electron_two_probes μ hz hs hm ha hb h d p
  obtain ⟨_, _, _, _, _, _, r, t, _⟩ := optimal_reference hm hb hl hg
  exact ⟨r, (hi.lt_of_ne (mt eq.mp nz)).trans_eq t.symm⟩

end Zitter.BoundElectron
