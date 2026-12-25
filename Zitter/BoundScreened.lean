/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundBestInputs

/-!
# Electric fields with a point center and screening charge
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {Z q a₀ E₀ e₀ : ℝ} {W F G Y : ℝ → ℝ}

/-- Two-sided bounds on the potential and a one-sided bound on the
radial field. For a smooth potential the two monotonicity assumptions
are exactly 0 ≤ r² V'(r) ≤ Z. No sign on the source density is assumed. -/
structure ForceBand (Z z : ℝ) (V : ℝ → ℝ) : Prop where
  tail : 0 < z
  subcritical : Z < 1
  law : ∀ r, 0 < r → effective V r ∈ Icc z Z
  correction : AntitoneOn (fun r => V r - point Z r) (Ioi 0)
  cont : ContinuousOn V (Ioi 0)
  mono : MonotoneOn V (Ioi 0)

theorem ForceBand.strength (h : ForceBand Z z V) : z ≤ Z :=
  (h.law 1 one_pos).1.trans (h.law 1 one_pos).2

theorem ForceBand.pos (h : ForceBand Z z V) : 0 < Z := h.tail.trans_le h.strength

theorem ForceBand.bound (h : ForceBand Z z V) (r : ℝ) (hr : 0 < r) :
    point Z r ≤ V r ∧ V r ≤ point z r := by
  obtain ⟨a,b⟩ := h.law r hr
  rw [point,point,div_le_iff₀ hr,le_div_iff₀ hr]
  unfold effective at a b
  exact ⟨by linarith only [b],by linarith only [a]⟩

theorem ForceBand.box (h : ForceBand Z z V) (r : ℝ) (hr : 0 < r) :
    point Z r ≤ V r ∧ V r ≤ 0 :=
  ⟨(h.bound r hr).1, (h.bound r hr).2.trans
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.tail.le) hr.le)⟩

theorem ForceBand.phase (h : ForceBand Z z V) (hk : k ≤ -1 ∨ 1 ≤ k) :
    PhaseSource k V := by
  apply phase_of_edge hk h.mono (fun _ hr => (h.box _ hr).2)
  intro r hr s hs w
  have t := h.correction hr hs w
  dsimp only [point] at t
  have b := div_le_div_of_nonneg_left (sub_nonneg.mpr h.subcritical.le) hr w
  rw [sub_div,sub_div] at b
  rw [neg_div,neg_div] at t
  dsimp only
  linarith only [b,t]

theorem ForceBand.vanish (h : ForceBand Z z V) : Tendsto V atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_const_nhds (x := -Z)).div_atTop tendsto_id) tendsto_const_nhds
    (by filter_upwards [eventually_gt_atTop 0] with _ hr using (h.box _ hr).1)
    (by filter_upwards [eventually_gt_atTop 0] with _ hr using (h.box _ hr).2)

/-- Z is now the actual central coupling and the effective charge
is nonincreasing. A negative cloud around a point is an example. -/
structure Screened (Z z : ℝ) (V : ℝ → ℝ) : Prop extends ForceBand Z z V where
  core : Tendsto (effective V) (𝓝[>] 0) (𝓝 Z)
  decreasing : AntitoneOn (effective V) (Ioi 0)

/-- Zero potential has no positive tail. -/
theorem no_screened_zero (Z z : ℝ) : ¬ Screened Z z (fun _ => 0) := by
  intro h
  exact h.tail.not_ge (by simpa [effective] using (h.law 1 one_pos).1)

end Zitter.BoundElectron
