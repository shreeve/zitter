/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenInfrared

/-!
# Zero source for an angular max kernel with vacuum polarization

Take the radial equation as an input in one active species, with bare
vertex and unit wave function factor. In reference mass units the two
normalizations M(0) = 1 and M(1) = 1 are both admitted. A possible kink
at x = 1 permits a sharp threshold.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

/-- The normalized positive branch in the max prescription. T is log of
squared cutoff over squared reference mass, W = 3π/α and H = -x W'.
The weak infrared and saturated ultraviolet bounds are hypotheses.
No differentiability across the matching point is assumed for W or M. -/
structure RunningGap (T : ℝ) (W H M J : ℝ → ℝ) : Prop where
  duration : 0 ≤ T
  inverse : ContinuousOn W (Icc 0 (exp T))
  band : ∀ x ∈ Icc 0 (exp T), 1 ≤ W x
  weak : ∀ x ∈ Icc 0 1, 50 ≤ W x
  slope : ∀ x ∈ Ioo 0 (exp T), x ≠ 1 → HasDerivAt W (-H x / x) x
  screening : ∀ x ∈ Ioo 0 (exp T), H x ∈ Icc 0 1
  tail : ∀ x ∈ Ioo 1 (exp T), 1 - 6 / x ≤ H x
  mass : ContinuousOn M (Icc 0 (exp T))
  flux : ContinuousOn J (Icc 0 (exp T))
  positive : ∀ x ∈ Icc 0 (exp T), 0 < M x
  scale : 1 ≤ M 0 ∧ M 1 ≤ 1
  ir : J 0 = 0
  uv : screenSource W M J (exp T) = 0
  dm : ∀ x ∈ Ioo 0 (exp T), x ≠ 1 →
    HasDerivAt M (-screenWeight W H x * J x / x ^ 2) x
  dj : ∀ x ∈ Ioo 0 (exp T), HasDerivAt J (x * M x / (x + M x ^ 2)) x

variable {T : ℝ} {W H M J : ℝ → ℝ}

theorem RunningGap.flux_path (g : RunningGap T W H M J) :
    ∃ z f : ℝ → ℝ, ScreenPath T z (fun t => W (exp t)) (fun t => H (exp t)) f ∧
      z T = 1 ∧ W (exp 0) * z 0 ≤ 3 := by
  have hc : Icc 0 1 ⊆ Icc 0 (exp T) := Icc_subset_Icc_right (one_le_exp g.duration)
  have ho : Ioo 0 1 ⊆ Ioo 0 (exp T) := Ioo_subset_Ioo_right (one_le_exp g.duration)
  obtain ⟨hm, hj, he, _, hx⟩ := screen_ir (g.mass.mono hc) (g.flux.mono hc)
    (fun _ hx => g.dm _ (ho hx) hx.2.ne) (fun _ hx => g.dj _ (ho hx))
    (fun _ hx => g.positive _ (hc hx)) g.ir g.scale.1 g.weak (fun _ hx => g.screening _ (ho hx))
  have h1 : Icc 1 (exp T) ⊆ Icc 0 (exp T) := Icc_subset_Icc_left zero_le_one
  have h2 : Ioo 1 (exp T) ⊆ Ioo 0 (exp T) := Ioo_subset_Ioo_left zero_le_one
  obtain ⟨z, f, p, eq, h0⟩ := screen_kernel g.duration (g.inverse.mono h1) (g.mass.mono h1)
    (g.flux.mono h1) (fun _ hx => g.band _ (h1 hx))
    (fun _ hx => ⟨g.screening _ (h2 hx), g.tail _ hx⟩)
    (fun _ hx => g.slope _ (h2 hx) hx.1.ne') (fun _ hx => g.dm _ (h2 hx) hx.1.ne')
    (fun _ hx => g.dj _ (h2 hx)) (fun _ hx => g.positive _ (h1 hx))
    g.scale.2 hj.le he g.uv.ge
  refine ⟨z, f, p, eq.mpr g.uv, ?_⟩
  rw [exp_zero, h0, div_le_iff₀ (show 0 < M 1 by linarith)]
  linarith

theorem RunningGap.path (g : RunningGap T W H M J) :
    ∃ z f : ℝ → ℝ, ScreenPath T z (fun t => W (exp t)) (fun t => H (exp t)) f ∧ z T = 1 := by
  obtain ⟨z, f, p, h, _⟩ := g.flux_path
  exact ⟨z, f, p, h⟩

/-- Any such nonlinear kernel with a long hierarchy gives the same
nine-place ultraviolet effective coupling. -/
theorem RunningGap.endpoint (g : RunningGap T W H M J) (ht : 86 ≤ T) :
    W (exp T) ∈ Ioo 4.71348682572 4.713486828 ∧
    3 * π / W (exp T) ∈ Ioo 1.9995341675 1.9995341685 := by
  obtain ⟨_, _, p, h⟩ := g.path
  exact ⟨p.distance ht h, p.nine_places ht h⟩

/-- The endpoint cannot stay weak even on a short interval. -/
theorem running_gap_excluded (hw : 19.9 ≤ W (exp T)) : ¬ RunningGap T W H M J := by
  intro g
  obtain ⟨_, _, p, h⟩ := g.path
  exact not_screen_path g.duration h hw p

end Zitter.MassScale
