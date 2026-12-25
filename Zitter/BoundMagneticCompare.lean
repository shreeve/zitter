/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMagneticOrder

/-!
# Strict magnetic comparison and rigidity for two central potentials
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z w r B : ℝ} {a b : Orbital} {V W : ℝ → ℝ}

theorem Fits.vanish (f : Fits m z V a) : Tendsto V atTop (𝓝 0) := by
  have p : Tendsto (point z) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := -z)).div_atTop tendsto_id
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' p tendsto_const_nhds
    ((eventually_gt_atTop 0).mono fun _ hr => (f.bounds _ hr).1)
    ((eventually_gt_atTop 0).mono fun _ hr => (f.bounds _ hr).2)

theorem Fits.common_ratio (f : Fits m z V a) (g : Fits m w W b)
    (h : ∀ r, 0 < r → b.Q r * a.P r = b.P r * a.Q r) :
    a.E = b.E ∧ EqOn V W (Ioi 0) := by
  have d (r : ℝ) (hr : 0 < r) : W r - V r = b.E - a.E := by
    have p := g.radial.wronskian f.radial hr
    have i := p.congr_of_eventuallyEq (f₁ := fun _ => (0 : ℝ)) (by
      filter_upwards [lt_mem_nhds hr] with s hs using (sub_eq_zero.mpr (h s hs).symm).symm)
    have k := i.unique (hasDerivAt_const r (0 : ℝ))
    have n : 0 < b.P r * a.P r + b.Q r * a.Q r :=
      add_pos_of_pos_of_nonneg (mul_pos (g.pos _ hr) (f.pos _ hr))
        (mul_nonneg (g.lower _ hr).1 (f.lower _ hr).1)
    linarith only [(mul_eq_zero.mp k).resolve_right n.ne']
  have t := g.vanish.sub f.vanish
  rw [sub_zero] at t
  have e : b.E - a.E = 0 := tendsto_nhds_unique tendsto_const_nhds
    (t.congr' ((eventually_gt_atTop 0).mono fun r hr => d r hr))
  exact ⟨(sub_eq_zero.mp e).symm, fun r hr => (sub_eq_zero.mp ((d r hr).trans e)).symm⟩

/-- Pointwise order of the small-to-large ratio orders the full magnetic
reading. Equality leaves no freedom in either the level or the potential. -/
theorem Fits.ratio_magnetic (f : Fits m z V a) (g : Fits m w W b)
    (h : ∀ r, 0 < r → b.Q r * a.P r ≤ b.P r * a.Q r) :
    betaMean a.P a.Q ≤ betaMean b.P b.Q ∧
    (betaMean a.P a.Q = betaMean b.P b.Q → a.E = b.E ∧ EqOn V W (Ioi 0)) := by
  obtain ⟨i, t⟩ := f.magnetic_difference g h
  have p (r : ℝ) (hr : 0 < r) := mul_nonneg (f.cost_nonneg g hr (h r hr)).1
    (density_positive (f.pos r hr) a.Q).le
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ (f.radial.weight_pos f.regular f.localized)
    rw [← t]
    exact setIntegral_nonneg measurableSet_Ioi p
  intro e
  rw [e, sub_self, zero_mul] at t
  have y := zero_on_ray i p (fun _ hr => f.cost_cont g hr) t
  exact f.common_ratio g (fun r hr => (f.cost_nonneg g hr (h _ hr)).2
    ((mul_eq_zero.mp (y r hr)).resolve_right (density_positive (f.pos _ hr) _).ne'))

/-- A single crossing of the shifted potentials suffices. Neither spectrum
needs to be known beyond any energy ordering used to verify the crossing. -/
theorem Fits.compare_magnetic (f : Fits m z V a) (g : Fits m w W b)
    (h : ∀ s t, 0 < s → s ≤ t → a.E - b.E + W s - V s < 0 →
      a.E - b.E + W t - V t ≤ 0) (hB : B ≠ 0) :
    readout m B V a.P a.Q ≤ readout m B W b.P b.Q ∧
    (readout m B V a.P a.Q = readout m B W b.P b.Q → a.E = b.E ∧ EqOn V W (Ioi 0)) := by
  have u (r : ℝ) (hr : 0 < r) := g.radial.compare f.radial g.regular f.regular (fun r hr =>
    add_nonneg (mul_pos (g.pos r hr) (f.pos r hr)).le
      (mul_nonneg (g.lower r hr).1 (f.lower r hr).1)) h hr
  have j := f.ratio_magnetic g u
  rw [← f.radial.inferred_mean f.regular f.localized f.mass hB,
    ← g.radial.inferred_mean g.regular g.localized g.mass hB] at j
  exact ⟨by unfold inferred at j; linarith only [j.1], fun e => j.2 (congrArg inferred e)⟩

end Zitter.BoundElectron
