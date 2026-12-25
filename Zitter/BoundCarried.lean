/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMagneticCost

/-!
# An exact identity for the change in the mean Dirac scalar fraction
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z w r : ℝ} {a b : Orbital} {V W : ℝ → ℝ}

/-- The cumulative deviation for b transported by the density ratio a/b. -/
def carried (a b : Orbital) (r : ℝ) :=
  (accumulated b r / density b.P b.Q r) * density a.P a.Q r

theorem Fits.carried_end {l : Filter ℝ} (g : Fits m w W b)
    (p : Tendsto a.P l (𝓝 0)) (q : Tendsto a.Q l (𝓝 0)) (u : ∀ᶠ r in l, 0 < r) :
    Tendsto (carried a b) l (𝓝 0) := by
  have t : Tendsto (density a.P a.Q) l (𝓝 0) := by
    unfold density
    simpa using (p.pow 2).add (q.pow 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using t.const_mul (1 / (2 * b.E))) ?_ ?_
  · filter_upwards [u] with x hx
    exact mul_nonneg (div_nonneg (g.accumulated_nonneg hx)
      (density_positive (g.pos _ hx) _).le) (by unfold density; positivity)
  filter_upwards [u] with x hx
  unfold carried
  have v := density_positive (g.pos x hx) b.Q
  have e := g.energy
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ density a.P a.Q x by unfold density; positivity)
  rw [div_le_div_iff₀ v (by positivity), one_mul]
  linarith only [g.accumulated_control hx, (abs_le.mp (flow_abs b.P b.Q x)).2,
    mul_nonpos_of_nonpos_of_nonneg (g.bounds _ hx).2 (g.accumulated_nonneg hx),
    show flow b.P b.Q x = 2 * b.P x * b.Q x from rfl]

theorem Fits.log_density (f : Fits m z V a) (hr : 0 < r) :
    HasDerivAt (density a.P a.Q)
      ((2 * fraction a.P a.Q r / r - 2 * m * speed a.P a.Q r) * density a.P a.Q r) r := by
  rw [sub_mul, div_mul_eq_mul_div, mul_assoc 2 (fraction _ _ _), fraction_scale (f.pos _ hr),
    mul_assoc (2 * m), speed_scale (f.pos _ hr)]
  exact f.radial.density_deriv hr

theorem excess_eq (p : 0 < a.P r) :
    scalarExcess a r = (fraction a.P a.Q r - betaMean a.P a.Q) * density a.P a.Q r := by
  rw [scalarExcess, sub_mul, fraction_scale p]

theorem Fits.carried_deriv (f : Fits m z V a) (g : Fits m w W b) (hr : 0 < r) :
    HasDerivAt (fun t => carried a b t - accumulated a t)
      ((magneticCost m a b r - (betaMean b.P b.Q - betaMean a.P a.Q)) * density a.P a.Q r) r := by
  have p := density_positive (g.pos _ hr) b.Q
  refine ((((g.accumulated_deriv hr).fun_div (g.log_density hr) p.ne').mul
    (f.log_density hr)).sub (f.accumulated_deriv hr)).congr_deriv ?_
  rw [excess_eq (f.pos _ hr), excess_eq (g.pos _ hr)]
  unfold magneticCost
  field_simp
  ring

end Zitter.BoundElectron
