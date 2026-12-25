/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPositionNoise

/-!
# A bound on the downward variation of the exact weight
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z r : ℝ} {V : ℝ → ℝ} {a : Orbital}

def countRadius (m : ℝ) (a : Orbital) (r : ℝ) :=
  speed a.P a.Q r + m * r * fraction a.P a.Q r

def countTurn (m : ℝ) (V : ℝ → ℝ) (a : Orbital) (r : ℝ) :=
  r * (a.E - V r) - countRadius m a r

theorem Fits.speed_positive (f : Fits m z V a) (hr : 0 < r) : 0 < speed a.P a.Q r :=
  div_pos (mul_pos (mul_pos two_pos (f.pos _ hr)) (f.small_pos hr))
    (density_positive (f.pos _ hr) _)

theorem Fits.turn_bounds (f : Fits m z V a) (hr : 0 < r) :
    root z ≤ fraction a.P a.Q r ∧ 0 ≤ countTurn m V a r ∧
      countTurn m V a r ≤ z - speed a.P a.Q r := by
  have d := density_positive (f.pos _ hr) a.Q
  have b : a.E ≤ m * fraction a.P a.Q r := by
    rw [fraction, ← mul_div_assoc, le_div_iff₀ d]
    exact f.local_balance hr
  have t := f.angular_control hr
  have v := (div_le_iff₀ hr).mp (f.bounds _ hr).1
  field_simp at t
  unfold countTurn countRadius
  exact ⟨(mul_le_mul_iff_right₀ f.mass).mp (f.floor.trans b),
    by linarith only [t], by linarith only [v, mul_le_mul_of_nonneg_left b hr.le]⟩

theorem Fits.radius_pos (f : Fits m z V a) (hr : 0 < r) : 0 < countRadius m a r :=
  add_pos (f.speed_positive hr) (mul_pos (mul_pos f.mass hr)
    ((root_pos f.charge f.subcritical).trans_le (f.turn_bounds hr).1))

theorem Fits.turn_derivatives (f : Fits m z V a) (hr : 0 < r) :
    let u := countTurn m V a r / r
    HasDerivAt (fun s => a.Q s / a.P s) ((1 + (a.Q r / a.P r) ^ 2) * u) r ∧
    HasDerivAt (speed a.P a.Q) (2 * fraction a.P a.Q r * u) r ∧
    HasDerivAt (fraction a.P a.Q) (-2 * speed a.P a.Q r * u) r := by
  have p := f.pos _ hr
  have d := density_positive p a.Q
  have j := f.radial.density_deriv hr
  have t := f.radial.upper r hr
  have v := f.radial.lower r hr
  refine ⟨(f.radial.ratio_deriv hr p).congr_deriv ?_,
    (((t.const_mul 2).mul v).div j d.ne').congr_deriv ?_,
    (((t.pow 2).sub (v.pow 2)).div j d.ne').congr_deriv ?_⟩
  all_goals
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub,
      pow_one, countTurn, countRadius, speed, fraction, flow, balance, density] at d ⊢
    field_simp
    ring

/-- Even for a charge atom there is a right derivative of the potential,
with nonnegative enclosed charge. -/
theorem Fits.potential_right (f : Fits m z V a) (hr : 0 < r) :
    ∃ v, HasDerivWithinAt V v (Ici r) r ∧ 0 ≤ v := by
  obtain ⟨x, _, t⟩ := f.scale_right hr
  have d := (t.div (hasDerivAt_id' r).hasDerivWithinAt hr.ne').const_sub (m + a.E)
  have u : V =ᶠ[𝓝[Ici r] r] (fun s => m + a.E - angularScale m a.E V s / s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [angularScale_eq, mul_div_cancel_right₀ _ (hr.trans_le hs).ne']
    ring
  have w := d.congr_of_eventuallyEq u (by
    rw [Pi.div_apply, angularScale_eq, mul_div_cancel_right₀ _ hr.ne']
    ring)
  refine ⟨_, w, ?_⟩
  rw [← w.derivWithin (uniqueDiffWithinAt_Ici r)]
  exact (f.source.potential.mono (Ici_subset_Ioi.mpr hr)).derivWithin_nonneg

end Zitter.BoundElectron
