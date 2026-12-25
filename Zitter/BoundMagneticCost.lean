/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMagneticControl

/-!
# Competing effects of the component ratio on a magnetic reading
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z w r : ℝ} {a b : Orbital} {V W : ℝ → ℝ}

theorem Fits.ordered_components (f : Fits m z V a) (g : Fits m w W b) (hr : 0 < r)
    (e : b.Q r * a.P r ≤ b.P r * a.Q r) :
    fraction a.P a.Q r ≤ fraction b.P b.Q r ∧ speed b.P b.Q r ≤ speed a.P a.Q r := by
  have da := density_positive (f.pos r hr) a.Q
  have db := density_positive (g.pos r hr) b.Q
  have h := pow_le_pow_left₀ (mul_nonneg (g.lower _ hr).1 (f.pos _ hr).le) e 2
  have y : fraction a.P a.Q r ≤ fraction b.P b.Q r := by
    rw [fraction, fraction, div_le_div_iff₀ da db]
    unfold balance density
    nlinarith only [h]
  have c : 0 ≤ fraction a.P a.Q r :=
    div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (f.lower _ hr).1
      (f.components _ hr).2.le 2)) da.le
  have v : 0 ≤ speed a.P a.Q r := div_nonneg
    (mul_nonneg (mul_nonneg zero_le_two (f.pos _ hr).le) (f.lower _ hr).1) da.le
  refine ⟨y, ?_⟩
  nlinarith only [v, pow_le_pow_left₀ c y 2, circle (f.pos _ hr) a.Q, circle (g.pos _ hr) b.Q]

/-- The local difference of scalar fractions less the change due to the
radial density ratio. These terms have opposite signs. -/
def magneticCost (m : ℝ) (a b : Orbital) (r : ℝ) :=
  let x := fraction b.P b.Q r - fraction a.P a.Q r
  let y := speed a.P a.Q r - speed b.P b.Q r
  x - 2 * (accumulated b r / density b.P b.Q r) * (x / r + m * y)

/-- The part surviving compensation is bounded below by a squared
distance on the unit circle of local current and scalar fraction. -/
theorem Fits.cost_bound (f : Fits m z V a) (g : Fits m w W b) (hr : 0 < r)
    (e : b.Q r * a.P r ≤ b.P r * a.Q r) :
    let x := fraction b.P b.Q r - fraction a.P a.Q r
    let y := speed a.P a.Q r - speed b.P b.Q r
    m * (x ^ 2 + y ^ 2) ≤ 2 * (b.E - W r) * magneticCost m a b r := by
  obtain ⟨i, j⟩ := f.ordered_components g hr e
  have hm := f.mass
  have nx := sub_nonneg.mpr i
  have ny := sub_nonneg.mpr j
  have t := mul_le_mul_of_nonneg_right (g.accumulated_bound hr)
    (add_nonneg (div_nonneg nx hr.le) (mul_nonneg hm.le ny))
  have u := mul_le_mul_of_nonneg_right (g.angular_control hr) nx
  simp only [magneticCost, div_eq_mul_inv] at t u ⊢
  linarith only [t, u, congrArg (· * m) (circle (f.pos _ hr) a.Q),
    congrArg (· * m) (circle (g.pos _ hr) b.Q)]

theorem Fits.cost_nonneg (f : Fits m z V a) (g : Fits m w W b) (hr : 0 < r)
    (e : b.Q r * a.P r ≤ b.P r * a.Q r) :
    0 ≤ magneticCost m a b r ∧ (magneticCost m a b r = 0 → b.Q r * a.P r = b.P r * a.Q r) := by
  have t := f.cost_bound g hr e
  have p := sub_pos.mpr ((g.bounds _ hr).2.trans_lt g.energy)
  have hm := f.mass
  refine ⟨nonneg_of_mul_nonneg_right (le_trans ?_ t) (mul_pos two_pos p), ?_⟩
  · positivity
  intro x
  rw [x, mul_zero] at t
  have y : fraction b.P b.Q r = fraction a.P a.Q r := by
    apply sub_eq_zero.mp
    nlinarith only [nonpos_of_mul_nonpos_right t hm,
      sq_nonneg (speed a.P a.Q r - speed b.P b.Q r)]
  rw [fraction, fraction, div_eq_div_iff (density_positive (g.pos _ hr) _).ne'
    (density_positive (f.pos _ hr) _).ne'] at y
  have h : (b.Q r * a.P r) ^ 2 = (b.P r * a.Q r) ^ 2 := by
    unfold balance density at y
    linarith only [y]
  exact (pow_left_inj₀ (mul_nonneg (g.lower _ hr).1 (f.pos _ hr).le)
    (mul_nonneg (g.pos _ hr).le (f.lower _ hr).1) (by decide : (2 : ℕ) ≠ 0)).mp h

end Zitter.BoundElectron
