/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundUnique

/-!
# An exact finite difference in the electron mass
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

/-- The two radial bilinears for the identity and Dirac beta. -/
def mixed (a b : Orbital) (r : ℝ) := a.P r * b.P r + a.Q r * b.Q r

def scalar (a b : Orbital) (r : ℝ) := a.P r * b.P r - a.Q r * b.Q r

def secant (a b : Orbital) :=
  (∫ r in Ioi (0 : ℝ), scalar a b r) / (∫ r in Ioi (0 : ℝ), mixed a b r)

variable {m n z r : ℝ} {V : ℝ → ℝ} {a b : Orbital}

theorem secant_self (a : Orbital) : secant a a = betaMean a.P a.Q := by
  simp only [secant, scalar, mixed, betaMean, balance, density, weight, sq]

theorem Fits.mixed_cont (f : Fits m z V a) (g : Fits n z V b) (hr : 0 < r) :
    ContinuousAt (mixed a b) r ∧ ContinuousAt (scalar a b) r := by
  have p := (f.radial.upper r hr).continuousAt.mul (g.radial.upper r hr).continuousAt
  have q := (f.radial.lower r hr).continuousAt.mul (g.radial.lower r hr).continuousAt
  exact ⟨p.add q, p.sub q⟩

theorem Fits.mixed_bounds (f : Fits m z V a) (g : Fits n z V b) (hr : 0 < r) :
    0 < mixed a b r ∧ root z * mixed a b r ≤ scalar a b r ∧
      scalar a b r ≤ mixed a b r ∧ mixed a b r ≤ 2 * a.P r * b.P r := by
  have p := f.pos _ hr
  have q := g.pos _ hr
  have s := f.components r hr
  have t := g.components r hr
  have u := mul_nonneg s.1 t.1
  have l := mul_le_mul s.2.le t.2.le t.1 p.le
  unfold mixed scalar
  refine ⟨add_pos_of_pos_of_nonneg (mul_pos p q) u, ?_, by linarith, by linarith⟩
  have k := ratio_pos f.charge
  have y := mul_le_mul (f.lower _ hr).2 (g.lower _ hr).2 t.1 (mul_pos k p).le
  have d : (1 + root z) * (ratio z * a.P r * (ratio z * b.P r)) =
      (1 - root z) * a.P r * b.P r := by
    linear_combination a.P r * b.P r * ratio z * ratio_right z +
      a.P r * b.P r * ratio_left f.charge f.subcritical
  linarith only [d, mul_le_mul_of_nonneg_left y
    (by linarith [root_pos f.charge f.subcritical] : 0 ≤ 1 + root z)]

theorem Fits.mixed_int (f : Fits m z V a) (g : Fits n z V b) :
    IntegrableOn (mixed a b) (Ioi 0) ∧ IntegrableOn (scalar a b) (Ioi 0) := by
  have c : ContinuousOn (mixed a b) (Ioi 0) :=
    fun _ hr => (f.mixed_cont g hr).1.continuousWithinAt
  have d : ContinuousOn (scalar a b) (Ioi 0) :=
    fun _ hr => (f.mixed_cont g hr).2.continuousWithinAt
  have i : IntegrableOn (mixed a b) (Ioi 0) := by
    apply Integrable.mono' (f.localized.norm.integrable.add g.localized.norm.integrable)
      (c.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have h := f.mixed_bounds g hr
    rw [Real.norm_eq_abs, abs_of_pos h.1, Pi.add_apply, density, density]
    linarith only [h.2.2.2, sq_nonneg (a.P r - b.P r), sq_nonneg (a.Q r), sq_nonneg (b.Q r)]
  refine ⟨i, Integrable.mono' i (d.aestronglyMeasurable measurableSet_Ioi) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have h := f.mixed_bounds g hr
  rw [Real.norm_eq_abs, abs_of_pos ((mul_pos (root_pos f.charge f.subcritical) h.1).trans_le
    h.2.1)]
  exact h.2.2.1

theorem Fits.mixed_pos (f : Fits m z V a) (g : Fits n z V b) :
    0 < ∫ r in Ioi (0 : ℝ), mixed a b r := by
  apply (integral_pos_iff_support_of_nonneg_ae _ (f.mixed_int g).1).mpr
  · rw [Measure.restrict_apply' measurableSet_Ioi]
    apply Measure.measure_pos_of_mem_nhds volume (x := 1)
    exact inter_mem ((f.mixed_cont g one_pos).1.eventually_ne
      (f.mixed_bounds g one_pos).1.ne') (lt_mem_nhds one_pos)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using
      (f.mixed_bounds g hr).1.le

theorem Fits.mass_wronskian (f : Fits m z V a) (g : Fits n z V b) (hr : 0 < r) :
    HasDerivAt (fun s => a.P s * b.Q s - a.Q s * b.P s)
      ((b.E - a.E) * mixed a b r - (n - m) * scalar a b r) r := by
  refine (((f.radial.upper r hr).mul (g.radial.lower r hr)).sub
    ((f.radial.lower r hr).mul (g.radial.upper r hr))).congr_deriv ?_
  unfold mixed scalar
  ring

/-- Exact, including a lower bound on the secant slope independent of the nuclear shape. -/
theorem Fits.mass_secant (f : Fits m z V a) (g : Fits n z V b) :
    b.E - a.E = (n - m) * secant a b ∧ secant a b ∈ Icc (root z) 1 := by
  have i := f.mixed_int g
  have l := (f.regular.leftP.mul g.regular.leftQ).sub (f.regular.leftQ.mul g.regular.leftP)
  have u := (f.regular.rightP.mul g.regular.rightQ).sub (f.regular.rightQ.mul g.regular.rightP)
  have j := i.1.integrable.const_mul (b.E - a.E)
  have k := i.2.integrable.const_mul (n - m)
  have t := integrate_ray (by simpa using l) (by simpa using u)
    (fun _ hr => f.mass_wronskian g hr) (j.sub k)
  rw [integral_sub j k, integral_const_mul, integral_const_mul] at t
  have p := f.mixed_pos g
  unfold secant
  refine ⟨?_, (le_div_iff₀ p).mpr ?_, (div_le_one p).mpr ?_⟩
  · rw [← mul_div_assoc, eq_div_iff p.ne']
    exact sub_eq_zero.mp t
  · rw [← integral_const_mul]
    exact setIntegral_mono_on (i.1.integrable.const_mul _) i.2 measurableSet_Ioi
      (fun _ hr => (f.mixed_bounds g hr).2.1)
  · exact setIntegral_mono_on i.2 i.1 measurableSet_Ioi (fun _ hr => (f.mixed_bounds g hr).2.2.1)

end Zitter.BoundElectron
