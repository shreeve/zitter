/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCentralDensity
import Zitter.BoundSnEnergy

/-!
# Testing a regular interior solution with a trial angle
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z R r : ℝ} {V U Y D : ℝ → ℝ} {a : Orbital}

/-- An angular subsolution need only be checked up to the boundary.
U extends the interior potential continuously beyond that boundary.
The factor r kills the endpoint without specifying a normalization. -/
theorem Fits.interior_trial (f : Fits m z V a) (hR : 0 < R) (c : Continuous U)
    (v : ∀ r, 0 < r → r ≤ R → V r = U r) (y : ∀ r, HasDerivAt Y (D r) r)
    (b : ∀ r, 0 < r → r ≤ R →
      2 * Y r / r + D r ≤ a.E - m - U r + (m + a.E - U r) * Y r ^ 2) :
    Y R ≤ a.Q R / a.P R := by
  let L := fun s => (m + a.E - U s) * Y s
  have k : Continuous L := (continuous_const.sub c).mul
    (continuous_iff_continuousAt.mpr (fun r => (y r).continuousAt))
  let H := fun x => exp (-(∫ r in (0 : ℝ)..x, L r))
  let F := fun x => H x * (x * (a.Q x - Y x * a.P x))
  have hj (x : ℝ) : HasDerivAt H (H x * -L x) x := by
    have t : HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, L r) (L x) x :=
      intervalIntegral.integral_hasDerivAt_right (k.intervalIntegrable _ _)
        k.stronglyMeasurable.stronglyMeasurableAtFilter k.continuousAt
    exact t.neg.exp
  have d (x : ℝ) (hx : 0 < x) : HasDerivAt F (deriv F x) x := by
    exact ((hj x).mul ((hasDerivAt_id' x).mul ((f.radial.lower x hx).sub
      ((y x).mul (f.radial.upper x hx))))).differentiableAt.hasDerivAt
  have h : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have i := (hj 0).continuousAt.continuousWithinAt (s := Ioi 0)
    have u := (y 0).continuousAt.continuousWithinAt (s := Ioi 0)
    have t := tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
    simpa only [mul_zero, sub_zero] using!
      i.tendsto.mul (t.mul (f.regular.leftQ.sub (u.tendsto.mul f.regular.leftP)))
  have j : 0 ≤ F R := by
    apply from_left hR h d
    intro x hx l
    have g := ((hj x).mul ((hasDerivAt_id' x).mul ((f.radial.lower x hx).sub
      ((y x).mul (f.radial.upper x hx))))).deriv
    change deriv F x = _ at g
    rw [g]
    simp only [L, v x hx l, Pi.mul_apply, Pi.sub_apply]
    have p : 0 < H x := Real.exp_pos _
    have i := mul_le_mul_of_nonneg_left (b x hx l) (mul_pos (mul_pos p hx) (f.pos _ hx)).le
    field_simp at i ⊢
    exact mul_nonneg p.le (by linarith only [i])
  rw [le_div_iff₀ (f.pos _ hR)]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right j (show 0 < H R from exp_pos _)) hR)

end Zitter.BoundElectron
