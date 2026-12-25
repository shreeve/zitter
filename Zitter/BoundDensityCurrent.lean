/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundDensityMinimum

/-!
# Recover the current from the probability density and one derivative
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {n V : ℝ → ℝ} {m z r B c : ℝ} {a : Orbital}

/-- Closed form for the ratio at an interior maximum. The density need
not be normalized. This formula is used on physical ground densities. -/
def ratioFromDensity (m : ℝ) (n : ℝ → ℝ) (r : ℝ) :=
  (2 * n r / r - deriv n r) /
    (2 * m * n r + √((2 * m * n r) ^ 2 + (2 * n r / r) ^ 2 - deriv n r ^ 2))

def speedFromDensity (m : ℝ) (n : ℝ → ℝ) (r : ℝ) :=
  let x := ratioFromDensity m n r
  2 * x / (1 + x ^ 2)

def scalarFromDensity (m : ℝ) (n : ℝ → ℝ) (r : ℝ) :=
  let x := ratioFromDensity m n r
  (1 - x ^ 2) / (1 + x ^ 2)

/-- Reconstruction of the dimensionless static magnetic ratio from the
scalar probability curve alone. -/
def gFromDensity (m : ℝ) (n : ℝ → ℝ) :=
  2 / 3 * (1 + 2 * ((∫ r in Ioi (0 : ℝ), scalarFromDensity m n r * n r) /
    ∫ r in Ioi (0 : ℝ), n r))

theorem Fits.reconstruct_ratio (f : Fits m z V a) (hc : 0 < c)
    (e : ∀ s, 0 < s → n s = c * density a.P a.Q s) (hr : 0 < r) :
    ratioFromDensity m n r = a.Q r / a.P r := by
  have i := ((f.radial.density_deriv hr).const_mul c).congr_of_eventuallyEq (f₁ := n)
    (by filter_upwards [lt_mem_nhds hr] with s hs using e _ hs)
  have l : 0 < balance a.P a.Q r := pos_of_mul_pos_right
    ((mul_pos f.energy (density_positive (f.pos r hr) a.Q)).trans_le (f.local_balance hr))
    f.mass.le
  have j : 0 < flow a.P a.Q r := mul_pos (mul_pos two_pos (f.pos _ hr)) (f.small_pos hr)
  have hm := f.mass
  let T := 2 * c * (m * balance a.P a.Q r + flow a.P a.Q r / r)
  have p : 0 < T := by unfold T; positivity
  have t : (2 * m * n r) ^ 2 + (2 * n r / r) ^ 2 - deriv n r ^ 2 = T ^ 2 := by
    rw [e _ hr, i.deriv]
    unfold T density balance flow
    ring
  have d := density_positive (f.pos _ hr) a.Q
  have := f.pos r hr
  rw [ratioFromDensity, t, Real.sqrt_sq p.le, e _ hr, i.deriv, div_eq_div_iff
    (by positivity) this.ne']
  unfold T density balance flow
  ring

theorem Fits.reconstruct_current (f : Fits m z V a) (hc : 0 < c)
    (e : ∀ s, 0 < s → n s = c * density a.P a.Q s) (hr : 0 < r) :
    speedFromDensity m n r = speed a.P a.Q r ∧
    scalarFromDensity m n r = fraction a.P a.Q r := by
  have := f.pos r hr
  have u := density_positive this a.Q
  simp only [speedFromDensity, scalarFromDensity, f.reconstruct_ratio hc e hr, speed, fraction]
  constructor <;> field_simp <;> unfold density
  · rfl
  · unfold balance
    ring

theorem Fits.reconstruct_g (f : Fits m z V a) (hc : 0 < c)
    (e : ∀ s, 0 < s → n s = c * density a.P a.Q s) (hB : B ≠ 0) :
    gFromDensity m n = readout m B V a.P a.Q := by
  have y := f.radial.inferred_mean f.regular f.localized f.mass hB
  have b : (∫ r in Ioi (0 : ℝ), scalarFromDensity m n r * n r) =
      c * ∫ r in Ioi (0 : ℝ), balance a.P a.Q r := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [(f.reconstruct_current hc e hr).2, e _ hr, mul_left_comm,
      fraction_scale (f.pos _ hr)]
  have w : (∫ r in Ioi (0 : ℝ), n r) = c * weight a.P a.Q := by
    rw [weight, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun r hr => e _ hr)
  rw [gFromDensity, b, w, mul_div_mul_left _ _ hc.ne', ← betaMean, ← y, inferred]
  ring

end Zitter.BoundElectron
