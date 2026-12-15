/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PairTensor

/-!
# Engineering a circular trace from positive frequencies

Work in units ħ = c = 1. The shell label is s = pR. The scalar angular weight
a + b n_z² has azimuthal mean a + b(1-u²)/2 at fixed radial direction cosine u.
Here we check the individual modes, reduced angular integrals and inversion.
The sphere reduction and spatial Fourier estimates are given in the paper.
-/

noncomputable section
namespace Zitter.PositiveRing
open Real
open CorrelationCircle

/-- Positive shell column times E+m, in this project's spatial sign convention. -/
def mode (m E : ℝ) (p : Fin 3 → ℝ) : Fin 4 → ℂ :=
  ![↑E + ↑m, 0, -↑(p 2), -(↑(p 0) + Complex.I * ↑(p 1))]

/-- Every constituent plane wave solves the free matrix PDE. Positivity of E
is used to guarantee the upper entry is nonzero. -/
theorem shell_solution {m E : ℝ} (hm : 0 < m) (hE : 0 < E) (p : Fin 3 → ℝ)
    (h : E ^ 2 = m ^ 2 + ∑ i, p i ^ 2) :
    mode m E p 0 ≠ 0 ∧ DiracMatrix m 1 (columnWave (Fin.cons E (-p)) 1 (mode m E p)) := by
  constructor
  · change (E : ℂ) + m ≠ 0
    exact_mod_cast (add_pos hE hm).ne'
  rw [← standard_dirac_iff hm.ne', columnWave_iff _ _ _ _ one_ne_zero]
  rw [Fin.sum_univ_three] at h
  have e : (E : ℂ)^2 = (m : ℂ)^2 + ((p 0 : ℂ)^2 + (p 1 : ℂ)^2 + (p 2 : ℂ)^2) := by
    exact_mod_cast h
  funext i
  fin_cases i <;> simp [mode, freeHamiltonian, Fin.sum_univ_three, standardCoeffs,
    Complex.real_smul] <;> ring_nf
  simp only [Complex.I_sq]
  linear_combination e

/-- Two real shell averages. -/
def f (s : ℝ) : ℝ := sin s / s
def g (s : ℝ) : ℝ := (sin s - s * cos s) / s^3

/-- Reduced angular weight at a point of the equatorial ring. -/
def weight (a b u : ℝ) : ℝ := a + b * (1-u^2)/2

/-- Upper trace and radial first moment after azimuthal averaging and parity. -/
theorem angular {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    (∫ u in (0:ℝ)..1, weight a b u * cos (s*u)) = a*f s + b*g s ∧
    s * (∫ u in (0:ℝ)..1, u * weight a b u * sin (s*u)) =
      a*s^2*g s + b*(3*g s - f s) := by
  let F (u : ℝ) := weight a b u * sin (s*u) / s -
    b*u*cos (s*u)/s^2 + b*sin (s*u)/s^3
  let G (u : ℝ) := -u * weight a b u * cos (s*u)/s +
    (weight a b u - b*u^2)*sin (s*u)/s^2 - 3*b*u*cos (s*u)/s^3 + 3*b*sin (s*u)/s^4
  have w (u : ℝ) : HasDerivAt (weight a b) (-b*u) u := by
    unfold weight
    convert ((((hasDerivAt_id' u).pow 2).const_sub 1).const_mul b |>.div_const 2).const_add a
      using 1; ring
  have dF (u : ℝ) : HasDerivAt F (weight a b u * cos (s*u)) u := by
    have d := hasDerivAt_id' u
    have t := d.const_mul s
    convert ((((w u).mul t.sin).div_const s).sub
      (((d.const_mul b).mul t.cos).div_const (s^2))).add
      ((t.sin.const_mul b).div_const (s^3)) using 1
    field_simp
    ring
  have dG (u : ℝ) : HasDerivAt G (u * weight a b u * sin (s*u)) u := by
    have d := hasDerivAt_id' u
    have t := d.const_mul s
    convert (((((d.neg.mul (w u)).mul t.cos).div_const s).add
      ((((w u).sub ((d.pow 2).const_mul b)).mul t.sin).div_const (s^2))).sub
      (((d.const_mul (3*b)).mul t.cos).div_const (s^3))).add
      ((t.sin.const_mul (3*b)).div_const (s^4)) using 1
    simp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => dF u)
        (Continuous.intervalIntegrable (by unfold weight; fun_prop) _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => dG u)
        (Continuous.intervalIntegrable (by unfold weight; fun_prop) _ _)]
  simp only [F, G, f, g, weight, mul_zero, sin_zero, cos_zero]
  constructor <;> field_simp <;> ring

/-- Negative determinant of the two angular moment equations. -/
def det (s : ℝ) : ℝ := f s ^ 2 - 3*f s*g s + s^2*g s^2

/-- Uniform control on the inverse at high momentum. This avoids picking
individual zeros of a spherical Bessel function. -/
theorem det_bound {s : ℝ} (h : 2 ≤ s) : 1 ≤ 8*s^2*det s := by
  have hs : 0 < s := by linarith
  have t : 4 ≤ s^2 := by nlinarith
  have hc : cos s = f s - s^2*g s := by
    unfold f g
    field_simp
    ring
  have hsin : sin s = s*f s := by rw [f, mul_div_cancel₀ _ hs.ne']
  have iden := sin_sq_add_cos_sq s
  rw [hc, hsin] at iden
  have lower : f s^2 + s^2*g s^2 ≤ 4*det s := by
    unfold det
    nlinarith [sq_nonneg (f s - 2*g s), mul_nonneg (sub_nonneg.mpr t) (sq_nonneg (g s))]
  calc
    1 ≤ 2*s^2*(f s^2 + s^2*g s^2) := by
      nlinarith [sq_nonneg (f s + s^2*g s),
        mul_nonneg (show 0 ≤ s^2 - 2 by linarith) (sq_nonneg (f s))]
    _ ≤ 8*s^2*det s := by nlinarith [mul_le_mul_of_nonneg_left lower (sq_nonneg s)]

/-- Coefficients for unit upper trace and scaled radial first moment L.
For a ring of radius R, s = pR and L = (E+m)R. -/
def coeffA (s L : ℝ) := (f s + (L-3)*g s) / det s
def coeffB (s L : ℝ) := (s^2*g s - L*f s) / det s

/-- The two target values are attained simultaneously on every shell s ≥ 2. -/
theorem match_ring {s : ℝ} (h : 2 ≤ s) (L : ℝ) :
    let w := weight (coeffA s L) (coeffB s L)
    (∫ u in (0:ℝ)..1, w u * cos (s*u)) = 1 ∧
    s * (∫ u in (0:ℝ)..1, u * w u * sin (s*u)) = L := by
  dsimp only
  have hd : det s ≠ 0 := by
    intro hz
    have hl := det_bound h
    rw [hz, mul_zero] at hl
    linarith
  rw [(angular (by linarith : 0 < s) _ _).1, (angular (by linarith : 0 < s) _ _).2]
  unfold coeffA coeffB
  constructor <;> field_simp <;> unfold det <;> ring

/-- Keeping only the uniform angular component fails already at pR = π. -/
theorem uniform_misses (a : ℝ) :
    (∫ u in (0:ℝ)..1, weight a 0 u * cos (π*u)) ≠ 1 := by
  rw [(angular pi_pos _ _).1]
  simp [f]

end Zitter.PositiveRing
