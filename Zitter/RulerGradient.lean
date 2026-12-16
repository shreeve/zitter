/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RulerIntegral

/-!
# Energy and slope of the smooth radial test

The two norms have distinct roles. The squared gradient integral
is the price of the Gauss test. A uniform bound on the Euclidean
gradient controls changes in the measured charge under transport.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Real

variable {k : ℝ}

theorem radialWeight_smooth (k : ℝ) : ContDiff ℝ 1 (radialWeight k) := by
  have d : ContDiff ℝ 1 (fun x => radius3 x ^ 2) := by
    simp only [radius3_sq]
    fun_prop
  exact (contDiff_const.add (contDiff_const.mul d)).inv
    (fun x => (show 1+k^2*radius3 x ^ 2 ≠ 0 by positivity))

theorem radialWeight_pd (k : ℝ) (x : Space) (i : Fin 3) :
    pd (radialWeight k) i x = -2*k^2*x i / (1+k^2 * radius3 x ^ 2)^2 := by
  let f (r : ℝ) := (1+k^2 * r)⁻¹
  let g (y : Space) := radius3 y ^ 2
  have d : Differentiable ℝ g := by
    unfold g
    simp only [radius3_sq]
    fun_prop
  have df : HasDerivAt f (-(k^2)/(1+k^2*g x)^2) (g x) := by
    have h := (((hasDerivAt_id' (g x)).const_mul (k^2)).const_add 1).inv
      (show 1+k^2*g x ≠ 0 by unfold g; positivity)
    simpa only [mul_one] using! h
  have p : pd g i x = 2*x i := radius3_sq_pd x i
  change pd (f ∘ g) i x = _
  unfold pd at p ⊢
  rw [(df.comp_hasFDerivAt x (d x).hasFDerivAt).fderiv, smul_apply, p, smul_eq_mul]
  unfold g
  ring

theorem radialWeight_gradient (k : ℝ) (x : Space) :
    ∑ i, pd (radialWeight k) i x ^ 2 =
      4*k^4 * radius3 x ^ 2 / (1+k^2 * radius3 x ^ 2)^4 := by
  simp only [radialWeight_pd, div_pow, mul_pow, ← Finset.sum_div,
    ← Finset.mul_sum, ← radius3_sq]
  ring

/-- The Euclidean slope bound, sharp at k |x| = 1/√3. -/
theorem radialWeight_slope_sharp (hk : 0 < k) (x : Space) :
    ∑ i, pd (radialWeight k) i x ^ 2 ≤ (3 * √3 * k / 8)^2 := by
  rw [radialWeight_gradient, div_pow, mul_pow, mul_pow, sq_sqrt (by norm_num)]
  have f (y : ℝ) (hy : 0 ≤ y) : 256 * y ≤ 27 * (1 + y)^4 := by
    linarith only [mul_nonneg (sq_nonneg (3*y-1)) (show 0 ≤ 3*y^2+14*y+27 by positivity)]
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left
    (f (k^2 * radius3 x ^ 2) (by positivity)) (sq_nonneg k)]

theorem slope_rational (hk : 0 < k) : 3 * √3 * k / 8 ≤ 2*k/3 := by
  have h : √3 ≤ 16/9 := sqrt_le_iff.mpr (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right h hk.le]

/-- A convenient rational upper bound on the sharp 3√3/8. -/
theorem radialWeight_slope (hk : 0 < k) (x : Space) :
    ∑ i, pd (radialWeight k) i x ^ 2 ≤ (2*k/3)^2 :=
  (radialWeight_slope_sharp hk x).trans (pow_le_pow_left₀ (by positivity) (slope_rational hk) _)

private theorem ruler_gradient_one :
    (∫ x, ∑ i, pd (radialWeight 1) i x ^ 2) = π^2/2 := by
  let u (r : ℝ) := 4*r^2 / (1+r^2)^4
  have g (x : Space) : ∑ i, pd (radialWeight 1) i x ^ 2 = u (radius3 x) := by
    simp [radialWeight_gradient, u]
  have e (r : ℝ) : r^2 * u r = 4 * (r^4 / (1+r^2)^4) := by unfold u; ring
  simp_rw [g, radial_integral, e]
  rw [integral_const_mul, ruler_radial_integral]
  ring

/-- The continuous integral of the squared gradient, including
integrability. No spherical symmetry of the charge is involved. -/
theorem radialWeight_energy (hk : 0 < k) :
    Integrable (fun x => ∑ i, pd (radialWeight k) i x ^ 2) ∧
      (∫ x, ∑ i, pd (radialWeight k) i x ^ 2) = π^2/(2*k) := by
  let g (x) := ∑ i, pd (radialWeight 1) i x ^ 2
  have e (x : Space) : ∑ i, pd (radialWeight k) i x ^ 2 = k^2 * g (k • x) := by
    have d : radius3 (k • x) ^ 2 = k^2 * radius3 x ^ 2 := by
      simp only [radius3_sq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    unfold g
    rw [radialWeight_gradient, radialWeight_gradient, d, one_pow, one_pow, mul_one, one_mul]
    ring
  have h : (∫ x, ∑ i, pd (radialWeight k) i x ^ 2) = π^2/(2*k) := by
    simp_rw [e]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume g k (hR := hk.le),
      Module.finrank_pi, Fintype.card_fin, smul_eq_mul, show (∫ y, g y) = _ from
        ruler_gradient_one]
    field_simp
  exact ⟨Integrable.of_integral_ne_zero (h.trans_ne (by positivity)), h⟩

end Zitter.SelfField
