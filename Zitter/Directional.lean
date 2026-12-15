/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.WeightedGordon
import Zitter.DilationTest

/-!
# Directional tests for the self-field

The z-compression and the azimuthal Gordon test both involve the same
weight n₃²/r in the double integral. The shape of the distribution is
otherwise unrestricted. The use of an azimuthal scalar k requires an
axially symmetric number density.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory CorrelationCircle
open scoped RealInnerProductSpace

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Column := Fin 4 → ℂ

/-- Unit separation, taken as zero on the diagonal. -/
def separation (z : Space) : Space := ‖z‖⁻¹ • z

theorem separation_bound (z : Space) : ‖separation z‖ ≤ 1 := by
  by_cases h : z = 0
  · simp [h, separation]
  rw [separation, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- The directional Coulomb kernel is the derivative of the reciprocal
distance under uniaxial compression. At coincident points the integrand
is identically zero under the convention of real division in Lean. -/
theorem squeeze_derivative (z : Space) :
    HasDerivAt (fun r : ℝ => (Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + (z 2 / r)^2))⁻¹)
      (‖z‖⁻¹ * (separation z 2)^2) 1 := by
  by_cases e : z = 0
  · simp [e, hasDerivAt_const]
  have h : 0 < ‖z‖ := norm_pos_iff.mpr e
  have h₀ : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = ‖z‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hz : (z 0 ^ 2 + z 1 ^ 2 + (z 2 / (1:ℝ))^2) ≠ 0 := by
    rw [div_one, h₀]
    positivity
  have k := ((((hasDerivAt_const (1:ℝ) (z 2)).div (hasDerivAt_id' 1) one_ne_zero).pow 2
    ).const_add (z 0 ^ 2 + z 1 ^ 2)).sqrt hz
  have h₁ := k.inv (by
    simpa only [Pi.pow_apply, Pi.div_apply, div_one, h₀, Real.sqrt_sq h.le] using h.ne')
  simp only [Pi.pow_apply, Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, div_one,
    one_pow, mul_one, zero_sub, h₀, Real.sqrt_sq h.le] at h₁
  convert h₁ using 1
  simp only [separation, PiLp.smul_apply, smul_eq_mul]
  field_simp

variable {X : Type*} [MeasurableSpace X]

/-- The mixed derivative test gives Kz = −g/2 times the integrated kernel
weighted by 1 − j·j'. Since the latter lies between zero and two, Kz ≥ −gZ. -/
theorem longitudinal_test (μ : Measure X) (k w : X → ℝ) {g Kz : ℝ} (hg : 0 ≤ g)
    (hk : Integrable k μ) (hw : Integrable (fun z => k z * w z) μ)
    (pos : ∀ᵐ z ∂μ, 0 ≤ k z) (cap : ∀ᵐ z ∂μ, w z ≤ 2)
    (virial : Kz = -(g * ∫ z, k z * w z ∂μ) / 2) :
    -g * (∫ z, k z ∂μ) ≤ Kz := by
  have h := integral_mono_ae hw (hk.mul_const 2) (by
    filter_upwards [pos, cap] with z p b
    exact mul_le_mul_of_nonneg_left b p)
  rw [integral_mul_const] at h
  linarith [mul_le_mul_of_nonneg_left h hg]

/-- For an azimuthal unit direction e the Hessian of distance in that
direction is (1 − (n·e)²)/r. Its average gives the scalar k off the axis. -/
theorem rotation_rate (μ : Measure X) (n : X → Space) (K : X → ℝ)
    {e : Space} (he : ‖e‖ = 1) (hn : ∀ x, ‖n x‖ ≤ 1)
    (pos : ∀ x, 0 ≤ K x) (hk : Integrable K μ)
    (hi : Integrable (fun x => K x * (1 - ⟪n x, e⟫ ^ 2)) μ) :
    0 ≤ (∫ x, K x * (1 - ⟪n x, e⟫ ^ 2) ∂μ) ∧
    (∫ x, K x * (1 - ⟪n x, e⟫ ^ 2) ∂μ) ≤ ∫ x, K x ∂μ := by
  constructor
  · refine integral_nonneg fun x => mul_nonneg (pos x) ?_
    have h := abs_real_inner_le_norm (n x) e
    rw [he, mul_one] at h
    nlinarith [sq_abs ⟪n x, e⟫, abs_nonneg ⟪n x, e⟫, hn x]
  · exact integral_mono hi hk fun x =>
      mul_le_of_le_one_right (pos x) (by linarith [sq_nonneg ⟪n x, e⟫])

/-- Average of the spin estimate at a fixed observation point. The
inputs are the Coulomb kernel K and the direction n toward that point.
Z(x) = ∫ K n₃² is retained with its sign. -/
theorem spin_average_bound (μ : Measure X) (n : X → Space) (K : X → ℝ)
    {u : Column} (hu : waveCurrent u 0 = 1) (hn : ∀ x, ‖n x‖ ≤ 1)
    (pos : ∀ x, 0 ≤ K x) (hk : Integrable K μ)
    (hz : Integrable (fun x => K x * (n x 2) ^ 2) μ)
    (hi : Integrable (fun x => K x * (betaSpin u 2 + n x 2 * ⟪n x, betaSpin u⟫)) μ) :
    (∫ x, K x * (betaSpin u 2 + n x 2 * ⟪n x, betaSpin u⟫) ∂μ) ≤
    -(∫ x, K x ∂μ) - (∫ x, K x * (n x 2)^2 ∂μ)/2 +
      4 * (∫ x, K x ∂μ) * (upperWeight u + downWeight u) := by
  have h := integral_mono hi ((hk.mul_const (-1 + 4*(upperWeight u + downWeight u))).sub
      (hz.mul_const (1/2))) (by
    intro x
    simp only [Pi.sub_apply]
    linarith [mul_le_mul_of_nonneg_left (weighted_spin hu (hn x)) (pos x)])
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hk.mul_const _) (hz.mul_const _), integral_mul_const,
    integral_mul_const] at h
  linarith

end Zitter.SelfField
