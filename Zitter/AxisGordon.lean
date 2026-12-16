/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Directional

/-!
# The integrated weighted Gordon bound at Jz = 1/2

The electric and magnetic potentials use the same Coulomb kernel. The
spin and orbital terms are bounded separately. The commutator has zero
expectation by the stationary equation and integration by parts.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory CorrelationCircle
open scoped RealInnerProductSpace

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Column := Fin 4 → ℂ

/-- Averaging |A| over the charge distribution costs at most the peak
electric potential times the rms flow speed. The bound 2P on this speed
is the coarse scalar-defect estimate in units m = 1. -/
theorem magnetic_average (μ : Measure Space) [IsProbabilityMeasure μ]
    (a j : Space → Space) {P : ℝ}
    (ha : Integrable (fun x => ‖a x‖) μ) (hj : Integrable (fun x => ‖j x‖) μ)
    (hs : Integrable (fun x => ‖j x‖ ^ 2) μ)
    (hv : (∫ x, ‖j x‖ ^ 2 ∂μ) ≤ 4 * P ^ 2)
    (hK : Integrable (fun z => ‖z.1 - z.2‖⁻¹ * ‖j z.2‖) (μ.prod μ))
    (peak : ∀ y, (∫ x, ‖x - y‖⁻¹ ∂μ) ≤ P)
    (magnetic : ∀ᵐ x ∂μ, a x = ∫ y, ‖x - y‖⁻¹ • j y ∂μ) :
    (∫ x, ‖a x‖ ∂μ) ≤ 2*P^2 := by
  have h := integral_mono_ae ha hK.integral_prod_left (by
    filter_upwards [magnetic] with x hx
    rw [hx]
    simpa [norm_smul] using norm_integral_le_integral_norm (μ := μ)
      (fun y => ‖x - y‖⁻¹ • j y))
  rw [← integral_prod _ hK, integral_prod_symm _ hK] at h
  have e := integral_mono hK.integral_prod_right (hj.const_mul P) (by
    intro y
    dsimp only
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (peak y) (norm_nonneg _))
  have s := integral_mono (hj.const_mul (4*P)) ((integrable_const (4*P^2)).add hs) (by
    intro x
    change 4*P*‖j x‖ ≤ 4*P^2 + ‖j x‖^2
    linarith [sq_nonneg (2*P - ‖j x‖)])
  simp only [Pi.add_apply] at s
  rw [integral_const_mul, integral_add (integrable_const _) hs, integral_const,
    probReal_univ, one_smul] at s
  rw [integral_const_mul] at e
  linarith

private theorem weighted_point {g P k φ Z : ℝ} {u : Column} {D : Fin 3 → Column}
    (a d x : Space) (hg : 0 ≤ g) (hk : 0 ≤ k) (rate : k ≤ P) (peak : φ ≤ P)
    (hu : waveCurrent u 0 = 1) (angular : orbitalZ x D = ![0, u 1, 0, u 3])
    (arm : |k * crossZ x a| ≤ ‖a‖)
    (spin : ⟪axialCurl k d x, betaSpin u⟫ ≤ -φ - Z / 2 +
      4 * φ * (upperWeight u + downWeight u)) :
    2*(k*crossZ x (current3 u)) + φ + Z/2 ≤
      (star u ⬝ᵥ weightedCommutator 1 g φ k a d x u D).re +
      4*P*upperWeight u + 6*P*downWeight u + 2*g*‖a‖ := by
  have h := current_square u
  rw [Q_apply, hu] at h
  have sv : |scalarDensity u| ≤ 1 := by
    nlinarith [sq_abs (scalarDensity u), abs_nonneg (scalarDensity u),
      sq_nonneg (waveCurrent u 1), sq_nonneg (waveCurrent u 2), sq_nonneg (waveCurrent u 3),
      sq_nonneg (2 * (star (u 0) * u 2 + star (u 1) * u 3).im)]
  have ma := mul_le_mul arm sv (abs_nonneg _) (norm_nonneg _)
  rw [← abs_mul, mul_one] at ma
  have h₁ : ‖u 1‖^2 - ‖u 3‖^2 ≤ downWeight u := by
    unfold downWeight
    linarith [sq_nonneg ‖u 3‖]
  have h₂ : 0 ≤ downWeight u := by unfold downWeight; positivity
  have h₃ : 0 ≤ upperWeight u := by unfold upperWeight; positivity
  linarith [weighted_gordon 1 g φ k a d x u D angular,
    mul_le_mul_of_nonneg_left (abs_le.mp ma).1 hg,
    mul_le_mul_of_nonneg_left h₁ hk, mul_le_mul_of_nonneg_right rate h₂,
    mul_le_mul_of_nonneg_right peak (add_nonneg h₃ h₂)]

private theorem scalar_estimate (μ : Measure Space)
    {m φ z c upper down a : Space → ℝ} {g P : ℝ} (hg : 0 ≤ g)
    (hD : Integrable m μ) (hφ : Integrable φ μ) (hz : Integrable z μ)
    (ha : Integrable a μ) (hU : Integrable upper μ) (hN : Integrable down μ)
    (hc : Integrable c μ) (comm : (∫ x, c x ∂μ) = 0) (mag : (∫ x, a x ∂μ) ≤ 2 * P ^ 2)
    (point : ∀ᵐ x ∂μ, 2 * m x + φ x + z x / 2 ≤
      c x + 4 * P * upper x + 6 * P * down x + 2 * g * a x) :
    2 * (∫ x, m x ∂μ) ≤ -(∫ x, φ x ∂μ) - (∫ x, z x ∂μ)/2 +
      4*P*(∫ x, upper x ∂μ) + 6*P*(∫ x, down x ∂μ) + 4*g*P^2 := by
  have h := integral_mono_ae (((hD.const_mul 2).add hφ).add (hz.div_const 2))
      (((hc.add (hU.const_mul (4*P))).add (hN.const_mul (6*P))).add (ha.const_mul (2*g))) point
  simp only [Pi.add_apply] at h
  erw [integral_add ((hD.const_mul 2).add hφ) (hz.div_const 2),
    integral_add (hD.const_mul 2) hφ, integral_const_mul, integral_div,
    integral_add ((hc.add (hU.const_mul (4*P))).add (hN.const_mul (6*P))) (ha.const_mul (2*g)),
    integral_add (hc.add (hU.const_mul (4*P))) (hN.const_mul (6*P)),
    integral_add hc (hU.const_mul (4*P)), comm, integral_const_mul,
    integral_const_mul, integral_const_mul] at h
  linarith [mul_le_mul_of_nonneg_left mag hg]

/-- Take the mean of the weighted identity. The weight bounds follow from
the Hessian and direction estimates, the spin bound from spin_average_bound,
the potential mean from magnetic_average. The commutator input is the
Hamiltonian symmetry test on β k Zψ. The moment correction is ∫ k (x × j)₃. -/
theorem gordon_estimate (μ : Measure Space) (u : Space → Column)
    (D : Space → Fin 3 → Column) (φ k z : Space → ℝ) (a d : Space → Space)
    {g P : ℝ} (hg : 0 ≤ g) (hu : ∀ᵐ x ∂μ, waveCurrent (u x) 0 = 1)
    (angular : ∀ᵐ x ∂μ, orbitalZ x (D x) = ![0, u x 1, 0, u x 3])
    (rate : ∀ᵐ x ∂μ, 0 ≤ k x ∧ k x ≤ P) (peak : ∀ x, φ x ≤ P)
    (arm : ∀ᵐ x ∂μ, |k x * crossZ x (a x)| ≤ ‖a x‖)
    (spin : ∀ᵐ x ∂μ, ⟪axialCurl (k x) (d x) x, betaSpin (u x)⟫ ≤
      -φ x - z x / 2 + 4 * φ x * (upperWeight (u x) + downWeight (u x)))
    (hD : Integrable (fun x => k x * crossZ x (current3 (u x))) μ)
    (hφ : Integrable φ μ) (hz : Integrable z μ) (ha : Integrable (fun x => ‖a x‖) μ)
    (hU : Integrable (fun x => upperWeight (u x)) μ)
    (hN : Integrable (fun x => downWeight (u x)) μ)
    (hc : Integrable (fun x => (star (u x) ⬝ᵥ
      weightedCommutator 1 g (φ x) (k x) (a x) (d x) x (u x) (D x)).re) μ)
    (comm : (∫ x, (star (u x) ⬝ᵥ
      weightedCommutator 1 g (φ x) (k x) (a x) (d x) x (u x) (D x)).re ∂μ) = 0)
    (mag : (∫ x, ‖a x‖ ∂μ) ≤ 2 * P ^ 2) :
    2 * (∫ x, k x * crossZ x (current3 (u x)) ∂μ) ≤
      -(∫ x, φ x ∂μ) - (∫ x, z x ∂μ)/2 + 4*P*(∫ x, upperWeight (u x) ∂μ) +
      6*P*(∫ x, downWeight (u x) ∂μ) + 4*g*P^2 := by
  refine scalar_estimate μ hg hD hφ hz ha hU hN hc comm mag ?_
  filter_upwards [hu, angular, rate, arm, spin] with x hx he hk hm hs
  exact weighted_point (a x) (d x) x hg hk.1 hk.2 (peak x) hx he hm hs

end Zitter.SelfField
