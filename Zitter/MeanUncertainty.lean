/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.MeanTravel
import Zitter.RulerReturn

/-!
# Time-averaged uncertainty from a single initial measurement

A wave can spread during the interval. The continuity equation
limits by how much this can reduce the mean detector reading.
Use the actual field energy and action, with no lower bound on the
coupling, no assumption of a return and no spatial moment.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

open Real
variable {k u b : ℝ}

private theorem time_const (hp : 0 < P) (c : ℝ) : (∫ _ in Ioc 0 P, c) = P*c := by
  rw [← intervalIntegral.integral_of_le hp.le, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero]

theorem time_sqrt (hp : 0 < P) {f : ℝ → ℝ}
    (hf : Integrable f (volume.restrict (Ioc 0 P))) (hn : ∀ t, 0 ≤ f t) :
    Integrable (fun t => √(f t)) (volume.restrict (Ioc 0 P)) ∧
      (∫ t in Ioc 0 P, √(f t)) ≤ P * √((∫ t in Ioc 0 P, f t)/P) := by
  have i : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict (Ioc 0 P)) := integrable_const _
  have j : Integrable (fun t => √(f t)) (volume.restrict (Ioc 0 P)) := by
    apply (i.add hf).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable
      hf.aestronglyMeasurable)
    filter_upwards with t
    change ‖√(f t)‖ ≤ 1 + f t
    rw [Real.norm_of_nonneg (sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨by linarith [hn t], by nlinarith [hn t]⟩
  have e := integral_sq_of_pointwise i hf j (fun _ => zero_le_one) hn
    (fun t => by rw [Real.sq_sqrt (hn t), one_mul])
  have h := integral_nonneg (μ := volume.restrict (Ioc 0 P)) hn
  refine ⟨j, le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow, Real.sq_sqrt (div_nonneg h hp.le), sq P, mul_assoc,
    mul_div_cancel₀ _ hp.ne']
  rwa [time_const hp, mul_one] at e

theorem average_cost {A F J : ℝ → ℝ} {s c j d e : ℝ}
    (hp : 0 < P) (ic : 0 ≤ c) (id : 0 ≤ d)
    (ia : Integrable A (volume.restrict (Ioc 0 P))) (an : ∀ t, 0 ≤ A t)
    (fi : Integrable F (volume.restrict (Ioc 0 P))) (ji : Integrable J (volume.restrict (Ioc 0 P)))
    (bound : (∫ t in Ioc 0 P, J t) ≤ P * j)
    (cost : ∀ᵐ t ∂volume.restrict (Ioc 0 P),
      s + c * (j - J t) ≤ d * √(A t) + e * F t) :
    s ≤ d * √((∫ t in Ioc 0 P, A t)/P) + e * ((∫ t in Ioc 0 P, F t)/P) := by
  obtain ⟨is₁, w⟩ := time_sqrt hp ia an
  have constant (r : ℝ) : Integrable (fun _ => r) (volume.restrict (Ioc 0 P)) := integrable_const _
  have l : Integrable (fun t => j - J t) (volume.restrict (Ioc 0 P)) := (constant _).sub ji
  have h := integral_mono_ae ((constant s).add (l.const_mul c))
    ((is₁.const_mul d).add (fi.const_mul e)) cost
  simp only [Pi.add_apply] at h
  rw [integral_add (constant s) (l.const_mul c), integral_add (is₁.const_mul d) (fi.const_mul e),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_sub (constant j) ji,
    time_const hp, time_const hp] at h
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_add P, mul_left_comm P e, mul_div_cancel₀ _ hp.ne']
  linarith only [h, mul_le_mul_of_nonneg_left w id, mul_le_mul_of_nonneg_left bound ic]

private theorem tangent {w p j r : ℝ} (hk : 0 < k) (hb : 0 ≤ b)
    (read : b + 3 * √3 * k / 8 * r ≤ p) (step : |w - p| ≤ 3 * √3 * k / 8 * j) :
    k * (b+2*b^2) + (k*(1+4*b)*(3 * √3 * k / 8))*(r-j) ≤ k * (w + 2*w^2) := by
  have h : b + 3 * √3 * k / 8*(r-j) ≤ w := by linarith only [read, (abs_le.mp step).1]
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ k*(1+4*b)),
    mul_nonneg hk.le (sq_nonneg (w-b))]

/-- Initial charge, a speed budget and the mean squared spatial
action on any interval. Maxwell's source equation and recurrence
are not needed. b is a lower bound after accounting for motion. -/
theorem mean_uncertainty (eq : DiracMatrixA m 1 q a ψ)
    (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hp : 0 < P) (hv : Integrable (actionDensity q a ψ) (slab P))
    (he : Integrable (fieldDensity a) (slab P))
    (hk : 0 < k) (hu : 0 ≤ u) (hb : 0 ≤ b)
    (speed : (∫ z, speedDensity (profile ψ z) ∂slab P) ≤ P * u ^ 2)
    (read : b + 3 * k / 8 * (P * u) ≤ rulerReading ψ 0 k) :
    k * (b+2*b^2) ≤ √(32/27) * √((∫ z, actionDensity q a ψ z ∂slab P)/P) +
      √(256/27)*q^2 * ((∫ z, fieldDensity a z ∂slab P)/P) := by
  have ht := travel_budget hψ.continuous charge hp hu speed
  rw [show P^2*u/√3 = P*(P*u/√3) by ring] at ht
  rw [integral_prod _ hv, integral_prod _ he]
  refine average_cost hp (by positivity : 0 ≤ k*(1+4*b)*(3 * √3 * k / 8)) (sqrt_nonneg _)
    hv.integral_prod_left (fun _ => integral_nonneg fun _ => density_nonneg _)
    he.integral_prod_left (mean_travel hψ.continuous charge hp).1 ht ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hv.prod_right_ae, he.prod_right_ae]
    with t ht ht₁ ht₂
  have g := ruler_transport_sharp eq (hψ.of_le (by decide)) charge ht.1 ht.1.le le_rfl hk
  have r : b + 3 * √3 * k / 8 * (P * u / √3) ≤ rulerReading ψ 0 k := by
    rwa [show 3 * √3 * k / 8 * (P * u / √3) = 3 * k / 8 * (P * u) by field_simp]
  exact (tangent hk hb r g).trans (slice_uncertainty ha hψ (charge t) ht₁ ht₂ hk)

end Zitter.SelfField
