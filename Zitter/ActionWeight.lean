/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TransportField

/-!
# A scale-dependent action estimate at |E| = m

The weight on (t,4t] is m divided by the root mean square of the
full covariant energy column. At fixed mean squared spatial action
it is independent of the time scale. At large action it decreases
as the inverse square root, with no lower cutoff imposed.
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
variable {t E : ℝ} {f : ℝ × Space → ℝ}

/-- Relative weight on (t,4t] for a nonnegative integrable squared
action density, t > 0 and m > 0. The physical application checks
integrability separately so that a missing integral cannot pass as zero. -/
def actionWeight (m : ℝ) (f : ℝ × Space → ℝ) (t : ℝ) : ℝ :=
  m / √(m^2 + (∫ z, f z ∂slabBetween t (4*t)) / (3*t))

theorem actionWeight_range (hm : 0 < m) (hf : ∀ z, 0 ≤ f z) (ht : 0 < t) :
    0 < actionWeight m f t ∧ actionWeight m f t ≤ 1 := by
  have i : 0 ≤ ∫ z, f z ∂slabBetween t (4*t) := integral_nonneg hf
  unfold actionWeight
  refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))

theorem actionWeight_sq (hm : 0 < m) (hf : ∀ z, 0 ≤ f z) (ht : 0 < t) :
    actionWeight m f t ^ 2 * (m^2*(4*t-t) + ∫ z, f z ∂slabBetween t (4*t)) =
      m^2*(4*t-t) := by
  have i : 0 ≤ ∫ z, f z ∂slabBetween t (4*t) := integral_nonneg hf
  rw [actionWeight, div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- Both the unit weight and a smaller weight occur for integrable
test densities. The second is 3m² per unit time on the unit cube. -/
theorem actionWeight_examples (hm : 0 < m) (ht : 0 < t) :
    actionWeight m 0 t = 1 ∧
    ∃ g : ℝ × Space → ℝ, (∀ z, 0 ≤ g z) ∧ Integrable g (slabBetween t (4*t)) ∧
      actionWeight m g t = 1/2 := by
  let B := Icc (0:Space) 1
  let g (z : ℝ × Space) := B.indicator (fun _ => 3*m^2) z.2
  have c : Integrable (B.indicator (fun _ => 3*m^2)) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const isCompact_Icc.measure_lt_top.ne
  have ig : Integrable g (slabBetween t (4*t)) :=
    c.comp_snd (μ := volume.restrict (Ioc t (4*t)))
  have e (s : ℝ) : (∫ x, g (s,x)) = 3*m^2 := by
    unfold g
    rw [integral_indicator_const _ measurableSet_Icc]
    simp [Measure.real, Real.volume_Icc_pi]
  have i : (∫ z, g z ∂slabBetween t (4*t)) = 3*t*(3*m^2) := by
    rw [integral_prod _ ig]
    simp only [e]
    rw [← intervalIntegral.integral_of_le (by linarith : t ≤ 4*t),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  refine ⟨by simp [actionWeight, Real.sqrt_sq hm.le, hm.ne'], g,
    fun z => indicator_nonneg (fun _ _ => by positivity) _, ig, ?_⟩
  rw [actionWeight, i, mul_div_cancel_left₀ _ (by positivity),
    show m^2 + 3*m^2 = (2*m)^2 by ring, Real.sqrt_sq (by positivity)]
  field_simp

private theorem interval_cost {R F H d w a : ℝ} (hm : 0 < m) (ht : 0 < t) (ha : 0 ≤ a)
    (hd : 0 ≤ d) (hw : 0 ≤ w) (e : w ^ 2 * (m ^ 2 * (4 * t - t) + H) = m ^ 2 * (4 * t - t))
    (lo : a * (4 * t - t) ≤ R * F) (hi : m * F ^ 2 ≤ 2 * d * (m ^ 2 * (4 * t - t) + H)) :
    √(3/2) * a * w ≤ d + m * (R^2 / (4*t)) := by
  have j : m*(4*t-t)*(3*a^2*w^2*t) ≤ m*(4*t-t)*(2*m*d*R^2) := by
    have s := pow_le_pow_left₀ (mul_nonneg ha (by linarith)) lo 2
    linear_combination m*w^2 * s + R^2*w^2 * hi + 2*d*R^2 * e
  have h := (mul_le_mul_iff_right₀ (by nlinarith : 0 < m*(4*t-t))).mp j
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  have v : 3/2 * a^2*w^2 ≤ 4*d*(m*(R^2/(4*t))) := by
    field_simp
    linarith only [h]
  linarith only [v, sq_nonneg (d-m*(R^2/(4*t)))]

private theorem factor (q : ℝ) : √(3/2) * (q^2 / (32*π*√3)) = q^2 / (32*π*√2) := by
  rw [Real.sqrt_div (by norm_num)]
  field_simp

/-- Each factor of four in elapsed time has a cost paid by the
increase of the trace gap and the squared transport radius divided
by time. The constant is q²/(32π√2), independent of the wave. -/
theorem weighted_step (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j))
    (hv : ∀ P : ℝ, 0 < P → Integrable (actionDensity q a ψ) (slab P))
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m) (sat : |E| = m) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ t : ℝ, 0 < t →
      q^2 / (32*π*√2) * actionWeight m (actionDensity q a ψ) t ≤
        (traceGap m E ψ (4*t) - traceGap m E ψ t) +
        m * ((A + C*travel ψ (4*t))^2 / (4*t)) := by
  obtain ⟨A, C, ha₁, hc, cost⟩ := transport_field eq src ha (hψ.of_le (by decide)) charge
  refine ⟨A, C, ha₁, hc, fun t ht => ?_⟩
  have le : t < 4*t := by linarith
  obtain ⟨i, hi⟩ := field_increment eq src ha hψ charge hd ht le.le
    (hv _ (ht.trans le)) energy hm sat
  have lo := cost ht.le le i
  have pos : ∀ z, 0 ≤ actionDensity q a ψ z := fun _ => density_nonneg _
  have d := sub_nonneg.mpr (traceGap_mono hψ.continuous charge hm sat ht le.le)
  rw [← factor]
  exact interval_cost hm ht (by positivity) d (actionWeight_range hm pos ht).1.le
    (actionWeight_sq hm pos ht) lo hi

end Zitter.SelfField
