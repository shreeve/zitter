/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.KineticVariance

/-!
# Finite observation times and a quantitative gap for returning fields

Write E for the conserved signed energy, s for the mean scalar, A
for the mean squared spatial action and F for mean field energy.
The total charge is one. A compact spatial test in Gauss's law turns
the variance bound into a cost for any moving region holding charge.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle Real
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {s E L : ℝ}

/-- At absolute energy m, Δ is the accumulated defect in scalar density.
The absolute value makes the convention independent of the energy sign. -/
def traceGap (m E : ℝ) (ψ : Spinor) (P : ℝ) : ℝ :=
  |P * E - m * ∫ z, scalarDensity (profile ψ z) ∂slab P|

theorem traceGap_mean (hp : 0 < P)
    (sc : (∫ z, scalarDensity (profile ψ z) ∂slab P) / P = s) :
    traceGap m E ψ P / P = |E - m*s| := by
  rw [traceGap, (div_eq_iff hp.ne').mp sc, show P * E - m * (s * P) =
    (E - m*s) * P by ring, abs_mul, abs_of_pos hp, mul_div_cancel_right₀ _ hp.ne']

theorem speed_scalar (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P)
    (sc : (∫ z, scalarDensity (profile ψ z) ∂slab P) / P = s) :
    0 ≤ 1 - s^2 ∧ (∫ z, speedDensity (profile ψ z) ∂slab P) ≤ P * (1 - s^2) := by
  have e : P * s = 1 * ∫ z, scalarDensity (profile ψ z) ∂slab P := by
    rw [← sc, one_mul, mul_div_cancel₀ _ hp.ne']
  have h := slab_split hψ charge hp e
  have hr : 0 ≤ ∫ z, scalarRemainder 1 s (profile ψ z) ∂slab P :=
    integral_nonneg fun _ => remainder_nonneg _ _ _
  rw [one_pow, one_mul] at h
  have v : 0 ≤ ∫ z, speedDensity (profile ψ z) ∂slab P :=
    integral_nonneg fun _ => (speed_range _).1
  refine ⟨nonneg_of_mul_nonneg_right ?_ hp, ?_⟩ <;> linarith

private theorem gram_bound {m x y L z : ℝ} (hl : 0 < L) (ineq : y ^ 2 ≤ z * L) :
    m^2 * (x-y)^2 ≤ (m^2+L) * (x^2+m^2*z) := by
  apply (mul_le_mul_iff_right₀ hl).mp
  linear_combination sq_nonneg (L*x+m^2*y) + m^2*(L+m^2) * ineq

private theorem scalar_gap (sat : |E| = m) (s : ℝ) :
    (E - m*s)^2 + m^2*(1-s^2) ≤ 2*m*|E - m*s| := by
  have e : E^2 = m^2 := by rw [← sat, sq_abs]
  have w := le_abs_self (E * (E - m*s))
  rw [abs_mul, sat] at w
  linear_combination 2 * w - e

/-- The integrated squared speed is bounded by the accumulated
absolute trace error. A return is not assumed. -/
theorem speed_traceGap (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P)
    (hm : 0 < m) (sat : |E| = m) :
    m * (∫ z, speedDensity (profile ψ z) ∂slab P) ≤ 2 * traceGap m E ψ P := by
  let S := (∫ z, scalarDensity (profile ψ z) ∂slab P) / P
  have h := scalar_gap sat S
  rw [← traceGap_mean (ψ := ψ) hp rfl] at h
  have w := (speed_scalar hψ charge hp (s := S) rfl).2
  have v := mul_le_mul_of_nonneg_left w (sq_nonneg m)
  have k := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_left_comm P (2*m), mul_div_cancel₀ _ hp.ne'] at k
  apply (mul_le_mul_iff_right₀ hm).mp
  linarith only [v, k, mul_nonneg hp.le (sq_nonneg (E-m*S))]

/-- At full absolute energy m, mean field energy squared can be
bounded in terms of the trace error per unit time. L bounds the
mean squared spatial action on this particular slab. -/
theorem field_traceGap (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P)) (hl : 0 < L)
    (bound : (∫ z, actionDensity q a ψ z ∂slab P) ≤ L * P)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m) (sat : |E| = m) :
    Integrable (fieldDensity a) (slab P) ∧
    m * ((∫ z, fieldDensity a z ∂slab P) / P)^2 ≤
      2 * (m^2+L) * (traceGap m E ψ P / P) := by
  let S := (∫ z, scalarDensity (profile ψ z) ∂slab P) / P
  obtain ⟨hi, w⟩ := field_variance eq src ha hψ charge hd hp hv (s := S) rfl energy
  refine ⟨hi, ?_⟩
  have v := w.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mpr bound)
    (speed_scalar hψ.continuous charge hp rfl).1)
  have d := gram_bound (m := m) (x := E-m*S) hl v
  rw [sub_sub_cancel] at d
  rw [traceGap_mean (s := S) hp rfl]
  apply (mul_le_mul_iff_right₀ hm).mp
  linarith only [d, mul_le_mul_of_nonneg_left (scalar_gap sat S)
    (by positivity : 0 ≤ m^2+L)]

/-- A quantitative strict energy bound for a recurrent field at
any coupling. U is the fraction of normalized charge seen in S on
average and the right side uses the actual mean square spatial action. -/
theorem recurrent_charge_gap (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) {R U : ℝ} (hr : 0 < R)
    (y : ℝ → Space) (S : Set (ℝ × Space)) (hs : MeasurableSet S)
    (sub : ∀ z ∈ S, radius3 (z.2 - y z.1) ≤ R)
    (u : (∫ z in S, waveCurrent (profile ψ z) 0 ∂slab P) / P = U) :
    m^2 * q^4 * U^4 ≤ (8*π*R)^2 * (m^2-E^2) *
      ((∫ z, actionDensity q a ψ z ∂slab P) / P) := by
  let s := (∫ z, scalarDensity (profile ψ z) ∂slab P) / P
  have e : E = m*s := by
    have h := recurrent_energy eq src ha hψ hd hp ret
    rw [energy] at h
    rw [mul_comm] at h
    exact (eq_div_iff hp.ne').mpr h |>.trans (mul_div_assoc _ _ _)
  obtain ⟨hi, w⟩ := field_variance eq src ha hψ charge hd hp hv (s := s) rfl energy
  rw [e, sub_self, zero_sub, neg_sq] at w
  have j := moving_ball_charge src ha hψ.continuous charge hp hi hr y S hs sub
  rw [u] at j
  have a₁ := pow_le_pow_left₀ (by positivity) j 2
  rw [e]
  linear_combination m^2 * a₁ + m^2 * (8*π*R)^2 * w

/-- At full absolute energy, the fourth power of the charge fraction
in ANY moving region is controlled by its squared radius times the
mean trace error. D can depend on m, q and L, never on the observation
time, radius or path. -/
theorem charge_traceGap (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hl : 0 < L)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E)
    (hm : 0 < m) (hq : q ≠ 0) (sat : |E| = m) :
    ∃ D : ℝ, 0 < D ∧ ∀ {P R : ℝ}, 0 < P →
    Integrable (actionDensity q a ψ) (slab P) →
    (∫ z, actionDensity q a ψ z ∂slab P) ≤ L * P → 0 < R →
    ∀ (y : ℝ → Space) (S : Set (ℝ × Space)), MeasurableSet S →
    (∀ z ∈ S, ‖z.2 - y z.1‖ ≤ R) →
    ((∫ z in S, waveCurrent (profile ψ z) 0 ∂slab P) / P)^4 ≤
      D * R^2 * (traceGap m E ψ P / P) := by
  refine ⟨2*(8*π*√3)^2*(m^2+L)/(m*q^4), by positivity, ?_⟩
  intro P R hp hv bound hr y S hs sub
  obtain ⟨hi, w⟩ := field_traceGap eq src ha hψ charge hd hp hv hl bound energy hm sat
  have j := moving_charge_bound src ha hψ.continuous charge hp hi hr y S hs sub
  have h := pow_le_pow_left₀ (by positivity) j 2
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linear_combination m * h + (8*π*√3*R)^2 * w

end Zitter.SelfField
