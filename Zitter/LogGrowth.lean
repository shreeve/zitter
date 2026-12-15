/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ActionWeight

/-!
# Growth across disjoint time intervals

Work at the threshold |E| = m. The motion and field cost each use
only the increase on (t,4t]. At bounded mean squared spatial action
the trace gap grows at least logarithmically in elapsed time.
The weighted statement makes sense without a uniform bound.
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
variable {E L r : ℝ}

private theorem scale_accounting {J V D w : ℝ → ℝ} {A C c r : ℝ}
    (hm : 0 < m) (hr : 0 < r)
    (nn : ∀ t, 0 < t → 0 ≤ D t) (nv : ∀ t, 0 < t → 0 ≤ V t)
    (inc : ∀ t, 0 < t → (J (4 * t) - J t) ^ 2 ≤ (4 * t - t) * (V (4 * t) - V t))
    (kin : ∀ t, 0 < t → m * V t ≤ 2 * D t)
    (cost : ∀ t, 0 < t → c * w t ≤ D (4 * t) - D t + m * ((A + C * J (4 * t)) ^ 2 / (4 * t)))
    (n : ℕ) :
    c * ∑ i ∈ Finset.range n, w (4^i * r) ≤
      m * ((A+C*J r)^2 / r) + (1+6*C^2) * D (4^n * r) := by
  let Z (t : ℝ) := (A+C*J t)^2 / t
  let H (t : ℝ) := D t + 3*C^2 * (m * V t) - m * Z t
  have step (t : ℝ) (ht : 0 < t) : c * w t ≤ H (4*t) - H t := by
    have s := scale_step (x := A+C*J t) (c := C) ht (inc t ht)
    rw [show A+C*J t+C*(J (4*t)-J t) = A+C*J (4*t) by ring] at s
    unfold H Z
    linarith only [cost t ht, mul_le_mul_of_nonneg_left s hm.le]
  have total : c * ∑ i ∈ Finset.range n, w (4^i * r) ≤ H (4^n * r) - H r := by
    induction n with
    | zero => rw [Finset.sum_range_zero, mul_zero, pow_zero, one_mul, sub_self]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, pow_succ', mul_assoc]
      linarith only [ih, step (4^n*r) (by positivity)]
  have lo : -m * Z r ≤ H r := by
    have b := mul_nonneg (by positivity : 0 ≤ 3*C^2*m) (nv r hr)
    unfold H
    linarith only [nn r hr, b]
  have hi (t : ℝ) (ht : 0 < t) : H t ≤ (1+6*C^2)*D t := by
    have h : 0 ≤ m * Z t := by unfold Z; positivity
    unfold H
    linarith only [h, mul_le_mul_of_nonneg_left (kin t ht) (sq_nonneg C)]
  change _ ≤ m * Z r + _
  linarith only [total, lo, hi (4^n*r) (by positivity)]

/-- Add the field and transport inequalities on (4ᵏr,4ᵏ⁺¹r].
The coefficient of the weight sum is independent of the wave,
mass and initial time. No uniform action bound or moment is assumed. -/
theorem weighted_growth (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j))
    (hv : ∀ P : ℝ, 0 < P → Integrable (actionDensity q a ψ) (slab P))
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m) (sat : |E| = m) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ (r : ℝ), 0 < r → ∀ (n : ℕ) (P : ℝ), 4^n * r ≤ P →
    q^2 / (32*π*√2) * (∑ i ∈ Finset.range n,
      actionWeight m (actionDensity q a ψ) (4^i * r)) ≤
      m * ((A + C * travel ψ r)^2 / r) + (1 + 6*C^2) * traceGap m E ψ P := by
  obtain ⟨A, C, ha₁, hc, cost⟩ := weighted_step eq src ha hψ charge hd hv energy hm sat
  let V (t) := ∫ z, speedDensity (profile ψ z) ∂slab t
  have nv (t : ℝ) (_ : 0 < t) : 0 ≤ V t := integral_nonneg fun _ => (speed_range _).1
  have inc (t : ℝ) (ht : 0 < t) : (travel ψ (4*t) - travel ψ t)^2 ≤
      (4*t-t) * (V (4*t) - V t) :=
    travel_increment hψ.continuous charge ht (by linarith)
  have kin (t : ℝ) (ht : 0 < t) : m * V t ≤ 2 * traceGap m E ψ t :=
    speed_traceGap hψ.continuous charge ht hm sat
  refine ⟨A, C, ha₁, hc, fun s hs n P le => ?_⟩
  have j := scale_accounting hm hs (fun t _ => traceGap_nonneg m E ψ t) nv inc kin cost n
  exact j.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (traceGap_mono hψ.continuous charge hm sat (by positivity) le) (by positivity)) _)


/-- A prefix bound at the end of a block is enough for a strictly
positive lower bound on its weight. -/
theorem actionWeight_lower {f : ℝ × Space → ℝ} {t : ℝ} (hm : 0 < m)
    (hf : ∀ z, 0 ≤ f z) (ht : 0 < t) (hi : Integrable f (slab (4 * t)))
    (h : (∫ z, f z ∂slab (4 * t)) ≤ L * (4 * t)) :
    m / √(m^2 + 4*L/3) ≤ actionWeight m f t := by
  have b : 0 ≤ ∫ z, f z ∂slabBetween t (4*t) := integral_nonneg hf
  have e := (integral_mono_measure (between_le ht.le (4*t)) (Eventually.of_forall hf) hi).trans h
  apply div_le_div_of_nonneg_left hm.le (by positivity)
  apply Real.sqrt_le_sqrt
  apply add_le_add_right
  rw [div_le_iff₀ (by positivity)]
  linarith only [e]

/-- The gap is bounded below by an affine function of the number
of fourfold time increases. The slope is positive at any nonzero
charge and finite L. The start time can be chosen freely. -/
theorem traceGap_log_growth (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j))
    (action : ∀ P : ℝ, 0 < P → Integrable (actionDensity q a ψ) (slab P) ∧
      (∫ z, actionDensity q a ψ z ∂slab P) ≤ L * P)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m) (sat : |E| = m) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ (n : ℕ) (P : ℝ), 4^n * r ≤ P →
    q^2 / (32*π*√2) * ((n:ℝ) * (m / √(m^2 + 4*L/3))) ≤
      m * ((A + C * travel ψ r)^2 / r) + (1 + 6*C^2) * traceGap m E ψ P := by
  obtain ⟨A, C, ha₁, hc, h⟩ :=
    weighted_growth eq src ha hψ charge hd (fun p hp => (action p hp).1) energy hm sat
  refine ⟨A, C, ha₁, hc, fun r hr n P le => ?_⟩
  have w (i : ℕ) (_ : i ∈ Finset.range n) :
      m / √(m^2 + 4*L/3) ≤ actionWeight m (actionDensity q a ψ) (4^i*r) := by
    obtain ⟨hi, b⟩ := action (4*(4^i*r)) (by positivity)
    exact actionWeight_lower hm (fun _ => density_nonneg _) (by positivity) hi b
  have sum := Finset.sum_le_sum w
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  exact (mul_le_mul_of_nonneg_left sum (by positivity : 0 ≤ q^2 / (32*π*√2))).trans
    (h r hr n P le)


/-- Continuous elapsed time. Both the reference time r and the
observation time P are dimensional, so the logarithm is of P/r.
The positive slope can be taken independent of r. -/
theorem traceGap_log_lower (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j))
    (hl : 0 < L)
    (action : ∀ P : ℝ, 0 < P → Integrable (actionDensity q a ψ) (slab P) ∧
      (∫ z, actionDensity q a ψ z ∂slab P) ≤ L * P)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m) (sat : |E| = m) (hq : q ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → ∃ b : ℝ, 0 < b ∧
      ∀ P : ℝ, r ≤ P → c * log (P/r) ≤ b + traceGap m E ψ P := by
  obtain ⟨A, C, ha₁, hc, h⟩ := traceGap_log_growth eq src ha hψ charge hd action energy hm sat
  let k := q^2 / (32*π*√2) * (m / √(m^2 + 4*L/3))
  let B := 1+6*C^2
  have hk : 0 < k := by unfold k; positivity
  have hB : 0 < B := by unfold B; positivity
  have lg : 0 < log 4 := Real.log_pos (by norm_num)
  refine ⟨k/log 4/B, by positivity, fun s hs => ?_⟩
  let Z := m * ((A+C * travel ψ s)^2 / s)
  have nz : 0 ≤ Z := by unfold Z; positivity
  refine ⟨(k+Z)/B, by positivity, fun P hp => ?_⟩
  obtain ⟨n, lo, hi⟩ := exists_nat_pow_near ((le_div_iff₀ hs).mpr (show 1*s ≤ P by simpa using hp))
    (by norm_num : (1:ℝ) < 4)
  have ll := Real.log_le_log (div_pos (hs.trans_le hp) hs) hi.le
  rw [Real.log_pow, Nat.cast_succ] at ll
  have t : k * n ≤ Z + B * traceGap m E ψ P := by
    unfold k Z B
    rw [mul_assoc, mul_comm _ (n:ℝ)]
    exact h s hs n P ((le_div_iff₀ hs).mp lo)
  have z := mul_le_mul_of_nonneg_left ((div_le_iff₀ lg).mpr ll) hk.le
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div k (log 4), mul_div_assoc, div_le_iff₀ hB,
    add_mul, div_mul_cancel₀ _ hB.ne']
  linarith only [z, t]

end Zitter.SelfField
