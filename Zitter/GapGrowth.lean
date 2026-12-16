/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ConfinedCharge
import Zitter.TransportRadius

/-!
# A logarithmic obstruction at full absolute energy

If charge is retained, Gauss's law forces field energy. If charge
disperses, it must be transported. Combine both costs at times 4ⁿ.
Using increments of total travel on disjoint intervals prevents a
single early burst of motion from paying for arbitrarily many scales.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {E Q L : ℝ}

theorem traceGap_nonneg (m E : ℝ) (ψ : Spinor) (P : ℝ) : 0 ≤ traceGap m E ψ P :=
  abs_nonneg _

private theorem defect_pos (hm : 0 < m) (sat : |E| = m) (u : Col) :
    0 ≤ E^2 * waveCurrent u 0 - (E*m) * scalarDensity u := by
  apply sub_nonneg.mpr
  apply (le_abs_self _).trans
  rw [abs_mul, abs_mul, sat, abs_of_pos hm, show E^2 = m*m by rw [← sat, ← sq, sq_abs]]
  exact mul_le_mul_of_nonneg_left (scalar_le_density _) (by positivity)

/-- The trace gap at saturation is an integral of a nonnegative density. -/
theorem traceGap_integral (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hm : 0 < m) (sat : |E| = m) (hp : 0 < P) :
    m * traceGap m E ψ P = ∫ z, E^2 * waveCurrent (profile ψ z) 0 -
      (E*m) * scalarDensity (profile ψ z) ∂slab P := by
  let g (z) := E^2 * waveCurrent (profile ψ z) 0 - (E*m) * scalarDensity (profile ψ z)
  have k : 0 ≤ ∫ z, g z ∂slab P := integral_nonneg fun _ => defect_pos hm sat _
  have h : (∫ z, g z ∂slab P) =
      E * (P * E - m * ∫ z, scalarDensity (profile ψ z) ∂slab P) := by
    unfold g
    rw [integral_sub ((slab_charge hψ charge hp).1.const_mul _)
      ((scalar_integrable hψ charge hp).const_mul _), integral_const_mul,
      integral_const_mul, (slab_charge hψ charge hp).2]
    ring
  change _ = ∫ z, g z ∂slab P
  rw [← abs_of_nonneg k, h, abs_mul, sat, traceGap]

/-- At saturation the error has a fixed sign before taking its
absolute value. It accumulates monotonically even at negative energy. -/
theorem traceGap_mono (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hm : 0 < m) (sat : |E| = m) (hq : 0 < Q) (le : Q ≤ P) :
    traceGap m E ψ Q ≤ traceGap m E ψ P := by
  have hp := hq.trans_le le
  apply (mul_le_mul_iff_right₀ hm).mp
  rw [traceGap_integral hψ charge hm sat hq, traceGap_integral hψ charge hm sat hp]
  exact integral_mono_measure (slab_le le) (Eventually.of_forall fun _ => defect_pos hm sat _)
    (((slab_charge hψ charge hp).1.const_mul _).sub ((scalar_integrable hψ charge hp).const_mul _))

theorem scale_step {x y s t c : ℝ} (ht : 0 < t) (increment : y ^ 2 ≤ (4 * t - t) * s) :
    2 * ((x + c*y)^2 / (4*t)) ≤ x^2/t + 3*c^2*s := by
  field_simp
  linarith only [sq_nonneg (x-c*y), mul_le_mul_of_nonneg_left increment (sq_nonneg c)]

/-- Each factor of four in elapsed time costs one more unit on the
left. R²/t is the squared transport radius per time. -/
private theorem scale_sum {D A C : ℝ} {J V Δ : ℝ → ℝ} (hd : 0 < D)
    (hv : ∀ t, 0 < t → 0 ≤ V t) (hn : ∀ t, 0 ≤ Δ t)
    (mono : ∀ t, 0 < t → t ≤ P → Δ t ≤ Δ P)
    (inc : ∀ t, 0 < t → (J (4 * t) - J t) ^ 2 ≤ (4 * t - t) * (V (4 * t) - V t))
    (lower : ∀ t, 0 < t → 1 ≤ (A + C * J t) ^ 2 / t * (D * Δ t))
    (n : ℕ) (time : (4 : ℝ) ^ n ≤ P) :
    (n:ℝ) + 1 ≤ ((A + C * J 1)^2 + 3*C^2 * V (4^n)) * (D * Δ P) := by
  let W (t : ℝ) := (A + C * J t)^2/t
  have hdp : 0 ≤ D * Δ P := mul_nonneg hd.le (hn P)
  have w (t : ℝ) (ht : 0 < t) (le : t ≤ P) : 1 ≤ W t * (D * Δ P) :=
    (lower t ht).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mono t ht le) hd.le) (div_nonneg (sq_nonneg _) ht.le))
  have h (k : ℕ) (hk : (4:ℝ)^k ≤ P) :
      (k:ℝ) + W (4^k) * (D * Δ P) ≤ ((A+C * J 1)^2 + 3*C^2 * V (4^k)) * (D * Δ P) := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_add, pow_zero, W, div_one]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (hv 1 one_pos))) hdp
    | succ k ih =>
      let t : ℝ := 4^k
      have ht : 0 < t := by unfold t; positivity
      rw [pow_succ'] at hk
      rw [pow_succ', Nat.cast_succ]
      have le : t ≤ P := (show t ≤ 4*t by linarith).trans hk
      have step : 2*W (4*t) ≤ W t + 3*C^2 * (V (4*t) - V t) := by
        have v := scale_step (x := A + C*J t) (c := C) ht (inc t ht)
        rw [show A+C*J t+C*(J (4*t)-J t) = A+C*J (4*t) by ring] at v
        exact v
      have a := mul_le_mul_of_nonneg_right step hdp
      change (k:ℝ) + 1 + W (4*t) * (D * Δ P) ≤
        ((A + C*J 1)^2 + 3*C^2 * V (4*t)) * (D * Δ P)
      linarith only [a, w (4*t) (by positivity) hk, ih le]
  exact (add_le_add_right (w _ (by positivity) time) _).trans (h n time)

/-- Lower bound on the cost at a single scale. A cube large enough
to retain half the charge has to pay the field-energy cost. -/
private theorem one_scale (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j))
    (hl : 0 < L)
    (action : ∀ P : ℝ, 0 < P → Integrable (actionDensity q a ψ) (slab P) ∧
      (∫ z, actionDensity q a ψ z ∂slab P) ≤ L * P)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E)
    (hm : 0 < m) (hq : q ≠ 0) (sat : |E| = m) :
    ∃ A C D : ℝ, 0 < A ∧ 0 < C ∧ 0 < D ∧ ∀ P : ℝ, 0 < P →
      1 ≤ (A + C * travel ψ P)^2 / P * (D * traceGap m E ψ P) := by
  obtain ⟨A, C, ha₁, hc, half⟩ := transport_radius eq (hψ.of_le (by decide)) charge
  obtain ⟨D, hd₁, cost⟩ := charge_traceGap eq src ha hψ charge hd hl energy hm hq sat
  refine ⟨A, C, 16*D, ha₁, hc, by positivity, ?_⟩
  intro P hp
  obtain ⟨hv, bound⟩ := action P hp
  let R := A + C * travel ψ P
  have hr : 0 < R := add_pos_of_pos_of_nonneg ha₁ (mul_nonneg hc.le (travel_nonneg _ _))
  let S := {z : ℝ × Space | ‖z.2‖ ≤ R}
  have ms : MeasurableSet S := measurableSet_le measurable_snd.norm measurable_const
  have sub (z : ℝ × Space) (h : z ∈ S) : ‖z.2 - 0‖ ≤ R := by rw [sub_zero]; exact h
  have w := (pow_le_pow_left₀ (by norm_num) (half P hp) 4).trans
    (cost hp hv bound hr (fun _ => 0) S ms sub)
  change 1 ≤ R^2 / P * _
  convert (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 16)) using 1
  · norm_num
  · ring

/-- At |E| = m the accumulated defect Δ must grow at least on the
scale of the square root of log P. No return, stress tightness or
spatial moment assumption. The action bound is uniform in time. -/
theorem traceGap_growth (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j))
    (hl : 0 < L)
    (action : ∀ P : ℝ, 0 < P → Integrable (actionDensity q a ψ) (slab P) ∧
      (∫ z, actionDensity q a ψ z ∂slab P) ≤ L * P)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E)
    (hm : 0 < m) (hq : q ≠ 0) (sat : |E| = m) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ (n : ℕ) (P : ℝ), (4:ℝ)^n ≤ P →
      (n:ℝ) + 1 ≤ a * traceGap m E ψ P + b * (traceGap m E ψ P)^2 := by
  obtain ⟨A, C, D, ha₁, hc, hd₁, cost⟩ :=
    one_scale eq src ha hψ charge hd hl action energy hm hq sat
  let J := travel ψ
  let V (t) := ∫ z, speedDensity (profile ψ z) ∂slab t
  let Δ := traceGap m E ψ
  have j : 0 ≤ J 1 := travel_nonneg _ _
  refine ⟨(A+C*J 1)^2*D, 6*C^2*D/m, by positivity, by positivity, ?_⟩
  intro n P time
  have mono (t : ℝ) (ht : 0 < t) (le : t ≤ P) : Δ t ≤ Δ P :=
    traceGap_mono hψ.continuous charge hm sat ht le
  have inc (t : ℝ) (ht : 0 < t) : (J (4*t) - J t)^2 ≤ (4*t-t) * (V (4*t) - V t) :=
    travel_increment hψ.continuous charge ht (by linarith)
  have pos (t : ℝ) (_ : 0 < t) : 0 ≤ V t := integral_nonneg fun _ => (speed_range _).1
  have w := scale_sum hd₁ pos (traceGap_nonneg m E ψ) mono inc cost n time
  have v : m * V (4^n) ≤ 2 * Δ P := (speed_traceGap hψ.continuous charge
    (by positivity : (0:ℝ) < 4^n) hm sat).trans
    (mul_le_mul_of_nonneg_left (mono _ (by positivity) time) (by norm_num))
  have u := mul_le_mul_of_nonneg_left v
    (by have := traceGap_nonneg m E ψ P; unfold Δ; positivity : 0 ≤ 3*C^2*Δ P)
  apply w.trans
  change ((A+C*J 1)^2 + 3*C^2*V (4^n)) * (D*Δ P) ≤
    (A+C*J 1)^2*D*Δ P + 6*C^2*D/m*(Δ P)^2
  field_simp
  linarith only [u]

/-- The integrated trace defect tends to infinity even when its
time average tends to zero. -/
theorem traceGap_unbounded (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j))
    (hl : 0 < L)
    (action : ∀ P : ℝ, 0 < P → Integrable (actionDensity q a ψ) (slab P) ∧
      (∫ z, actionDensity q a ψ z ∂slab P) ≤ L * P)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E)
    (hm : 0 < m) (hq : q ≠ 0) (sat : |E| = m) :
    Tendsto (traceGap m E ψ) atTop atTop := by
  obtain ⟨a, b, ha₁, hb, h⟩ := traceGap_growth eq src ha hψ charge hd hl action energy hm hq sat
  apply tendsto_atTop.2
  intro Y
  obtain ⟨n, hn⟩ := exists_nat_gt (a*Y + b*Y^2)
  filter_upwards [eventually_ge_atTop ((4:ℝ)^n)] with P hp
  by_contra! bad
  have w := h n P hp
  have d := pow_le_pow_left₀ (traceGap_nonneg m E ψ P) bad.le 2
  linarith only [hn, w, mul_le_mul_of_nonneg_left bad.le ha₁.le,
    mul_le_mul_of_nonneg_left d hb.le]

end Zitter.SelfField
