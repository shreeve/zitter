/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RulerTransport

/-!
# One reading and one return

Any positive bare mass supplies an observable scale ratio |E|/m.
A detector reading at the initial time, together with a return of
the momentum density, forces a tradeoff between that ratio, elapsed
time, and the spatial action. No constraint during the intervening
motion is imposed on the location of the charge.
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
variable {E k : ℝ}

/-- The mean speed and the mean field cost are both limited by
the same factor √(1−(E/m)²). Only the momentum density must return. -/
theorem return_limits (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m) :
    let u := √(1 - (E/m)^2)
    Integrable (fieldDensity a) (slab P) ∧ 0 ≤ 1 - (E/m)^2 ∧
    travel ψ P ≤ P*u ∧
    (∫ z, fieldDensity a z ∂slab P) / P ≤
      u * √((∫ z, actionDensity q a ψ z ∂slab P) / P) := by
  have r : (∫ z, scalarDensity (profile ψ z) ∂slab P) / P = E/m := by
    have h := recurrent_energy eq src ha hψ hd hp ret
    rw [energy] at h
    rw [div_eq_div_iff hp.ne' hm.ne']
    unfold profile
    linarith only [h]
  obtain ⟨pos, s⟩ := speed_scalar hψ.continuous charge hp r
  obtain ⟨he, f⟩ := field_variance eq src ha hψ charge hd hp hv r energy
  rw [mul_div_cancel₀ _ hm.ne', sub_self, zero_sub, neg_sq] at f
  dsimp only
  refine ⟨he, pos, ?_, ?_⟩
  · rw [← sq_le_sq₀ (travel_nonneg ψ P) (by positivity), mul_pow, Real.sq_sqrt pos,
      sq P, mul_assoc]
    exact (travel_sq hψ.continuous charge hp).trans (mul_le_mul_of_nonneg_left s hp.le)
  rw [← Real.sqrt_mul pos]
  exact Real.le_sqrt_of_sq_le f

/-- A lower bound on the field and action from an initial reading.
The positive part accounts for all possible charge displacement. -/
theorem recurrent_ruler_gap (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m) (hk : 0 < k) :
    let u := √(1 - (E/m)^2)
    let b := max 0 (rulerReading ψ 0 k - 2*k/3 * (P*u))
    k*q^2/π^2 * b^2 ≤ u * √((∫ z, actionDensity q a ψ z ∂slab P) / P) := by
  obtain ⟨he, _, d, f⟩ := return_limits eq src ha hψ charge hd hp hv ret energy hm
  dsimp only
  rcases le_total (rulerReading ψ 0 k - 2*k/3 * (P*√(1 - (E/m)^2))) 0 with neg | pos
  · rw [max_eq_left neg, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  rw [max_eq_right pos]
  apply le_trans _ f
  have read := mul_le_mul_of_nonneg_left d (show 0 ≤ 2*k/3 by positivity)
  have j := ruler_cost eq src ha (hψ.of_le (by decide)) charge le_rfl hp hk pos (by
    linarith only [read]) he
  rw [sub_zero] at j
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hp, mul_comm _ (π^2)]
  exact j


/-- A numerical implication of the general bound. At least half
on the smooth detector of length 1/(2m), return by π/m, coupling
at least 1/138 and mean squared action at most m² together force
a deficit of over nine parts per million relative to m. -/
theorem half_reading_gap (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m)
    (clock : m * P ≤ π)
    (coupling : 1 / 138 ≤ q ^ 2 / (4 * π))
    (bound : (∫ z, actionDensity q a ψ z ∂slab P) ≤ m ^ 2 * P)
    (read : 1 / 2 ≤ rulerReading ψ 0 (2 * m)) :
    |E|/m < 1 - 9/1000000 := by
  let u := √(1 - (E/m)^2)
  let b := max 0 (rulerReading ψ 0 (2*m) - 2*(2*m)/3 * (P*u))
  have h := recurrent_ruler_gap eq src ha hψ charge hd hp hv ret energy hm
    (show 0 < 2*m by positivity)
  have cost : 2*m*q^2/π^2 * b^2 ≤ u*m :=
    h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr
      ⟨hm.le, (div_le_iff₀ hp).mpr bound⟩) (Real.sqrt_nonneg _))
  by_contra! high
  have sq := pow_le_pow_left₀ (by norm_num) high 2
  rw [div_pow, sq_abs, ← div_pow] at sq
  have small : u ≤ 425/100000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [sq]⟩
  have time := mul_le_mul (clock.trans Real.pi_lt_d2.le) small (Real.sqrt_nonneg _) (by norm_num)
  have big : 482/1000 ≤ b := le_trans (by linarith only [read, time])
    (le_max_right 0 (rulerReading ψ 0 (2*m) - 2*(2*m)/3 * (P*u)))
  have c : 8 * (q^2/(4*π)) * b^2 ≤ π*u := by
    field_simp at cost ⊢
    linarith only [cost]
  have lo := mul_le_mul (mul_le_mul_of_nonneg_left coupling (by norm_num : (0:ℝ) ≤ 8))
    (pow_le_pow_left₀ (by norm_num) big 2) (by positivity) (by positivity)
  have hi := mul_le_mul Real.pi_lt_d2.le small (Real.sqrt_nonneg _) (by norm_num)
  linarith only [lo.trans (c.trans hi)]


/-- The initial half-reading and return time can be given in external
units, independently of m. If the mean squared spatial action is at
most m² then these data force a lower bound on m² above E². -/
theorem ruler_mass_lower (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m)
    (hk : 0 < k) (read : 1 / 2 ≤ rulerReading ψ 0 k)
    (bound : (∫ z, actionDensity q a ψ z ∂slab P) ≤ m ^ 2 * P) :
    E^2 + (q^2 / (9*π^2*(1/k+4*P)))^2 ≤ m^2 := by
  obtain ⟨he, pos, d, f⟩ := return_limits eq src ha hψ charge hd hp hv ret energy hm
  let u := √(1 - (E/m)^2)
  have one : u ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [sq_nonneg (E/m)]⟩
  have le := d.trans ((mul_le_of_le_one_right hp.le one) : P*u ≤ P)
  have hi : (∫ z, fieldDensity a z ∂slab P) ≤ u*m*P := (div_le_iff₀ hp).mp
    (f.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr
      ⟨hm.le, (div_le_iff₀ hp).mpr bound⟩) (Real.sqrt_nonneg _)))
  have lo := expanding_ruler eq src ha (hψ.of_le (by decide)) charge hk read le_rfl hp he
  rw [sub_zero] at lo
  have p : 0 ≤ u := Real.sqrt_nonneg _
  have j := travel_nonneg ψ P
  have v : q^2/(9*π^2*(1/k+4*P)) ≤ u*m := by
    have c := lo.trans ((mul_le_mul_of_nonneg_left hi (by positivity)).trans
      (mul_le_mul_of_nonneg_right (show 1/k+4*travel ψ P ≤ 1/k+4*P by linarith) (by positivity)))
    rw [← div_div, div_le_iff₀ (by positivity)]
    apply (mul_le_mul_iff_left₀ hp).mp
    linarith only [c]
  have e := pow_le_pow_left₀ (by positivity) v 2
  unfold u at e
  rw [mul_pow, Real.sq_sqrt pos, div_pow E, sub_mul, div_mul_cancel₀ _ (by positivity)] at e
  linarith only [e]

end Zitter.SelfField
