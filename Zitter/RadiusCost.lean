/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ClockUncertainty

/-!
# Testing the radius 1/(2m)

At small coupling a sufficiently compact wave costs more spatial
action than a bound of m could cover. Even an rms kinetic time
momentum of 2m would force a total energy greater than m. A return
requires an rms time momentum strictly above 2.405m.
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
variable {E R A F : ℝ}

/-- The estimated radius and action are dimensionless in this
product. All rates and the time interval can be arbitrary. -/
theorem recurrent_size_cost (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m)
    (coupling : q ^ 2 / (4 * π) ≤ 1 / 137) (hr : 0 < R)
    {J : ℝ → ℝ} (ji : Integrable J (volume.restrict (Ioc 0 P)))
    (tube : ∀ᵐ t ∂volume.restrict (Ioc 0 P), ∃ y : Space,
      Integrable (fun x => radius3 (x - y) ^ 2 * waveCurrent (profile ψ (t, x)) 0) ∧
      √(∫ x, radius3 (x - y) ^ 2 * waveCurrent (profile ψ (t, x)) 0) ≤ J t)
    (budget : (∫ t in Ioc 0 P, J t) ≤ P * R) :
    11966 / 10000 < R^2 * ((∫ z, actionDensity q a ψ z ∂slab P) / P) := by
  have h := recurrent_radius eq src ha hψ charge hd hp hv ret energy hm hr ji tube budget
  obtain ⟨c, d⟩ := magnetic_constants coupling
  have e : √(1 - (E/m)^2) ≤ 1 := sqrt_le_iff.mpr
    ⟨zero_le_one, by linarith only [sq_nonneg (E/m)]⟩
  have j := add_le_add c (mul_le_mul d e (sqrt_nonneg _) (by norm_num))
  let S := ((∫ z, actionDensity q a ψ z ∂slab P) / P)
  have p : 0 ≤ S := div_nonneg (integral_nonneg fun _ => density_nonneg _) hp.le
  have v : 3/2 ≤ R * ((10887/10000 + 2825/10000 * 1) * √S) :=
    h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right j (sqrt_nonneg _)) hr.le)
  have b := pow_le_pow_left₀ (by norm_num) v 2
  rw [mul_pow, mul_pow, Real.sq_sqrt p] at b
  change 11966/10000 < R^2 * S
  linarith only [b]

/-- Time momentum needed for a return inside the proposed radius,
allowing transient expansion and arbitrary motion of the center.
There is no upper bound on the action or return time. -/
theorem recurrent_zitter_rate (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (ht : Integrable (fun z => waveCurrent (profile (kineticColumn q a ψ 0) z) 0) (slab P))
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m)
    (coupling : q ^ 2 / (4 * π) ≤ 1 / 137)
    {J : ℝ → ℝ} (ji : Integrable J (volume.restrict (Ioc 0 P)))
    (tube : ∀ᵐ t ∂volume.restrict (Ioc 0 P), ∃ y : Space,
      Integrable (fun x => radius3 (x - y) ^ 2 * waveCurrent (profile ψ (t, x)) 0) ∧
      √(∫ x, radius3 (x - y) ^ 2 * waveCurrent (profile ψ (t, x)) 0) ≤ J t)
    (budget : (∫ t in Ioc 0 P, J t) ≤ P / (2 * m)) :
    2405 / 1000 * m < √((∫ z, waveCurrent (profile (kineticColumn q a ψ 0) z) 0 ∂slab P) / P) := by
  have hv := time_to_action eq ha.continuous hψ charge hp ht
  have i := (kinetic_time_square eq ha.continuous hψ charge hp hv).2
  have h := recurrent_size_cost eq src ha hψ charge hd hp hv ret energy hm coupling
    (show 0 < 1/(2*m) by positivity) ji tube (by rwa [← mul_div_assoc, mul_one])
  rw [i, Real.lt_sqrt (by positivity)]
  field_simp at h ⊢
  linarith only [h, mul_pos (sq_pos_of_pos hm) hp]

private theorem cost_floor {v w : ℝ} (hm : 0 < m)
    (coupling : q ^ 2 / (4 * π) ≤ 1 / 137)
    (n : 0 ≤ E + √(m ^ 2 + A))
    (h : 3 / 2 ≤ 1 / (2 * m) * (√(32 / 27) * √A +
      √(256 / 27) * q ^ 2 * (E + √(m ^ 2 + A))))
    (hv : √A ≤ v * m) (hw : √(m ^ 2 + A) ≤ w * m) :
    3 * m ≤ 10887 / 10000 * (v * m) + 2825 / 10000 * (E + w * m) := by
  obtain ⟨c, d⟩ := magnetic_constants coupling
  have t := add_le_add (mul_le_mul c hv (sqrt_nonneg _) (by norm_num))
    (mul_le_mul d (add_le_add_right hw E) n (by norm_num))
  field_simp at h
  linarith only [t, h]

/-- Even without return, confinement with the stated spatial action
ceiling would cost over 5.35 times the input mass in total energy. -/
theorem compact_energy_floor (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m)
    (coupling : q ^ 2 / (4 * π) ≤ 1 / 137)
    (bound : (∫ z, actionDensity q a ψ z ∂slab P) ≤ m ^ 2 * P)
    {J : ℝ → ℝ} (ji : Integrable J (volume.restrict (Ioc 0 P)))
    (tube : ∀ᵐ t ∂volume.restrict (Ioc 0 P), ∃ y : Space,
      Integrable (fun x => radius3 (x - y) ^ 2 * waveCurrent (profile ψ (t, x)) 0) ∧
      √(∫ x, radius3 (x - y) ^ 2 * waveCurrent (profile ψ (t, x)) 0) ≤ J t)
    (budget : (∫ t in Ioc 0 P, J t) ≤ P / (2 * m)) :
    535 / 100 * m < E := by
  have h := radius_energy eq src ha hψ charge hd hp hv energy
    (show 0 < 1/(2*m) by positivity) ji tube (by rwa [← mul_div_assoc, mul_one])
  have p : 0 ≤ ((∫ z, fieldDensity a z ∂slab P) / P) :=
    div_nonneg (integral_nonneg fun _ => radiation_nonneg _ _) hp.le
  have n := p.trans (field_energy_ceiling eq src ha hψ charge hd hp hv energy).2
  have w := (div_le_iff₀ hp).mpr bound
  have l := cost_floor (v := 1) (w := 14143/10000) hm coupling n h
    (sqrt_le_iff.mpr ⟨by positivity, by simpa using w⟩)
    (sqrt_le_iff.mpr ⟨by positivity, by linarith only [w, sq_nonneg m]⟩)
  linarith only [l, hm]

/-- No return needed. A unit wave this small with rms kinetic
time momentum at most 2m would have total energy over 1.94m.
A frequency of 2m for a single observable does not imply the premise. -/
theorem compact_clock_floor (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (ht : Integrable (fun z => waveCurrent (profile (kineticColumn q a ψ 0) z) 0) (slab P))
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m)
    (coupling : q ^ 2 / (4 * π) ≤ 1 / 137)
    (bound :
      ((∫ z, waveCurrent (profile (kineticColumn q a ψ 0) z) 0 ∂slab P) / P) ≤ (2 * m) ^ 2)
    {J : ℝ → ℝ} (ji : Integrable J (volume.restrict (Ioc 0 P)))
    (tube : ∀ᵐ t ∂volume.restrict (Ioc 0 P), ∃ y : Space,
      Integrable (fun x => radius3 (x - y) ^ 2 * waveCurrent (profile ψ (t, x)) 0) ∧
      √(∫ x, radius3 (x - y) ^ 2 * waveCurrent (profile ψ (t, x)) 0) ≤ J t)
    (budget : (∫ t in Ioc 0 P, J t) ≤ P / (2 * m)) :
    194 / 100 * m < E := by
  have hv := time_to_action eq ha.continuous hψ charge hp ht
  rw [(kinetic_time_square eq ha.continuous hψ charge hp hv).2] at bound
  have h := radius_energy eq src ha hψ charge hd hp hv energy
    (show 0 < 1/(2*m) by positivity) ji tube (by rwa [← mul_div_assoc, mul_one])
  have p : 0 ≤ ((∫ z, fieldDensity a z ∂slab P) / P) :=
    div_nonneg (integral_nonneg fun _ => radiation_nonneg _ _) hp.le
  have n := p.trans (field_energy_ceiling eq src ha hψ charge hd hp hv energy).2
  have l := cost_floor (v := 17321/10000) (w := 2) hm coupling n h
    (sqrt_le_iff.mpr ⟨by positivity, by linarith only [bound, sq_nonneg m]⟩)
    (sqrt_le_iff.mpr ⟨by positivity, bound⟩)
  linarith only [l, hm]

end Zitter.SelfField
