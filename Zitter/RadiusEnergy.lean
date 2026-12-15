/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.MeanRadius

/-!
# The energy cost of confinement

At a specified mean radius, magnetic cancellation of the spatial
derivative requires real field energy. Even negative matter energy
has a limit, set by the time component of the kinetic momentum.
The second estimate uses only return of the momentum density.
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

private theorem matter_lower {s : ℝ} (ha : 0 ≤ A) (hs : 0 ≤ 1 - s ^ 2)
    (v : (E - m * s - F) ^ 2 ≤ (1 - s ^ 2) * A) :
    F ≤ E + √(m^2 + A) := by
  have upper : -(E - m*s - F) ≤ √(1-s^2) * √A := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [neg_sq, mul_pow, Real.sq_sqrt hs, Real.sq_sqrt ha]
    exact v
  have bound : -m*s + √(1-s^2) * √A ≤ √(m^2 + A) := by
    apply Real.le_sqrt_of_sq_le
    have e : (-m*s + √(1-s^2)*√A)^2 + (m*√(1-s^2) + s*√A)^2 =
        m^2 * (s^2 + √(1-s^2)^2) + √A^2 * (s^2 + √(1-s^2)^2) := by ring
    rw [Real.sq_sqrt hs, Real.sq_sqrt ha] at e
    linarith only [e, sq_nonneg (m*√(1-s^2) + s*√A)]
  linarith only [bound, upper]

/-- The matter energy can have either sign. Its negative part
cannot cancel more than the rms kinetic time momentum. -/
theorem field_energy_ceiling (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) :
    Integrable (fieldDensity a) (slab P) ∧
    ((∫ z, fieldDensity a z ∂slab P) / P) ≤
      E + √(m^2 + ((∫ z, actionDensity q a ψ z ∂slab P) / P)) := by
  let s := (∫ z, scalarDensity (profile ψ z) ∂slab P) / P
  obtain ⟨he, v⟩ := field_variance eq src ha hψ charge hd hp hv (s := s) rfl energy
  have p := (speed_scalar hψ.continuous charge hp (s := s) rfl).1
  exact ⟨he, matter_lower (div_nonneg (integral_nonneg fun _ => density_nonneg _) hp.le) p v⟩

/-- Energy against mean radius, on a finite interval of arbitrary length.
No return, frequency or action ceiling assumption. -/
theorem radius_energy (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E)
    (hr : 0 < R) {J : ℝ → ℝ} (ji : Integrable J (volume.restrict (Ioc 0 P)))
    (tube : ∀ᵐ t ∂volume.restrict (Ioc 0 P), ∃ y : Space,
      Integrable (fun x => radius3 (x - y) ^ 2 * waveCurrent (profile ψ (t, x)) 0) ∧
      √(∫ x, radius3 (x - y) ^ 2 * waveCurrent (profile ψ (t, x)) 0) ≤ J t)
    (budget : (∫ t in Ioc 0 P, J t) ≤ P * R) :
    3 / 2 ≤ R * (√(32/27) * √((∫ z, actionDensity q a ψ z ∂slab P) / P) +
      √(256/27)*q^2 * (E + √(m^2 + ((∫ z, actionDensity q a ψ z ∂slab P) / P)))) := by
  obtain ⟨he, f⟩ := field_energy_ceiling eq src ha hψ charge hd hp hv energy
  apply (mean_radius (ha.of_le (by decide)) hψ charge hp hv he hr ji tube budget).trans
  gcongr

/-- A returning wave must pay the localization cost in spatial
Dirac action even if the matter energy is negative. No upper bound
on the action or on the length of the interval is assumed. -/
theorem recurrent_radius (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m)
    (hr : 0 < R) {J : ℝ → ℝ} (ji : Integrable J (volume.restrict (Ioc 0 P)))
    (tube : ∀ᵐ t ∂volume.restrict (Ioc 0 P), ∃ y : Space,
      Integrable (fun x => radius3 (x - y) ^ 2 * waveCurrent (profile ψ (t, x)) 0) ∧
      √(∫ x, radius3 (x - y) ^ 2 * waveCurrent (profile ψ (t, x)) 0) ≤ J t)
    (budget : (∫ t in Ioc 0 P, J t) ≤ P * R) :
    3 / 2 ≤ R * ((√(32/27) + √(256/27)*q^2 * √(1 - (E/m)^2)) *
      √((∫ z, actionDensity q a ψ z ∂slab P) / P)) := by
  obtain ⟨he, _, _, f⟩ := return_limits eq src ha hψ charge hd hp hv ret energy hm
  apply (mean_radius (ha.of_le (by decide)) hψ charge hp hv he hr ji tube budget).trans
  rw [add_mul, mul_assoc (√(256/27)*q^2)]
  gcongr

end Zitter.SelfField
