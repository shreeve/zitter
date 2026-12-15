/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TimeMomentum

/-!
# Bounds using the rms time momentum

The rms kinetic time momentum can be supplied directly, in place
of an assumption on spatial derivatives. Eliminate the mass from
one test of recurrence. Use the rate itself, without identifying
it with the frequency of an observable oscillation.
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
variable {E Ω R A F : ℝ}

/-- Explicit upper bounds on the two coefficients at small coupling.
The condition is one-sided and includes the free case. -/
theorem magnetic_constants (coupling : q ^ 2 / (4 * π) ≤ 1 / 137) :
    √(32/27) ≤ 10887 / 10000 ∧ √(256/27) * q^2 ≤ 2825 / 10000 := by
  have c := (div_le_iff₀ (by positivity)).mp coupling
  have a : √(256/27) ≤ 30793/10000 := sqrt_le_iff.mpr (by norm_num)
  refine ⟨sqrt_le_iff.mpr (by norm_num), ?_⟩
  linarith only [c, Real.pi_lt_d4, mul_le_mul_of_nonneg_right a (sq_nonneg q)]

private theorem two_lengths (hm : 0 < m) (ho : 0 ≤ Ω) (ha : 0 ≤ A)
    (h : Ω ^ 2 = m ^ 2 + A) (pos : 0 ≤ 1 - (E / m) ^ 2)
    (f : F ≤ √(1 - (E / m) ^ 2) * √A) :
    |E| ≤ m ∧ F ≤ Ω - |E| := by
  have e : (|E| / m)^2 = (E/m)^2 := by rw [div_pow, sq_abs, ← div_pow]
  have av : |E| ≤ m := by
    apply (div_le_one hm).mp
    exact le_of_sq_le_sq (by rw [e]; linarith only [pos]) one_pos.le
  refine ⟨av, ?_⟩
  rw [le_sub_iff_add_le]
  apply (add_le_add_left f _).trans
  apply le_of_sq_le_sq _ ho
  let u := √(1 - (E / m) ^ 2)
  have eq : (u * √A + m*(|E|/m))^2 + (m*u - |E|/m*√A)^2 =
      (m^2 + √A^2) * (u^2 + (|E|/m)^2) := by ring
  have eu : u^2 = 1 - (E / m) ^ 2 := Real.sq_sqrt pos
  rw [eu, e, sub_add_cancel, mul_one, Real.sq_sqrt ha, mul_div_cancel₀ _ hm.ne'] at eq
  change (u * √A + |E|)^2 ≤ Ω^2
  linarith only [eq, h, sq_nonneg (m*u - |E|/m*√A)]

/-- A bound entirely in terms of the total energy, field energy
and rms kinetic time momentum. No action budget is assumed. -/
theorem recurrent_time_budget (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (ht : Integrable (fun z => waveCurrent (profile (kineticColumn q a ψ 0) z) 0) (slab P))
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m)
    (ho : 0 ≤ Ω)
    (rate : ((∫ z, waveCurrent (profile (kineticColumn q a ψ 0) z) 0 ∂slab P) / P) = Ω ^ 2) :
    |E| ≤ m ∧ Integrable (fieldDensity a) (slab P) ∧
      ((∫ z, fieldDensity a z ∂slab P) / P) ≤ Ω - |E| := by
  have hv := time_to_action eq ha.continuous hψ charge hp ht
  have h := rate.symm.trans (kinetic_time_square eq ha.continuous hψ charge hp hv).2
  obtain ⟨he, pos, _, f⟩ := return_limits eq src ha hψ charge hd hp hv ret energy hm
  obtain ⟨em, b⟩ := two_lengths hm ho
    (div_nonneg (integral_nonneg fun _ => density_nonneg _) hp.le) h pos f
  exact ⟨em, he, b⟩

/-- The conclusion is independent of the bare parameter. This
is a consistency check using three independently defined integrals
and a mean radius. The center need not return. -/
theorem recurrent_time_radius (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (ht : Integrable (fun z => waveCurrent (profile (kineticColumn q a ψ 0) z) 0) (slab P))
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m)
    (ho : 0 ≤ Ω)
    (rate : ((∫ z, waveCurrent (profile (kineticColumn q a ψ 0) z) 0 ∂slab P) / P) = Ω ^ 2)
    (hr : 0 < R) {J : ℝ → ℝ} (ji : Integrable J (volume.restrict (Ioc 0 P)))
    (tube : ∀ᵐ t ∂volume.restrict (Ioc 0 P), ∃ y : Space,
      Integrable (fun x => radius3 (x - y) ^ 2 * waveCurrent (profile ψ (t, x)) 0) ∧
      √(∫ x, radius3 (x - y) ^ 2 * waveCurrent (profile ψ (t, x)) 0) ≤ J t)
    (budget : (∫ t in Ioc 0 P, J t) ≤ P * R) :
    3 / 2 ≤ R * (√(32/27) * √(Ω^2 - E^2) + √(256/27)*q^2 * (Ω - |E|)) := by
  have hv := time_to_action eq ha.continuous hψ charge hp ht
  have h := rate.symm.trans (kinetic_time_square eq ha.continuous hψ charge hp hv).2
  obtain ⟨em, he, f⟩ := recurrent_time_budget eq src ha hψ charge hd hp ht ret energy hm ho rate
  apply (mean_radius (ha.of_le (by decide)) hψ charge hp hv he hr ji tube budget).trans
  have j := pow_le_pow_left₀ (abs_nonneg _) em 2
  rw [sq_abs] at j
  gcongr
  linarith only [j, h]

end Zitter.SelfField
