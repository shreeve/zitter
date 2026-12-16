/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.MassInterval
import Zitter.KineticMass

/-!
# What finite measurements determine about the mass

On any interval the signed energy and mean field energy determine
the matter mean. With the mean scalar and the rms kinetic time
momentum they give an open interval for the mass. Return removes
the need for a scalar measurement. There is no assumed frequency.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}


private abbrev β₀ := CorrelationCircle.B
variable {c d : ℝ}

open Real
variable {s F E Ω : ℝ}

/-- Strict variance using time data alone in place of spatial
action. This version works before a return and for any mass. -/
theorem time_variance_strict (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j))
    (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P)
    (ht : Integrable (fun z => waveCurrent (profile (kineticColumn q a ψ 0) z) 0) (slab P))
    (sc : (∫ z, scalarDensity (profile ψ z) ∂slab P) / P = s)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E)
    (field : ((∫ z, fieldDensity a z ∂slab P) / P) = F)
    (rate : ((∫ z, waveCurrent (profile (kineticColumn q a ψ 0) z) 0 ∂slab P) / P) = Ω ^ 2) :
    0 < F ∧ (E - F - m*s)^2 < (1 - s^2) * (Ω^2 - m^2) := by
  have hv := time_to_action eq ha.continuous hψ charge hp ht
  have h := rate.symm.trans (kinetic_time_square eq ha.continuous hψ charge hp hv).2
  obtain ⟨he, le⟩ := field_variance_strict eq src ha hψ hq hd charge hp hv sc energy
  refine ⟨(positive_field_mean src ha hq charge hp he).trans_eq field, ?_⟩
  rw [field] at le
  rw [h, add_sub_cancel_left, sub_right_comm]
  exact le

/-- A strict necessary bound for either sign of mass. Only the
mean scalar, signed energy and mean and rms kinetic data enter. -/
theorem finite_mass_interval (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j))
    (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P)
    (ht : Integrable (fun z => waveCurrent (profile (kineticColumn q a ψ 0) z) 0) (slab P))
    (sc : (∫ z, scalarDensity (profile ψ z) ∂slab P) / P = s)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E)
    (field : ((∫ z, fieldDensity a z ∂slab P) / P) = F)
    (rate : ((∫ z, waveCurrent (profile (kineticColumn q a ψ 0) z) 0 ∂slab P) / P) = Ω ^ 2) :
    |m - s * (E - F)| < √((1 - s^2) * (Ω^2 - (E - F)^2)) := by
  have w := (time_variance_strict eq src ha hψ hq hd charge hp ht sc energy field rate).2
  apply Real.lt_sqrt_of_sq_lt
  rw [sq_abs]
  exact variance_mass_iff.mp w

/-- The two endpoints from the positive-mass return test are
strictly separated. Even the extremizing algebraic mass cannot
close the interval for a charged smooth wave. -/
theorem recurrent_mass_interval (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (ht : Integrable (fun z => waveCurrent (profile (kineticColumn q a ψ 0) z) 0) (slab P))
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m) (hq : q ≠ 0)
    (field : ((∫ z, fieldDensity a z ∂slab P) / P) = F)
    (ho : 0 ≤ Ω)
    (rate : ((∫ z, waveCurrent (profile (kineticColumn q a ψ 0) z) 0 ∂slab P) / P) = Ω ^ 2) :
    0 < F ∧ |E| + F < Ω ∧
      √((Ω + |E|)^2 - F^2) - √((Ω - |E|)^2 - F^2) < 2*m ∧
      2*m < √((Ω + |E|)^2 - F^2) + √((Ω - |E|)^2 - F^2) := by
  have r : (∫ z, scalarDensity (profile ψ z) ∂slab P) / P = E/m := by
    have h := recurrent_energy eq src ha hψ hd hp ret
    rw [energy] at h
    rw [div_eq_div_iff hp.ne' hm.ne']
    unfold profile
    linarith only [h]
  obtain ⟨hf, v⟩ := time_variance_strict eq src ha hψ hq hd charge hp ht r energy field rate
  rw [mul_div_cancel₀ _ hm.ne', sub_right_comm, sub_self, zero_sub, neg_sq] at v
  have em := recurrent_strict eq src hm hq ha hψ charge hd hp ret energy
  have hv := time_to_action eq ha.continuous hψ charge hp ht
  have h := rate.symm.trans (kinetic_time_square eq ha.continuous hψ charge hp hv).2
  have mo : m ≤ Ω := by
    apply le_of_sq_le_sq _ ho
    rw [h]
    exact le_add_of_nonneg_right (div_nonneg (integral_nonneg fun _ => density_nonneg _) hp.le)
  have d := (mass_distance_iff hm).mp v
  have f : |E| + F < Ω := by
    have g := (sq_nonneg _).trans_lt d
    have j := (sq_lt_sq₀ hf.le (sub_nonneg.mpr (em.le.trans mo))).mp (sub_pos.mp g)
    linarith only [j]
  exact ⟨hf, f, (mass_interval_iff hm ho hf.le f).mp v⟩

/-- Same (energy, field, rms time momentum) = (1,1,3), two
admissible and two excluded masses for the scalar test. This is
an algebraic check, without assuming such solutions exist. -/
theorem mass_interval_examples :
    let test := fun z : ℝ => (1:ℝ)^2 < (1 - (1/z)^2) * (3^2 - z^2)
    test (3/2) ∧ test 2 ∧ ¬ test 1 ∧ ¬ test 3 := by
  norm_num

end Zitter.SelfField
