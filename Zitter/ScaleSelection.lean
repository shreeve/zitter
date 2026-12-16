/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScaleDecay
import Zitter.AbsoluteRuler

/-!
# Can a measured mass replace the parameter of the equation?

Take absolute total energy in one specified frame, including the
Maxwell term. All four integrated momentum components scale together.
The rest-frame condition is preserved if imposed. The ratio of bare
mass to energy may be zero. No positivity of the signed energy or
existence of a localized solution is assumed.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {r E M : ℝ}

/-- The two conventions for the magnitude in magnetons both survive.
E and M here are the signed total energy and the integrated current
moment about the chosen origin. For q ≠ 0 the factor |q|/2 cancels. -/
theorem dilate_magnetons (ha : Differentiable ℝ a) (hψ : Differentiable ℝ ψ)
    (hr : 0 < r) (m : ℝ) (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E)
    (moment : (∫ x, dipoleDensity ψ 0 x) = M) :
    let U := dilateWave r ψ
    let E' := ∫ x, totalStress q (dilatePotential r a) U 0 0 0 x
    let M' := ∫ x, dipoleDensity U 0 x
    E' = r*E ∧ M' = M/r ∧ (r*m) * |M'| = m * |M| ∧ |E'| * |M'| = |E| * |M| := by
  have e := (dilate_stress_integral ha hψ hr q 0 0 0).2
  have d := (dilate_dipole hr ψ 0).2
  rw [mul_zero, energy] at e
  rw [mul_zero, moment, inv_mul_eq_div] at d
  dsimp only
  rw [e, d, abs_div, abs_mul, abs_of_pos hr]
  exact ⟨rfl, rfl, by field_simp, by field_simp⟩

/-- In absolute units a nonzero moment supplies an independent
length. Only uniqueness along this one family is asserted. -/
theorem absolute_dipole_selects_scale (moment : (∫ x, dipoleDensity ψ 0 x) = M) (hM : M ≠ 0)
    {L : ℝ} (hL : 0 < L) :
    ∃! r : ℝ, 0 < r ∧ |∫ x, dipoleDensity (dilateWave r ψ) 0 x| = L := by
  have h (r : ℝ) (hr : 0 < r) :
      |∫ x, dipoleDensity (dilateWave r ψ) 0 x| = L ↔ r = |M|/L := by
    rw [(dilate_dipole hr ψ 0).2, mul_zero, moment, inv_mul_eq_div, abs_div,
      abs_of_pos hr, div_eq_iff hr.ne', eq_div_iff hL.ne', mul_comm L, eq_comm]
  have pos := div_pos (abs_pos.mpr hM) hL
  exact ⟨_, ⟨pos, (h _ pos).mpr rfl⟩, fun y hy => (h y hy.1).mp hy.2⟩

/-- A solution of absolute energy E in the specified frame yields
one of any prescribed positive energy magnitude E'. The bare parameter
is multiplied by E'/E. All four momentum components and the entire
dimensionless histories are matched, with the same decay assumptions. -/
theorem change_energy (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j))
    (energy : |∫ x, totalStress q a ψ 0 0 0 x| = E) (hE : 0 < E)
    {E' : ℝ} (hE' : 0 < E') :
    ∃ b φ, DiracMatrixA (E'/E*m) 1 q b φ ∧ MaxwellSource q b φ ∧
      ContDiff ℝ 2 b ∧ ContDiff ℝ 2 φ ∧ (∀ t, chargeAt φ t = 1) ∧
      (∀ i j, Decaying (totalStress q b φ i j)) ∧
      (∀ t : ℝ, 0 ≤ t → |∫ x, totalStress q b φ 0 0 t x| = E') ∧
      (∀ j, (∫ x, totalStress q b φ 0 j 0 x) / E' =
        (∫ x, totalStress q a ψ 0 j 0 x) / E) ∧
      dilatePotential E'⁻¹ b = dilatePotential E⁻¹ a ∧
      dilateWave E'⁻¹ φ = dilateWave E⁻¹ ψ := by
  have hr := div_pos hE' hE
  have da := ha.differentiable (by decide)
  have dψ := hψ.differentiable (by decide)
  have c := coupled_conserved eq src ha hψ fun i j => (hd i j).smooth
  refine ⟨_, _, dilate_dirac eq (E'/E), src.dilate hr,
    dilate_smooth ha _ _, dilate_smooth hψ _ _, fun t => (dilate_charge hr ψ t).trans (charge _),
    dilate_decay da dψ hd hr, ?_, ?_, ?_⟩
  · intro t ht
    rw [(dilate_stress_integral da dψ hr q t 0 0).2, decaying_energy hd c (mul_nonneg hr.le ht),
      abs_mul, abs_of_pos hr, energy, div_mul_cancel₀ _ hE.ne']
  · intro j
    rw [(dilate_stress_integral da dψ hr q 0 0 j).2, mul_zero]
    field_simp
  · simpa only [div_mul_cancel₀ _ hE.ne'] using same_profiles hr hE a ψ

/-- Even with the ratio b of bare mass to absolute energy fixed,
and arbitrary tests on the fields in energy units, one cannot select
a unique nonzero energy scale. Includes b = 0 and rest-frame tests. -/
theorem energy_scale_not_unique (q b : ℝ) (D : Pot → Spinor → Prop) :
    ¬ ∃! E : ℝ, 0 < E ∧ ∃ a ψ, DiracMatrixA (b*E) 1 q a ψ ∧ MaxwellSource q a ψ ∧
      ContDiff ℝ 2 a ∧ ContDiff ℝ 2 ψ ∧ (∀ t, chargeAt ψ t = 1) ∧
      (∀ i j, Decaying (totalStress q a ψ i j)) ∧
      |∫ x, totalStress q a ψ 0 0 0 x| = E ∧ D (dilatePotential E⁻¹ a) (dilateWave E⁻¹ ψ) := by
  rintro ⟨E, ⟨he, a, ψ, eq, src, ha, hψ, n, hd, e, d⟩, unique⟩
  have h2 : 0 < 2*E := by positivity
  obtain ⟨A, U, eq', src', ca, cu, N, HD, e', _, pa, pu⟩ :=
    change_energy eq src ha hψ n hd e he h2
  rw [show (2*E)/E*(b*E) = b*(2*E) by field_simp] at eq'
  have h := unique (2*E) ⟨h2, A, U, eq', src', ca, cu, N, HD, e' 0 le_rfl, by rwa [pa, pu]⟩
  linarith

end Zitter.SelfField
