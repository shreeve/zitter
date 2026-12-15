/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.MaxwellScaling

/-!
# Complete spacetime profiles in mass units

For m > 0, the wave and potential expressed in units of m give a
complete invariant of positive dilations. Even a test on the entire
normalized histories cannot distinguish two masses in the same orbit.
No classification of solutions to the mass-one PDE is required.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {r s ħ : ℝ}

theorem dilateWave_one (ψ : Spinor) : dilateWave 1 ψ = ψ := by
  funext x
  simp [dilateWave]

theorem dilatePotential_one (a : Pot) : dilatePotential 1 a = a := by
  funext x
  simp [dilatePotential]

theorem dilateWave_comp (hr : 0 < r) (s : ℝ) (ψ : Spinor) :
    dilateWave r (dilateWave s ψ) = dilateWave (r*s) ψ := by
  funext x
  simp only [dilateWave, smul_smul, Real.sqrt_mul hr.le, mul_comm s r]
  congr 1
  ring

theorem dilatePotential_comp (r s : ℝ) (a : Pot) :
    dilatePotential r (dilatePotential s a) = dilatePotential (r*s) a := by
  funext x
  simp only [dilatePotential, smul_smul, mul_comm s r]

/-- Simultaneously rescaling the reference energy and the fields
leaves the full pair of dimensionless histories identical. -/
theorem same_profiles (hr : 0 < r) (hm : 0 < m) (a : Pot) (ψ : Spinor) :
    dilatePotential (r*m)⁻¹ (dilatePotential r a) = dilatePotential m⁻¹ a ∧
    dilateWave (r*m)⁻¹ (dilateWave r ψ) = dilateWave m⁻¹ ψ := by
  rw [dilatePotential_comp, dilateWave_comp (by positivity),
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
  exact ⟨rfl, rfl⟩

/-- Two sets of fields agree in their own mass units precisely
when they are dilations of one another. -/
theorem same_profiles_iff {a' : Pot} {ψ' : Spinor} (hm : 0 < m) (hs : 0 < s) :
    (dilatePotential s⁻¹ a' = dilatePotential m⁻¹ a ∧
      dilateWave s⁻¹ ψ' = dilateWave m⁻¹ ψ) ↔
    a' = dilatePotential (s/m) a ∧ ψ' = dilateWave (s/m) ψ := by
  constructor
  · rintro ⟨ha, hψ⟩
    have h := congrArg (dilatePotential s) ha
    have k := congrArg (dilateWave s) hψ
    rw [dilatePotential_comp, mul_inv_cancel₀ hs.ne', dilatePotential_one,
      dilatePotential_comp, ← div_eq_mul_inv] at h
    rw [dilateWave_comp hs, mul_inv_cancel₀ hs.ne', dilateWave_one,
      dilateWave_comp hs, ← div_eq_mul_inv] at k
    exact ⟨h, k⟩
  · rintro ⟨rfl, rfl⟩
    simpa only [div_mul_cancel₀ _ hm.ne'] using same_profiles (div_pos hs hm) hm a ψ

/-- A necessary and sufficient test for invariance of an extra
condition. Its value at mass one must recover it on every profile.
The condition can be nonlocal and need not be continuous. -/
theorem dilation_criterion (D : ℝ → Pot → Spinor → Prop) :
    (∀ m : ℝ, 0 < m → ∀ r : ℝ, 0 < r → ∀ a ψ,
      D (r*m) (dilatePotential r a) (dilateWave r ψ) ↔ D m a ψ) ↔
    (∀ m : ℝ, 0 < m → ∀ a ψ,
      D m a ψ ↔ D 1 (dilatePotential m⁻¹ a) (dilateWave m⁻¹ ψ)) := by
  constructor
  · intro h m hm a ψ
    simpa only [inv_mul_cancel₀ hm.ne'] using (h m hm m⁻¹ (by positivity) a ψ).symm
  · intro h m hm r hr a ψ
    obtain ⟨ha, hψ⟩ := same_profiles hr hm a ψ
    rw [h (r*m) (by positivity), ha, hψ, ← h m hm]

/-- Pulling the two PDEs and the normalization back to mass one
is reversible. This uses the full matrix equation at fixed ħ. -/
theorem mass_one_iff (hm : 0 < m) :
    (DiracMatrixA m ħ q a ψ ∧ MaxwellSource q a ψ ∧ ∀ t, chargeAt ψ t = 1) ↔
    (DiracMatrixA 1 ħ q (dilatePotential m⁻¹ a) (dilateWave m⁻¹ ψ) ∧
      MaxwellSource q (dilatePotential m⁻¹ a) (dilateWave m⁻¹ ψ) ∧
      ∀ t, chargeAt (dilateWave m⁻¹ ψ) t = 1) := by
  have hi := inv_pos.mpr hm
  constructor
  · rintro ⟨h, src, n⟩
    refine ⟨?_, src.dilate hi, fun t => (dilate_charge hi ψ t).trans (n _)⟩
    simpa only [inv_mul_cancel₀ hm.ne'] using dilate_dirac h m⁻¹
  · rintro ⟨h, src, n⟩
    have k := And.intro (dilate_dirac h m) (And.intro (src.dilate hm)
      (fun t => (dilate_charge hm (dilateWave m⁻¹ ψ) t).trans (n _)))
    simpa only [mul_one, dilatePotential_comp, dilateWave_comp hm, mul_inv_cancel₀ hm.ne',
      dilatePotential_one, dilateWave_one] using k

/-- Additional constraints imposed on the entire pair of normalized
fields cannot single out a positive mass. An independent absolute
length or frequency would fall outside this class of constraints. -/
theorem profile_mass_not_unique (ħ q : ℝ) (D : Pot → Spinor → Prop) :
    ¬ ∃! m : ℝ, 0 < m ∧ ∃ a ψ, DiracMatrixA m ħ q a ψ ∧
      MaxwellSource q a ψ ∧ (∀ t, chargeAt ψ t = 1) ∧
      D (dilatePotential m⁻¹ a) (dilateWave m⁻¹ ψ) := by
  rintro ⟨m, ⟨hm, a, ψ, eq, src, n, d⟩, unique⟩
  have h2 : (0:ℝ) < 2 := by norm_num
  have e := unique (2*m) ⟨by positivity, _, _, dilate_dirac eq 2, src.dilate h2,
    fun t => (dilate_charge h2 ψ t).trans (n _), ?_⟩
  · linarith
  · rw [(same_profiles h2 hm a ψ).1, (same_profiles h2 hm a ψ).2]
    exact d

end Zitter.SelfField
