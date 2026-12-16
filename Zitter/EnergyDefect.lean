/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.MomentumVirial

/-!
# A nonnegative quantity at arbitrary energy

For a unit charge, integrate the squared norm of mψ − Eβψ.
The answer is the signed mass difference (m²−E²) times elapsed
time plus 2E times the virial change. Both signs of E are allowed.
The column identity and the speed estimate require no equation.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {E Q : ℝ}

private abbrev β₀ := CorrelationCircle.B

/-- Squared column discrepancy on a charge-one slab. The formula
uses the scalar integral only. See energyDefect_column for the
integrability hypotheses justifying the norm interpretation. -/
def energyDefect (m E : ℝ) (ψ : Spinor) (P : ℝ) : ℝ :=
  (m^2 + E^2)*P - 2*m*E * ∫ z, scalarDensity (profile ψ z) ∂slab P

theorem defect_norm (m E : ℝ) (u : Col) :
    waveCurrent (m • u + (-E) • β₀.mulVec u) 0 =
      (m^2 + E^2)*waveCurrent u 0 - 2*m*E * scalarDensity u := by
  rw [density_shift, current_smul, Pi.smul_apply, smul_eq_mul, columnPair_smul,
    beta_density, columnPair, scalarDensity]
  unfold β₀
  ring

theorem energyDefect_column (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hp : 0 < P) (m E : ℝ) :
    let u := fun z => m • profile ψ z + (-E) • β₀.mulVec (profile ψ z)
    Integrable (fun z => waveCurrent (u z) 0) (slab P) ∧
    (∫ z, waveCurrent (u z) 0 ∂slab P) = energyDefect m E ψ P := by
  obtain ⟨hi, n⟩ := slab_charge hψ charge hp
  have h := hi.const_mul (m^2 + E^2)
  have j := (scalar_integrable hψ charge hp).const_mul (2*m*E)
  simp only [defect_norm]
  exact ⟨h.sub j, by
    rw [integral_sub h j, integral_const_mul, integral_const_mul, n, energyDefect]⟩

theorem energyDefect_mono (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hq : 0 < Q) (le : Q ≤ P) (m E : ℝ) :
    energyDefect m E ψ Q ≤ energyDefect m E ψ P := by
  obtain ⟨hi, n⟩ := energyDefect_column hψ charge (hq.trans_le le) m E
  rw [← n, ← (energyDefect_column hψ charge hq m E).2]
  exact integral_mono_measure (slab_le le) (Eventually.of_forall fun _ => density_nonneg _) hi

theorem speed_energyDefect (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hp : 0 < P) (m E : ℝ) :
    m^2 * (∫ z, speedDensity (profile ψ z) ∂slab P) ≤ energyDefect m E ψ P := by
  obtain ⟨hi, n⟩ := energyDefect_column hψ charge hp m E
  rw [← n, ← integral_const_mul]
  apply integral_mono ((speed_integrable hψ charge hp).const_mul _) hi
  intro z
  dsimp only
  rw [defect_norm, ← speed_split]
  exact le_add_of_nonneg_right (remainder_nonneg _ _ _)

/-- Exact signed correction to the return formula. Only the first
moment of the change in momentum density is required. -/
theorem energyDefect_virial (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (hi : ∀ i : Fin 3, Integrable (fun x : Space => x i *
      (totalStress q a ψ 0 i.succ P x - totalStress q a ψ 0 i.succ 0 x)))
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) :
    energyDefect m E ψ P = (m^2-E^2)*P + 2*E*virialChange (totalStress q a ψ) P := by
  rw [energyDefect, coupled_virial eq src ha hψ hd hp hi energy]
  ring

theorem energyDefect_return (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) :
    energyDefect m E ψ P = (m^2-E^2)*P := by
  have e := recurrent_energy eq src ha hψ hd hp ret
  rw [energy] at e
  unfold energyDefect profile
  linear_combination 2*E * e


/-- Testing the two signs on a normalized continuous rest column.
This trial wave is independent of the coupled field equations. -/
theorem energyDefect_controls :
    ∃ ψ : Spinor, Continuous ψ ∧ (∀ t, chargeAt ψ t = 1) ∧
      energyDefect 1 1 ψ 1 = 0 ∧ energyDefect 1 (-1) ψ 1 = 4 := by
  let χ : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, one_lt_two⟩
  let ψ : Spinor := fun x => Real.sqrt (χ.normed volume (fun i => x i.succ)) • spinUp
  have hc : Continuous ψ := by
    exact (((χ.continuous_normed (μ := volume)).comp (continuous_pi
      (fun i : Fin 3 => continuous_apply i.succ))).sqrt).smul continuous_const
  have h (t : ℝ) : chargeAt ψ t = 1 := by
    rw [← profile_charge]
    have e : (fun x => waveCurrent (profile ψ (t, x)) 0) = χ.normed volume := by
      funext x
      have y : (fun i : Fin 3 => slice t x i.succ) = x := by funext i; fin_cases i <;> rfl
      simp [profile, ψ, y, Real.mul_self_sqrt (χ.nonneg_normed (μ := volume) x),
        waveCurrent, spinUp, dotProduct, Fin.sum_univ_four]
    rw [e, χ.integral_normed]
  have sc (x : Spacetime) : scalarDensity (ψ x) = waveCurrent (ψ x) 0 := by
    have b : β₀.mulVec (ψ x) = ψ x := by
      unfold ψ
      rw [Matrix.mulVec_smul]
      congr 1
      ext i
      fin_cases i <;> norm_num [β₀, CorrelationCircle.B, standardCoeffs, Matrix.mulVec,
        dotProduct, spinUp, Fin.sum_univ_four]
    rw [← columnPair_self]
    change columnPair (ψ x) (β₀.mulVec (ψ x)) = _
    rw [b]
  have e : (∫ z, scalarDensity (profile ψ z) ∂slab 1) = 1 := by
    simp only [profile, sc]
    exact (slab_charge hc h one_pos).2
  exact ⟨ψ, hc, h, by norm_num [energyDefect, e]⟩

end Zitter.SelfField
