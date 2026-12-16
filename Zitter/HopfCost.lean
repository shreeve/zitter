/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfSignal

/-!
# Helicity is the sharp dipole–energy ceiling in this family

The normalized dipole integral is measured in length units.
Multiplication by the supplied field energy removes the length.
All amplitudes in the spectrum are realized by actual Dirac
waves. The energy used here is that of a prescribed field.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

open Real
variable {L : List (ℂ × ℂ)}

/-- The discrete restriction is on the dimensionless helicity,
with the factor 16 of the displayed convention. -/
theorem hopf_helicity_spectrum (hr : 0 < r) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (charge : chargeAt ψ t ≠ 0) (s : ℝ) :
    let a := dilatePotential r (hopfPotential q g)
    let H := ∫ y, helicityDensity a (slice s y)
    let E := ∫ y, radiationStress a 0 0 (slice s y)
    E = r*H ∧ 9*π^2/q^2 ≤ H ∧
      ∃ k : ℕ, q^2/(16*π^2) * H = (3 + 2*(k:ℝ))^2/16 := by
  obtain ⟨hq,k,hk⟩ := hopf_amplitude hψ zero charge
  obtain ⟨e,h,c⟩ := hopf_scaled_integrals hq hr g s
  dsimp only
  refine ⟨by rw [e, h],?_,k,?_⟩
  · rw [h]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have b : 9 ≤ g^2 := by rw [← sq_abs, hk]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact mul_le_mul_of_nonneg_right b (sq_nonneg _)
  rw [c, ← hk, sq_abs]

theorem hopf_helicity_sharp (hq : q ≠ 0) (hg : g ≠ 0) (hr : 0 < r)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice (r * t) y) = 0)
    (charge : chargeAt ψ (r * t) = 1) :
    let a := dilatePotential r (hopfPotential q g)
    let H := ∫ y, helicityDensity a (slice t y)
    let E := ∫ y, radiationStress a 0 0 (slice t y)
    let D := ∫ y, dipoleDensity (dilateWave r ψ) t y
    |D| * E ≤ H ∧ (|D| * E = H ↔ ∃ c : ℂ, (c = 1 ∨ c = -1) ∧
      ∀ y,
        let u := ψ (slice (r * t) y)
        u 2 = c * u 0 ∧ u 3 = c * u 1) := by
  obtain ⟨e,h,_⟩ := hopf_scaled_integrals hq hr g t
  obtain ⟨le,iff⟩ := hopf_dipole_sharp hq hg eq hψ zero charge
  have k : 0 < g^2 * π^2 / q^2 := by positivity
  have w (x : ℝ) : |r⁻¹ * x| * (r * (g^2 * π^2 / q^2)) =
      |x| * (g^2 * π^2 / q^2) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hr)]
    field_simp
  dsimp only
  rw [(dilate_dipole hr ψ t).2, e, h, w]
  refine ⟨mul_le_of_le_one_left k.le le, ?_⟩
  rw [← iff]
  constructor
  · intro p
    apply mul_right_cancel₀ k.ne'
    rw [one_mul, p]
  intro p
  rw [p, one_mul]

/-- Same initial spinor at every mass, normalized full Dirac equation
and a saturated dipole at the initial time, at any inverse length. -/
theorem hopfClock_scaled (hq : q ≠ 0) (hr : 0 < r) (hL : (0, 0) ∉ L) (m t : ℝ) :
    let a := dilatePotential r (hopfPotential q (3 + 2 * L.length))
    let u := fun b : ℝ => dilateWave r (hopfClock L (b/r))
    DiracMatrixA m 1 q a (u m) ∧ chargeAt (u m) t = 1 ∧
    (∀ n y, u m (slice 0 y) = u n (slice 0 y)) ∧
    (∫ y, dipoleDensity (u m) t y) = -cos (2*m*t) / r ∧
    (∫ y, dipoleDensity (u m) t y) * (∫ y, radiationStress a 0 0 (slice t y)) =
      -cos (2*m*t) * (∫ y, helicityDensity a (slice t y)) := by
  dsimp only
  have de : (∫ y, dipoleDensity (dilateWave r (hopfClock L (m/r))) t y) =
      -cos (2*m*t) / r := by
    rw [(dilate_dipole hr _ _).2, (hopfClock_dipole hL _ _).2,
      show 2*(m/r)*(r * t) = 2*m*t by field_simp]
    ring
  refine ⟨?_, ?_, ?_, de, ?_⟩
  · have p := dilate_dirac (hopfClock_dirac hq L (m/r)) r
    rwa [mul_div_cancel₀ _ hr.ne'] at p
  · rw [dilate_charge hr, hopfClock_charge hL]
  · intro n y
    rw [dilateWave, dilateWave, smul_slice, mul_zero, hopfClock_initial L (m/r) (n/r)]
  obtain ⟨e,h,_⟩ := hopf_scaled_integrals hq hr (3 + 2 * L.length) t
  rw [de, e, h]
  field_simp

/-- Strict cost comparison for this balanced family only. The bound
gets stronger with each extra linear factor. -/
theorem hopfClock_cost (hq : q ≠ 0) (hr : 0 < r) (hm : 0 < m)
    (hL : (0, 0) ∉ L) (ha : q ^ 2 / (4 * π) ≤ 1 / 137) :
    let a := dilatePotential r (hopfPotential q (3 + 2 * L.length))
    let u := dilateWave r (hopfClock L (m/r))
    let M := |m * ∫ y, dipoleDensity u 0 y|
    let E := ∫ y, radiationStress a 0 0 (slice 0 y)
    M = m/r ∧ M * (E/m) = (3 + 2 * (L.length:ℝ))^2 * π^2/q^2 ∧
      968 * ((3 + 2 * (L.length:ℝ))/3)^2 < M * (E/m) := by
  have d := (hopfClock_scaled hq hr hL m 0).2.2.2.1
  have k : 968 < 9*π^2/q^2 := by
    rw [lt_div_iff₀ (by positivity : 0 < q^2)]
    have b := (div_le_iff₀ (by positivity : 0 < 4*π)).mp ha
    nlinarith only [b, mul_pos pi_pos (sub_pos.mpr pi_gt_d4), pi_pos]
  obtain ⟨e,_,_⟩ := hopf_scaled_integrals hq hr (3 + 2*L.length) 0
  dsimp only at d ⊢
  rw [d, mul_zero, cos_zero, e]
  have p : |m * (-1/r)| = m/r := by
    rw [show m * (-1/r) = -(m/r) by ring, abs_neg, abs_of_pos (div_pos hm hr)]
  rw [p]
  refine ⟨rfl, by field_simp, ?_⟩
  have w := mul_lt_mul_of_pos_right k
    (show 0 < ((3 + 2 * (L.length:ℝ))/3)^2 by positivity)
  apply w.trans_eq
  field_simp
  ring

end Zitter.SelfField
