/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfField
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Independent length and mass in a prescribed clock

Use r as inverse length. For fixed m, start with a unit-scale
solution at m/r before applying the dilation. The peak moment in
bare magnetons grows as m/r. The prescribed magnetic field energy
in mass units grows as r/m. Their product is the raw helicity.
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
variable {c d b : ℝ}
variable {x : Spacetime}
variable {t r : ℝ} {y : Space}
open Real

/-- Start the unit-scale clock at mass m/r before changing scale. -/
def resizedClock (m r : ℝ) : Spinor := dilateWave r (lossClock (m/r))

theorem resizedClock_dirac (hq : q ≠ 0) (hr : 0 < r) (m : ℝ) :
    DiracMatrixA m 1 q (dilatePotential r (lossPotential q)) (resizedClock m r) := by
  have e := dilate_dirac (lossClock_dirac hq (m/r)) r
  rwa [mul_div_cancel₀ _ hr.ne'] at e

theorem resizedClock_charge (hr : 0 < r) (m t : ℝ) :
    chargeAt (resizedClock m r) t = 1 := by
  rw [resizedClock, dilate_charge hr, lossClock_charge]

theorem resizedClock_examples (m : ℝ) :
    resizedClock m 1 = lossClock m ∧ resizedClock m 0 = 0 := by
  constructor <;> funext x <;> simp [resizedClock, dilateWave]

theorem resizedClock_smooth (m r : ℝ) : ContDiff ℝ 2 (resizedClock m r) :=
  dilate_smooth (lossClock_smooth _) _ _

theorem resizedClock_rate (hr : 0 < r) (q m : ℝ) (x : Spacetime) :
    kineticColumn q (dilatePotential r (lossPotential q)) (resizedClock m r) 0 x =
      m • β₀.mulVec (resizedClock m r x) := by
  rw [resizedClock, dilate_kinetic ((lossClock_smooth _).differentiable (by decide)), lossClock,
    loss_time, dilateWave, Matrix.mulVec_smul, smul_smul, smul_smul]
  congr 1
  field_simp

theorem resizedClock_initial (m n r : ℝ) (y : Space) :
    resizedClock m r (slice 0 y) = resizedClock n r (slice 0 y) := by
  rw [resizedClock, resizedClock, dilateWave, dilateWave, smul_slice, mul_zero,
    lossClock_initial (m/r) (n/r)]

theorem resizedClock_reading (hr : 0 < r) (m : ℝ) :
    rulerReading (resizedClock m r) 0 r = 1/4 := by
  have v := matched_ruler (lossClock (m/r)) hr 1
  rw [mul_one] at v
  exact v.trans (lossClock_reading _ _)

theorem resizedClock_dipole (hr : 0 < r) (m t : ℝ) :
    Integrable (dipoleDensity (resizedClock m r) t) ∧
    (∫ y, dipoleDensity (resizedClock m r) t y) = -cos (2*m*t) / r := by
  obtain ⟨i,e⟩ := dilate_dipole hr (lossClock (m/r)) t
  refine ⟨i.mpr (lossClock_dipole _ _).1, ?_⟩
  rw [resizedClock, e, (lossClock_dipole _ _).2, show 2*(m/r)*(r*t) = 2*m*t by field_simp]
  ring

/-- For all lengths and masses, the normalized peak energy–dipole
product is the Chern–Simons number in the Dunne–Min convention. -/
theorem loss_clock_helicity (hq : q ≠ 0) (hr : 0 < r) (m t : ℝ) :
    let a := dilatePotential r (lossPotential q)
    let D := ∫ y, dipoleDensity (resizedClock m r) t y
    let E := ∫ y, radiationStress a 0 0 (slice t y)
    let H := ∫ y, helicityDensity a (slice t y)
    H = 9*π^2/q^2 ∧ E = r*H ∧ D*E = -cos (2*m*t)*H ∧
      q^2/(16*π^2) * (D*E) = -(9/16) * cos (2*m*t) := by
  obtain ⟨e,h,w⟩ := hopf_scaled_integrals hq hr 3 t
  rw [(hopfPotential_examples _).2] at e h w
  dsimp only
  rw [(resizedClock_dipole hr _ _).2, e, h]
  refine ⟨by ring, rfl, ?_, ?_⟩
  · field_simp
  · field_simp
    ring

/-- Numerical separation in the prescribed field at weak coupling.
M is the absolute peak in q/(2m) units. E is the energy in the
external field alone. No Maxwell equation for the wave is claimed. -/
theorem loss_peak_magnetons (hq : q ≠ 0) (hr : 0 < r) (hm : 0 < m)
    (ha : q ^ 2 / (4 * π) ≤ 1 / 137) :
    let M := |m * ∫ y, dipoleDensity (resizedClock m r) 0 y|
    let E := ∫ y, radiationStress (dilatePotential r (lossPotential q)) 0 0 (slice 0 y)
    M = m/r ∧ M * (E/m) = 9*π^2/q^2 ∧ 968 < M * (E/m) := by
  obtain ⟨h,e,_⟩ := loss_clock_helicity hq hr m 0
  have k : 968 < 9*π^2/q^2 := by
    rw [lt_div_iff₀ (by positivity : 0 < q^2)]
    have b := (div_le_iff₀ (by positivity : 0 < 4*π)).mp ha
    nlinarith only [b, mul_pos pi_pos (sub_pos.mpr pi_gt_d4), pi_pos]
  dsimp only
  rw [(resizedClock_dipole hr _ _).2, mul_zero, cos_zero, e, h]
  have s : |m * (-1/r)| = m/r := by
    rw [abs_of_neg (by have := div_pos hm hr; linarith [show m * (-1/r) = -(m/r) by ring])]
    ring
  rw [s, show m/r * (r * (9*π^2/q^2) / m) = 9*π^2/q^2 by field_simp]
  exact ⟨rfl,rfl,k⟩

/-- Tuning the peak to one magneton costs more than 968 masses
in field energy alone. Conversely a field with at most one mass
of energy produces a peak above 968 magnetons. -/
theorem loss_peak_cost (hq : q ≠ 0) (hr : 0 < r) (hm : 0 < m)
    (ha : q ^ 2 / (4 * π) ≤ 1 / 137) :
    let M := |m * ∫ y, dipoleDensity (resizedClock m r) 0 y|
    let E := ∫ y, radiationStress (dilatePotential r (lossPotential q)) 0 0 (slice 0 y)
    (M = 1 → 968 * m < E) ∧ (E ≤ m → 968 < M) ∧
      (31 < M ∨ 31 * m < E) := by
  intro M E
  have p : 968 < M * (E/m) := (loss_peak_magnetons hq hr hm ha).2.2
  have u : 0 ≤ M := abs_nonneg _
  rw [← mul_div_assoc, lt_div_iff₀ hm] at p
  refine ⟨fun h => by simpa only [h, one_mul] using p, fun h => ?_, ?_⟩
  · exact lt_of_mul_lt_mul_right (p.trans_le (mul_le_mul_of_nonneg_left h u)) hm.le
  by_contra! h
  have w := mul_le_mul h.2 h.1 u (show 0 ≤ 31*m by positivity)
  linarith

theorem loss_seed_examples (m : ℝ) :
    lossDen 0 = 1 ∧ lossDen (basis 1) = 2 ∧ lossFactor 0 = 1 ∧
    lossAxis 0 = basis 3 ∧ lossPotential 1 0 = (3:ℝ) • basis 3 ∧
    lossSeed 1 0 0 = ![1,0,0,0] ∧ lossSeed 0 1 0 = ![0,0,1,0] ∧
    lossSeedD 1 0 0 = ![0,Complex.I,0,0] ∧ lossSeedD 0 0 0 = 0 ∧
    lossWave m 0 0 = 0 ∧ chargeAt (lossWave m 0 0) 0 = 0 := by
  have a : lossAxis 0 = basis 3 := by
    funext i
    fin_cases i <;> norm_num [lossAxis, basis, Pi.single_apply]
  have w : lossWave m 0 0 = 0 := by
    funext x i
    fin_cases i <;> simp [lossWave, lossSeed]
  have d : lossSeedD 1 0 0 = ![0,Complex.I,0,0] := by
    funext i
    fin_cases i <;> simp [lossSeedD, lossSeed, basis]
  have z : lossSeedD 0 0 0 = 0 := by simp [lossSeedD, lossSeed]
  rw [loss_charge, lossPotential, a, d, z, w]
  norm_num [lossDen, lossFactor, basis, lossSeed]

end Zitter.SelfField
