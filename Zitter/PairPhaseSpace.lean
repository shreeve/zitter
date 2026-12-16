/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ElectronPair

/-!
# Two-particle phase space as a density in center-of-mass energy

Use the relativistic one-particle measures d³q / ((2π)³ 2E_q).
The momentum delta function fixes the opposite momentum. Integrate
the energy delta function cumulatively and then differentiate. This
derives the factor z/(8π) without putting it into the integral.
-/

noncomputable section
namespace Zitter.ElectronLoop
open MeasureTheory Real Set Metric Filter Topology

abbrev ThreeSpace := EuclideanSpace ℝ (Fin 3)
variable {m z E : ℝ}

/-- Single-particle energy at momentum magnitude r. -/
def singleEnergy (m r : ℝ) := √(m^2+r^2)

/-- Total energy in the center-of-mass frame at speed z. -/
def pairEnergy (m z : ℝ) := 2*m/√(1-z^2)

/-- Accumulated two-body phase space with arbitrary weight, in the
normalization of the unitarity cut. Spatial momentum has been conserved. -/
def phaseVolume (m : ℝ) (F : ThreeSpace → ℝ) (E : ℝ) :=
  ∫ q in {q : ThreeSpace | 2*singleEnergy m ‖q‖ < E},
    (2*π)^4 / ((2*π)^6 * (2*singleEnergy m ‖q‖)^2) * F q

private def radius (m E : ℝ) := √((E/2)^2 - m^2)

theorem phase_closed (hm : 0 < m) (hE : E ≤ 2 * m) (F : ThreeSpace → ℝ) :
    phaseVolume m F E = 0 := by
  have e : {q : ThreeSpace | 2*singleEnergy m ‖q‖ < E} = ∅ := by
    ext q
    have h : m ≤ singleEnergy m ‖q‖ := by
      rw [singleEnergy, Real.le_sqrt hm.le (by positivity)]
      nlinarith
    exact iff_of_false (not_lt.mpr (hE.trans (mul_le_mul_of_nonneg_left h (by norm_num))))
      (notMem_empty _)
  rw [phaseVolume, e, setIntegral_empty]

private theorem ball_form (m : ℝ) (hE : 0 < E) :
    {q : ThreeSpace | 2*singleEnergy m ‖q‖ < E} = ball 0 (radius m E) := by
  ext q
  rw [mem_ofPred_eq, mem_ball, dist_zero_right, singleEnergy, radius,
    lt_sqrt (norm_nonneg _)]
  have d := sq_sqrt (show 0 ≤ m^2 + ‖q‖^2 by positivity)
  have u := sqrt_nonneg (m^2+‖q‖^2)
  constructor <;> intro h <;> nlinarith

private theorem radial_phase (m : ℝ) (hE : 0 < E) {F : ThreeSpace → ℝ} {f : ℝ → ℝ}
    (e : ∀ q, F q = f ‖q‖) :
    phaseVolume m F E = 4*π * ∫ r : ℝ in 0..radius m E,
      r^2 * ((2*π)^4 / ((2*π)^6 * (2*singleEnergy m r)^2) * f r) := by
  let g := fun r => (2*π)^4 / ((2*π)^6 * (2*singleEnergy m r)^2) * f r
  have b : (ball (0 : ThreeSpace) (radius m E)).indicator (fun q => g ‖q‖) =
      fun q => (Iio (radius m E)).indicator g ‖q‖ := by
    ext q
    simp [indicator, mem_ball]
  rw [phaseVolume, ball_form m hE]
  simp only [e]
  rw [← integral_indicator measurableSet_ball, b, integral_fun_norm_addHaar volume
    ((Iio (radius m E)).indicator g), finrank_euclideanSpace, Fintype.card_fin,
    Measure.real, EuclideanSpace.volume_ball_fin_three]
  have h (r : ℝ) : r^2 * (Iio (radius m E)).indicator g r =
      (Iio (radius m E)).indicator (fun u => u^2*g u) r := by
    by_cases hr : r ∈ Iio (radius m E) <;> simp [indicator, hr]
  norm_num [ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  simp_rw [h]
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
    intervalIntegral.integral_of_le (show 0 ≤ radius m E from sqrt_nonneg _),
    integral_Ioc_eq_integral_Ioo]
  unfold g
  ring

private theorem radius_pair (hm : 0 < m) (hz : z ∈ Ioo (0 : ℝ) 1) :
    radius m (pairEnergy m z) = pairMomentum m z := by
  have p := speed_gap hz
  have r := hz.1
  unfold radius pairEnergy pairMomentum
  rw [Real.sqrt_eq_iff_eq_sq _ (by positivity), div_pow, div_pow, div_pow, sq_sqrt p.le]
  · field_simp
    ring
  · rw [div_pow, div_pow, sq_sqrt p.le]
    field_simp
    nlinarith [sq_nonneg (m*z)]

theorem energy_at_pair (hm : 0 < m) (hz : z ∈ Ioo (0 : ℝ) 1) :
    2 * singleEnergy m (pairMomentum m z) = pairEnergy m z := by
  have h := speed_gap hz
  have p : 0 < pairEnergy m z := by unfold pairEnergy; positivity
  suffices e : singleEnergy m (pairMomentum m z) = pairEnergy m z/2 by linarith
  unfold singleEnergy
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), pairEnergy, pairMomentum,
    div_pow, div_pow, div_pow, sq_sqrt h.le]
  field_simp
  ring

/-- The differential two-body phase space, with any continuous radial
weight. In particular f = 1 gives the exact z/(8π) threshold factor. -/
theorem phase_derivative (hm : 0 < m) (hz : z ∈ Ioo (0 : ℝ) 1)
    {F : ThreeSpace → ℝ} {f : ℝ → ℝ} (hf : Continuous f) (e : ∀ q, F q = f ‖q‖) :
    HasDerivAt (phaseVolume m F) (z/(8*π) * f (pairMomentum m z)) (pairEnergy m z) := by
  let u := pairEnergy m z
  let r := pairMomentum m z
  have g := speed_gap hz
  have zp := hz.1
  have p : 0 < u := by unfold u pairEnergy; positivity
  have q : 0 < r := by unfold r pairMomentum; positivity
  have a : 0 < (u/2)^2 - m^2 := by
    have h : √((u/2)^2-m^2) = r := radius_pair hm hz
    exact sqrt_pos.mp (h.symm ▸ q)
  have dr : HasDerivAt (radius m) (u/(4*r)) u := by
    have b := ((((hasDerivAt_id' u).div_const 2).fun_pow 2).sub_const (m^2)).sqrt a.ne'
    apply b.congr_deriv
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [show √((u/2)^2-m^2) = r from radius_pair hm hz]
    ring
  let J := fun x : ℝ => x^2 * ((2*π)^4 / ((2*π)^6*(2*singleEnergy m x)^2) * f x)
  have c : Continuous J := by
    unfold J singleEnergy
    fun_prop (disch := intro; positivity)
  have d : HasDerivAt (fun y => ∫ x in (0:ℝ)..y, J x) (J (radius m u)) (radius m u) :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
      c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  refine (((d.comp u dr).const_mul (4*π)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [show radius m u = r from radius_pair hm hz]
    unfold J
    rw [show 2 * singleEnergy m r = u from energy_at_pair hm hz]
    have t : 2*r = z*u := by unfold r u pairMomentum pairEnergy; ring
    have := pi_pos
    change _ = _ * f r
    field_simp
    linear_combination 4 * (f r) * t
  · filter_upwards [lt_mem_nhds p] with E hE
    exact radial_phase m hE e
end Zitter.ElectronLoop
