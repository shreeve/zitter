/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMoments

/-!
# A priori bounds in terms of two electric moments
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m E z r : ℝ} {V P Q : ℝ → ℝ}

theorem ground_missed (hm : 0 < m) (hz : 0 < z) (hu : z < 1)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (c : ConcaveOn ℝ (Ioi 0) (effective V))
    (i : IntegrableOn (rawMoment z V (2 * root z + 1)) (Ioi 0)) :
    missed z V (ground m z) (small m z) * radialMass m z ≤
      ∫ r in Ioi (0 : ℝ), rawMoment z V (2 * root z + 1) r := by
  let a := 1 + ratio z ^ 2
  let U := density (ground m z) (small m z)
  have pa : 0 < a := by unfold a; positivity
  have e : U = fun r => a * ground m z r ^ 2 := by
    funext x
    unfold U a density small
    ring
  have eq : weight (ground m z) (small m z) = a * radialMass m z := by
    change (∫ r in Ioi (0 : ℝ), U r) = _
    rw [e, integral_const_mul, (ground_sq_int hm hz hu).2]
  have h := ground_radial m hz hu
  have j := h.missed_int (h.floor_localized (ground_regular hm hz hu) hm hz hu) w c
  have t := setIntegral_mono_on j (i.integrable.const_mul a) measurableSet_Ioi
    (fun r hr => by
      change missing z V r * U r ≤ _
      rw [e, rawMoment, add_sub_cancel_right, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ground_sq_power hm hz hr)
        (missing_strength hr (w r hr)).1) pa.le)
  rw [integral_const_mul] at t
  rw [missed, eq, div_mul_eq_mul_div, div_le_iff₀ (mul_pos pa (radialMass_pos hm hz hu))]
  exact (mul_le_mul_of_nonneg_right t (radialMass_pos hm hz hu).le).trans_eq (by ring)

/-- Dimensionless moment, with the natural inverse length 2 m z. -/
def sizeFactor (m z : ℝ) (μ : Measure ℝ≥0) (s : ℝ) :=
  (2 * (m * z)) ^ s * electricMoment μ s / z

/-- Bound on the fractional energy shift in terms of the moment of order 2 gamma. -/
def energyCap (z X : ℝ) :=
  let p := 2 * root z
  2 * z ^ 2 * X / (p * (p + 1) * Gamma (p + 1))

/-- Bound on the weighted missing charge, with order 2 gamma + 1. -/
def chargeCap (z Y : ℝ) :=
  let p := 2 * root z
  z ^ 2 * Y / ((p + 1) * (p + 2) * Gamma (p + 1))

theorem energy_conversion (μ : Measure ℝ≥0) (hm : 0 < m) (hz : 0 < z) (hu : z < 1) :
    let p := 2 * root z
    m * radialMass m z * energyCap z (sizeFactor m z μ p) =
      electricMoment μ p / (p * (p + 1)) := by
  have a := root_pos hz hu
  have b : 0 < 2 * (m * z) := by positivity
  have g : 0 < Gamma (2 * root z + 1) := by positivity
  dsimp only [radialMass, energyCap, sizeFactor]
  rw [one_div, Real.inv_rpow b.le, Real.rpow_add_one b.ne']
  field_simp

theorem charge_conversion (μ : Measure ℝ≥0) (hm : 0 < m) (hz : 0 < z) (hu : z < 1) :
    let q := 2 * root z + 1
    radialMass m z * chargeCap z (sizeFactor m z μ q) =
      z * (electricMoment μ q / (q * (q + 1))) := by
  have a := root_pos hz hu
  have b : 0 < 2 * (m * z) := by positivity
  have g : 0 < Gamma (2 * root z + 1) := by positivity
  dsimp only [radialMass, chargeCap, sizeFactor]
  rw [one_div, Real.inv_rpow b.le, show 2 * root z + 1 + 1 = 2 * root z + 2 by ring]
  field_simp

theorem Radial.charge_moments (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (h : Radial m E (shells μ) P Q) (d : Regular P Q) (l : Localized P Q)
    (p : ∀ r, 0 < r → 0 < P r) (hm : 0 < m) (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (he : m * root (μ.real univ) ≤ E) (hE : E < m)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ (2 * root (μ.real univ))) μ)
    (j : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ (2 * root (μ.real univ) + 1)) μ) :
    let z := μ.real univ
    let t := 2 * root z
    E / m - root z ≤ energyCap z (sizeFactor m z μ t) ∧
    z * missed z (shells μ) P Q ≤ chargeCap z (sizeFactor m z μ (t + 1)) := by
  have x := root_pos hz hu
  have a := missing_moment μ (by positivity) i
  have b := missing_moment μ (by positivity) j
  have v := spherical_source μ
  have w := shells_above_point μ
  have u := h.energy_integral d v.1 p hm hz hu he hE w a.1
  have r := h.missed_reference d l v.1 p hm hz hu he hE w v.2
  have y := ground_missed hm hz hu w v.2 b.1
  have n := radialMass_pos hm hz hu
  dsimp only
  constructor
  · apply le_of_mul_le_mul_left _ (mul_pos hm n)
    rw [energy_conversion μ hm hz hu, ← a.2]
    exact le_trans (le_of_eq (by field_simp : _ = (E - m * root (μ.real univ)) *
      radialMass m (μ.real univ))) u
  · apply le_of_mul_le_mul_left _ n
    rw [charge_conversion μ hm hz hu, ← b.2, mul_left_comm, mul_comm (radialMass _ _)]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right r n.le).trans y) hz.le

end Zitter.BoundElectron
