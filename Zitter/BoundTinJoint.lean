/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTinReference

/-!
# One joint inequality for energy and magnetism
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z R : ℝ} {V : ℝ → ℝ} {a : Orbital}

theorem Fits.tin_combination (f : Fits m z V a)
    (l : 1.862 ≤ 2 * root z) (j : 2 * root z ≤ 1.8625)
    (hR : 0 < R) (e : m * z * R = 0.002525)
    (i : IntegrableOn (tinDual m z R (2 * root z) V) (Ioi 0)) :
    m * z * (∫ r in Ioi (0 : ℝ), tinLoss m z V r * ground m z r ^ 2) +
      0.12 * (a.E - m * root z) * radialMass m z ≤
    ∫ r in Ioi (0 : ℝ), tinDual m z R (2 * root z) V r := by
  have hm := f.mass
  have hz := f.charge
  have hu := f.subcritical
  have k (r : ℝ) (hr : 0 < r) := frame_sign hz (f.pos r hr)
    (f.lower _ hr).1 (f.lower _ hr).2
  have g := ground_sq_int hm hz hu
  have c : ContinuousOn (fun r => ground m z r ^ 2) (Ioi 0) :=
    fun _ hr => ((ground_deriv m z hr).continuousAt.pow 2).continuousWithinAt
  have a₁ := (f.tin_int c g.1).integrable.const_mul (m * z)
  have a₂ := g.1.integrable.const_mul (0.12 * (a.E - m * root z))
  let C := fun r => m * z * (tinLoss m z V r * ground m z r ^ 2) +
    0.12 * (a.E - m * root z) * ground m z r ^ 2
  have d : IntegrableOn C (Ioi 0) := a₁.add a₂
  have b := ground_regular hm hz hu
  let H := fun r => -0.12 * (ground m z r ^ 2 * (tilt z a.P a.Q r / parallelPart z a.P a.Q r))
  have o : (∫ r in Ioi (0 : ℝ), C r - tinDual m z R (2 * root z) V r) ≤ 0 := by
    refine ray_below (F := H) ?_ ?_ (d.integrable.sub i) ?_
    · simpa only [mul_zero] using
        (riccati_endpoint b.leftP self_mem_nhdsWithin k).const_mul (-0.12)
    · simpa only [mul_zero] using
        (riccati_endpoint b.rightP (eventually_gt_atTop 0) k).const_mul (-0.12)
    intro r hr
    refine ⟨_, (f.radial.riccati_comparison hz hu hr (k r hr).1).const_mul (-0.12), ?_⟩
    unfold C tinLoss
    linarith only [tin_dual hm hz hr hR e l j (f.bounds _ hr),
      mul_nonneg (mixing_positive hm f.energy hz hu hr (f.bounds r hr).2).le
        (sq_nonneg (ground m z r * (tilt z a.P a.Q r / parallelPart z a.P a.Q r)))]
  rw [integral_sub d i, sub_nonpos] at o
  unfold C at o
  rwa [integral_add a₁ a₂, integral_const_mul, integral_const_mul, g.2] at o

theorem Fits.tin_total (f : Fits m z V a)
    (l : 1.862 ≤ 2 * root z) (j : 2 * root z ≤ 1.8625)
    (hR : 0 < R) (e : m * z * R = 0.002525)
    (u : 6 * (a.E / m - root z) ≤ 0.00018 * z ^ 2)
    (i : IntegrableOn (tinDual m z R (2 * root z) V) (Ioi 0)) :
    let Δ := a.E / m - root z
    (1 - root z * betaMean a.P a.Q - z * meanSpeed a.P a.Q + meanDeficit z V a.P a.Q -
      21 * Δ / (1 - root z) * (betaMean a.P a.Q - root z) + 0.12 * Δ) *
      (m * radialMass m z) ≤
    ∫ r in Ioi (0 : ℝ), tinDual m z R (2 * root z) V r := by
  have hm := f.mass
  have hz := f.charge
  have g := radialMass_pos hm hz f.subcritical
  have t := f.tin_combination l j hR e i
  rw [show a.E - m * root z = m * (a.E / m - root z) by field_simp] at t
  linarith only [t, mul_le_mul_of_nonneg_left f.tin_reference (mul_pos hm hz).le,
    mul_le_mul_of_nonneg_right (f.tin_average l u) (mul_pos hm g).le]

end Zitter.BoundElectron
