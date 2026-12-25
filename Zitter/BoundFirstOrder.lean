/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPrior

/-!
# A first-order energy calculation gives a rigorous upper bound
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z s r E : ℝ} {V P Q : ℝ → ℝ}

/-- The weighted missing charge without the decaying exponential. -/
def rawMoment (z : ℝ) (V : ℝ → ℝ) (s r : ℝ) :=
  missing z V r * r ^ (s - 1)

/-- Normalization of the squared upper component of the reference wave. -/
def radialMass (m z : ℝ) := (1 / (2 * (m * z))) ^ (2 * root z + 1) * Gamma (2 * root z + 1)

theorem radialMass_pos (hm : 0 < m) (hz : 0 < z) (hu : z < 1) : 0 < radialMass m z := by
  have := root_pos hz hu
  unfold radialMass
  positivity

theorem ground_sq (m z : ℝ) (hr : 0 < r) :
    ground m z r ^ 2 = r ^ (2 * root z) * exp (-(2 * (m * z) * r)) := by
  rw [ground, two_mul (root z), Real.rpow_add hr,
    show -(2 * (m * z) * r) = -(m * z) * r + -(m * z) * r by ring, Real.exp_add]
  ring

theorem ground_sq_int (hm : 0 < m) (hz : 0 < z) (hu : z < 1) :
    IntegrableOn (fun r => ground m z r ^ 2) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), ground m z r ^ 2) = radialMass m z := by
  have a := root_pos hz hu
  have b : 0 < 2 * (m * z) := by positivity
  have g := integral_rpow_mul_exp_neg_mul_Ioi (show 0 < 2 * root z + 1 by positivity) b
  rw [add_sub_cancel_right] at g
  refine ⟨IntegrableOn.congr_fun
    (power_int (s := 2 * root z) (by linarith) b) (fun r hr => ?_) measurableSet_Ioi, ?_⟩
  · rw [ground_sq m z hr, neg_mul]
  exact Eq.trans (setIntegral_congr_fun measurableSet_Ioi (fun _ hr => ground_sq m z hr)) g

theorem ground_sq_power (hm : 0 < m) (hz : 0 < z) (hr : 0 < r) :
    ground m z r ^ 2 ≤ r ^ (2 * root z) := by
  rw [ground_sq m z hr]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity)))

theorem riccati_endpoint {l : Filter ℝ}
    (g : Tendsto (ground m z) l (𝓝 0)) (i : ∀ᶠ r in l, 0 < r)
    (q : ∀ r, 0 < r → 0 < parallelPart z P Q r ∧ 0 ≤ tilt z P Q r ∧
      tilt z P Q r ≤ ratio z * parallelPart z P Q r) :
    Tendsto (fun r => ground m z r ^ 2 * (tilt z P Q r / parallelPart z P Q r)) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul] using (g.pow 2).mul_const (ratio z))
    ?_ ?_
  · filter_upwards [i] with r hr
    have t := q r hr
    exact mul_nonneg (sq_nonneg _) (div_nonneg t.2.1 t.1.le)
  · filter_upwards [i] with r hr
    have t := q r hr
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ t.1).mpr t.2.2) (sq_nonneg _)

/-- No expansion is used. The correction is bounded above by the
first-order energy integral with its exponential replaced by one. -/
theorem Radial.energy_integral (h : Radial m E V P Q)
    (d : Regular P Q) (v : Source V) (p : ∀ r, 0 < r → 0 < P r)
    (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (he : m * root z ≤ E) (hE : E < m)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (i : IntegrableOn (rawMoment z V (2 * root z)) (Ioi 0)) :
    (E - m * root z) * radialMass m z ≤ ∫ r in Ioi (0 : ℝ), rawMoment z V (2 * root z) r := by
  let H := fun r => ground m z r ^ 2 * (tilt z P Q r / parallelPart z P Q r)
  let B := fun r => rawMoment z V (2 * root z) r - (E - m * root z) * ground m z r ^ 2
  have a := (mul_pos hm (root_pos hz hu)).trans_le he
  have f (r : ℝ) (hr : 0 < r) := frame_sign hz (p r hr)
    (h.compare_ratio d v p hm hz hu he hE hr).1 (h.compare_ratio d v p hm hz hu he hE hr).2
  have g := ground_sq_int hm hz hu
  have j := g.1.integrable.const_mul (E - m * root z)
  have b := ground_regular hm hz hu
  have n : H 0 = 0 := by simp [H, ground, Real.zero_rpow (root_pos hz hu).ne']
  have out : 0 ≤ ∫ r in Ioi (0 : ℝ), B r := by
    refine split_ray one_pos ?_ n
      (fun _ hr => (h.riccati_comparison hz hu hr (f _ hr).1).continuousAt)
      (riccati_endpoint b.rightP (eventually_gt_atTop 0) f) (i.integrable.sub j) ?_
    · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, n]
      exact riccati_endpoint b.leftP self_mem_nhdsWithin f
    intro r hr _
    have t : rawMoment z V (2 * root z) r = (V r - point z r) * r ^ (2 * root z) := by
      rw [rawMoment, missing, effective, point, Real.rpow_sub_one hr.ne']
      field_simp
      ring
    refine ⟨_, h.riccati_comparison hz hu hr (f r hr).1, ?_⟩
    unfold B
    rw [t]
    linarith only [mul_le_mul_of_nonneg_left (ground_sq_power hm hz hr)
      (sub_nonneg.mpr (w r hr).1), mul_nonneg (mixing_positive hm a hz hu hr (w r hr).2).le
        (sq_nonneg (ground m z r * (tilt z P Q r / parallelPart z P Q r)))]
  unfold B at out
  rwa [integral_sub i j, integral_const_mul, g.2, sub_nonneg] at out

end Zitter.BoundElectron
