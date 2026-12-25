/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundConeDensity

/-!
# Convexity and weak duality of the magnetic estimation problem
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m M t : ℝ} {W n l j p u v : ℝ → ℝ}

def interpolate (t : ℝ) (n p : ℝ → ℝ) (r : ℝ) := (1 - t) * n r + t * p r

theorem interpolate_int (i : IntegrableOn n (Ioi 0)) (h : IntegrableOn p (Ioi 0)) (t : ℝ) :
    IntegrableOn (interpolate t n p) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), interpolate t n p r) =
        (1 - t) * (∫ r in Ioi (0 : ℝ), n r) + t * ∫ r in Ioi (0 : ℝ), p r := by
  have a := i.integrable.const_mul (1 - t)
  have b := h.integrable.const_mul t
  exact ⟨a.add b, by
    unfold interpolate
    rw [integral_add a b, integral_const_mul, integral_const_mul]⟩

theorem ConeDensity.mix (a : ConeDensity m n l j) (b : ConeDensity m p u v)
    (h : t ∈ Icc (0 : ℝ) 1) :
    ConeDensity m (interpolate t n p) (interpolate t l u) (interpolate t j v) ∧
    coneG (interpolate t l u) = (1 - t) * coneG l + t * coneG u := by
  have i := interpolate_int a.prob b.prob t
  have k := interpolate_int a.scalar b.scalar t
  have x := sub_nonneg.mpr h.2
  have y := h.1
  have e (F : Filter ℝ) (c : Tendsto (fun r => r * n r) F (𝓝 0))
      (d : Tendsto (fun r => r * p r) F (𝓝 0)) :
      Tendsto (fun r => r * interpolate t n p r) F (𝓝 0) := by
    have g := (c.const_mul (1 - t)).add (d.const_mul t)
    simp only [mul_zero, add_zero] at g
    exact g.congr (fun r => by unfold interpolate; ring)
  refine ⟨⟨i.1, by rw [i.2, a.unit, b.unit]; ring, k.1, ?_, ?_, ?_, e _ a.left b.left,
    e _ a.right b.right⟩, by rw [coneG, k.2, coneG, coneG]; ring⟩
  · exact fun r hr => add_nonneg (mul_nonneg x (a.nonneg r hr)) (mul_nonneg y (b.nonneg r hr))
  · intro r hr
    have q := cone_plane (Real.sqrt_nonneg _) (Real.sq_sqrt
      (show 0 ≤ l r ^ 2 + j r ^ 2 by positivity)) (b.nonneg r hr) (b.cone r hr)
    have d := q.trans (mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).mpr
      ⟨a.nonneg _ hr, a.cone r hr⟩) (b.nonneg r hr))
    unfold interpolate
    linarith only [mul_le_mul_of_nonneg_left d (show 0 ≤ 2 * (1 - t) * t by positivity),
      mul_le_mul_of_nonneg_left (a.cone _ hr) (sq_nonneg (1 - t)),
      mul_le_mul_of_nonneg_left (b.cone _ hr) (sq_nonneg t)]
  intro r hr
  refine (((a.slope r hr).const_mul (1 - t)).add ((b.slope r hr).const_mul t)).congr_deriv ?_
  unfold interpolate
  ring

theorem ConeDensity.weak_dual (a : ConeDensity m n l j) (h : MagneticWeight m M W) :
    coneG l ≤ weightedCount W n := by
  obtain ⟨A, u⟩ := h.2.2
  let F := fun r => 4 / 3 * (A r * n r)
  have endp {L : Filter ℝ} (p : ∀ᶠ r in L, 0 < r)
      (k : Tendsto (fun r => r * n r) L (𝓝 0)) : Tendsto F L (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds k ?_ ?_
    · filter_upwards [p] with r hr using mul_nonneg (by norm_num)
        (mul_nonneg (u _ hr).1.1 (a.nonneg r hr))
    filter_upwards [p] with r hr
    unfold F
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [(u r hr).1.2]) (a.nonneg _ hr)
  have i := a.prob.integrable.const_mul (1 / 2)
  have v := (i.add a.scalar).const_mul (4 / 3)
  simp only [Pi.add_apply] at v
  have k := h.int a.prob
  have w := ray_below (endp self_mem_nhdsWithin a.left) (endp (eventually_gt_atTop 0) a.right)
    (B := fun r => 4 / 3 * (1 / 2 * n r + l r) - W r * n r) (v.sub k) (by
      intro r hr
      obtain ⟨c, d, hd, hc, s, e⟩ := (u r hr).2
      refine ⟨_, (hd.mul (a.slope r hr)).const_mul _, ?_⟩
      have g := cone_plane hc s (a.nonneg r hr) (a.cone r hr)
      rw [e]
      simp only [div_eq_mul_inv] at g ⊢
      linarith only [g])
  rw [integral_sub v k, integral_const_mul, integral_add i a.scalar, integral_const_mul,
    a.unit, mul_one] at w
  exact sub_nonpos.mp w

end Zitter.BoundElectron
