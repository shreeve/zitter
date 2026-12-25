/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPQuadratic

/-!
# Optimality at every admissible 2p binding
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem p_point_lower (hz : 0 < z) (hu : z < 1) :
    channelEnergy (singleShell z 0) 1 = √((1 + root z) / 2) := by
  have t := single_total hz.le 0
  have i : 0 < (singleShell z 0).real univ := by rwa [t]
  have j : (singleShell z 0).real univ < 1 := by rwa [t]
  have a := (channel_minimum (singleShell z 0) (k := 1) (by norm_num) i j).2.1
  have u := p_doublet i j
  have v := u.2.2.2.mpr (by rw [t])
  rw [circular_point_energy (by norm_num : (1 : ℝ) ≤ 2) hz hu,
    root_sq (by positivity) (by linarith only [hu])] at v
  have p := root_pos hz hu
  have h : 2 * channelEnergy (singleShell z 0) 1 ^ 2 - 1 = root z :=
    (pow_left_inj₀ (by linarith only [u.2.1]) p.le (by decide : (2 : ℕ) ≠ 0)).mp
      (by linarith only [v,root_sq hz hu])
  exact (pow_left_inj₀ a.1.le (Real.sqrt_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
    (by rw [Real.sq_sqrt (by positivity)]; linarith only [h])

/-- For every admissible lower level, the quartic bound gives the
achievable maximum for the higher level. -/
theorem p_match_lower (he : e ∈ Ioo (0 : ℝ) 1) (h : 1 < 2 * e ^ 2) :
    let z := root (2 * e ^ 2 - 1)
    z ∈ Ioo (0 : ℝ) 1 ∧ channelEnergy (singleShell z 0) 1 = e ∧
      channelEnergy (singleShell z 0) (-2) ^ 2 - e ^ 2 = (1 - e ^ 2) ^ 2 := by
  intro z
  have p := sub_pos.mpr h
  have q : 2 * e ^ 2 - 1 < 1 := by nlinarith only [he.1,he.2]
  have i : 0 < z := root_pos p q
  have j : z < 1 := root_lt_one p q
  have y : channelEnergy (singleShell z 0) 1 = e := by
    rw [p_point_lower i j,show root z = 2 * e ^ 2 - 1 from root_involution p q,
      show (1 + (2 * e ^ 2 - 1)) / 2 = e ^ 2 by ring, Real.sqrt_sq he.1.le]
  have t := single_total i.le 0
  have v := p_doublet (μ := singleShell z 0) (by rwa [t]) (by rwa [t])
  have w := v.2.2.2.mpr (by rw [t])
  rw [y] at w
  exact ⟨⟨i,j⟩,y,w⟩

/-- No smaller quadratic coefficient works, even restricting to points. -/
theorem p_quadratic_sharp (hc : c < 2) :
    ∃ z ∈ Ioo (0 : ℝ) 1, c * (1 - channelEnergy (singleShell z 0) 1) ^ 2 <
      spinOrbitGap (singleShell z 0) 1 := by
  obtain ⟨x,l,u⟩ := exists_between (max_lt (by norm_num : (0.75 : ℝ) < 1)
    (by linarith only [hc] : c / 2 < 1))
  obtain ⟨p,q⟩ := max_lt_iff.mp l
  have t : 0 < x := by linarith only [p]
  obtain ⟨i,j,_⟩ := p_match_lower ⟨t,u⟩ (by nlinarith only [p])
  refine ⟨_,i,?_⟩
  have w := p_quadratic_point i.1 i.2
  rw [j] at w ⊢
  have y : 2 * c ≤ (1 + x) ^ 2 := by nlinarith only [q,sq_nonneg (1-x)]
  linarith only [w,mul_le_mul_of_nonneg_right y (sq_nonneg (1-x))]

end Zitter.BoundElectron
