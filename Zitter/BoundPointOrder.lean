/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundScreenOrder

/-!
# Coulomb intervals increase strictly with charge
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {Z q a₀ E₀ e₀ : ℝ} {W F G Y : ℝ → ℝ}

theorem point_energy_order (hk : k ≤ -1 ∨ 1 ≤ k)
    (hz : 0 < z) (h : z ≤ q) (hu : q < 1) :
    channelEnergy (singleShell q 0) k ≤ channelEnergy (singleShell z 0) k := by
  have t := single_total hz.le 0
  have d := single_total (hz.trans_le h).le 0
  refine (channel_order hk (by rw [d]; exact hz.trans_le h) (by rwa [d]) (by rwa [t])
    (by rw [t]; exact h.trans_lt hu) ?_).1
  intro r hr
  unfold singleShell
  rw [shells_atom _ (hz.trans_le h) hr, shells_atom _ hz hr]
  exact div_le_div_of_nonneg_right (neg_le_neg h) hr.le

theorem nodal_point_energy (hk : 1 ≤ k) (hz : 0 < z) (hu : z < 1)
    (hg : 0 < g) (hp : 0 < u)
    (a : g ^ 2 = k ^ 2 - z ^ 2) (d : u ^ 2 = k ^ 2 + 1 + 2 * g) :
    channelEnergy (singleShell z 0) k = (g + 1) / u := by
  have y := (spinOrbit_point hk hz hu).1
  have n : 1 ≤ k + 1 := by linarith
  rw [spinOrbitGap,circular_point_energy n hz hu,pointGap] at y
  simp only [← a,← d,Real.sqrt_sq hg.le,Real.sqrt_sq hp.le] at y
  linarith only [y]

theorem pointGap_increasing (hk : 1 ≤ k) (hz : 0 < z) (h : z < q) (hu : q < 1) :
    pointGap z k < pointGap q k := by
  have zu := h.trans hu
  have qp := hz.trans h
  have kp := zero_lt_one.trans_le hk
  have n : 1 ≤ k + 1 := by linarith
  obtain ⟨g,u,hg,hp,a,d,b⟩ := pointGap_roots hk hz zu
  obtain ⟨G,U,i,j,f,l,t⟩ := pointGap_roots hk qp hu
  have v : G ≤ g := by nlinarith only [a,f,i,hg,pow_lt_pow_left₀ h hz.le (by decide : 2 ≠ 0)]
  have w : U ^ 2 ≤ u ^ 2 := by linarith only [d,l,v]
  have p := point_energy_order (Or.inr hk) hz h.le hu
  have y := point_energy_order (k := -(k+1)) (Or.inl (by linarith)) hz h.le hu
  rw [nodal_point_energy hk qp hu i j f l,nodal_point_energy hk hz zu hg hp a d] at p
  rw [circular_point_energy n qp hu,circular_point_energy n hz zu] at y
  have r := root_pos (div_pos qp (zero_lt_one.trans_le n))
    ((div_lt_one (zero_lt_one.trans_le n)).mpr (hu.trans_le n))
  have o := mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_right (add_le_add_right v k) (sq_nonneg (k+1)))
      w (sq_nonneg U) (by positivity))
    (add_le_add y p) (by positivity) (by positivity)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤
    ((k + G) * (k + 1) ^ 2 * U ^ 2) * (root (q / (k + 1)) + (G + 1) / U) by positivity)
  have m := mul_le_mul_of_nonneg_left o (spinOrbit_point hk hz zu).2.le
  exact m.trans_lt (by rw [b,t]; gcongr)

end Zitter.BoundElectron
