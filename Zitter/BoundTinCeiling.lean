/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundGapBox

/-!
# A shape-independent upper bound for the static muonic tin 3d interval
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {M d δ : ℝ}

/-- Muon rest energy and energies in keV. -/
theorem tin_d_point (hz : z ∈ Icc 0.3648676 0.3648677)
    (hm : M ∈ Icc 105658 105659) :
    M * pointGap z 2 ∈ Ioo 5.9162 5.9167 := by
  have p : 0 < z := by linarith only [hz.1]
  have q : z < 1 := by linarith only [hz.2]
  obtain ⟨f,g,u,hg,hp,a,b,i,c,_⟩ := sn_d_parameters hz
  have j : u ^ 2 ∈ Icc 8.9328 8.933 :=
    ⟨by linarith only [b,i.1],by linarith only [b,i.2]⟩
  have l := pow_le_pow_left₀ (by norm_num) hz.1 2
  have m : root (z / 3) ≤ 0.9925765 := by
    have k := root_sq (a := z / 3) (by positivity) (by linarith)
    have r := root_pos (a := z / 3) (by positivity) (by linarith)
    nlinarith only [k,r,l]
  have o : root (z / (2 + 1)) + (g + 1) / u ∈ Icc 1.98507642 1.98509694 := by
    rw [show (2 : ℝ) + 1 = 3 by norm_num]
    exact ⟨by linarith only [c.1,f],by linarith only [c.2,m]⟩
  have v := gap_product_box 2 (by norm_num) i j o (by norm_num) (by norm_num) (by norm_num)
  refine pointGap_box (by norm_num) p q (zero_lt_one.trans hg) hp (by linarith only [a])
    (by linarith only [b]) v (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · have y := mul_le_mul hm.1 (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hz.1 4) two_pos.le) (by norm_num)
      (by linarith only [hm.1])
    linarith only [y]
  have y := mul_le_mul hm.2 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le hz.2 4)
    two_pos.le) (by positivity) (by norm_num)
  linarith only [y]

/-- The four theoretical energies of Table I require a positive net
contribution outside static electrostatics for every positive spherical
source, without a radius hypothesis. Rounding the four entries by
0.005 keV each can weaken this by at most 0.020 keV. -/
theorem tin_d_ceiling (hz : μ.real univ ∈ Icc 0.3648676 0.3648677)
    (hm : M ∈ Icc 105658 105659) :
    M * spinOrbitGap μ 2 < 5.9167 ∧
    (5.970 ≤ M * spinOrbitGap μ 2 + δ → 0.0533 < δ) ∧
    (5.950 ≤ M * spinOrbitGap μ 2 + δ → 0.0333 < δ) := by
  have j := (spinOrbit_extremum (k := 2) (by norm_num) (μ := μ) (by linarith only [hz.1])
    (by linarith only [hz.2])).1.2
  have y := (mul_le_mul_of_nonneg_left j (by linarith only [hm.1] : 0 ≤ M)).trans_lt
    (tin_d_point hz hm).2
  exact ⟨y,fun i => by linarith only [y,i],fun i => by linarith only [y,i]⟩

end Zitter.BoundElectron
