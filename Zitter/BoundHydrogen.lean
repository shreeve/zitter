/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundGapBox

/-!
# The hydrogen 2p interval in MHz
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {M d νobs δ : ℝ}

/-- An outward-rounded input box around the 2022 CODATA entries.
d is inverse alpha. J is the electron rest energy in units of 10^-14 J.
The SI value of Planck's constant is used to get MHz. -/
theorem hydrogen_inputs {J : ℝ} (hd : d ∈ Icc 137.035999 137.036001)
    (hj : J ∈ Icc 8.18710578 8.18710580) :
    1 / d ∈ Icc 0.00729735246 0.00729735258 ∧
    J / 6.62607015 * 10 ^ 14 ∈ Icc 123558996000000 123558997000000 := by
  have p : 0 < d := by linarith only [hd.1]
  rw [mem_Icc, le_div_iff₀ p, div_le_iff₀ p, mem_Icc, div_mul_eq_mul_div,
    le_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]
  exact ⟨⟨by linarith only [hd.2],by linarith only [hd.1]⟩,
    by linarith only [hj.1],by linarith only [hj.2]⟩

theorem hydrogen_point (hz : z ∈ Icc 0.00729735246 0.00729735258)
    (hm : M ∈ Icc 123558996000000 123558997000000) :
    M * pointGap z 1 ∈ Ioo 10949.647 10949.649 := by
  have p : 0 < z := by linarith only [hz.1]
  have q : z < 1 := by linarith only [hz.2]
  obtain ⟨g,u,hg,hp,a,b,_⟩ := pointGap_roots le_rfl p q
  have l := pow_le_pow_left₀ (by norm_num) hz.1 2
  have w := pow_le_pow_left₀ p.le hz.2 2
  have f : g ∈ Icc 0.99997337 0.99997338 :=
    ⟨by nlinarith only [a,hg,w],by nlinarith only [a,hg,l]⟩
  have j : u ^ 2 ∈ Icc 3.99994674 3.99994676 :=
    ⟨by linarith only [b,f.1],by linarith only [b,f.2]⟩
  have t : u ∈ Icc 1.99998668 1.9999867 :=
    ⟨by nlinarith only [j.1,hp],by nlinarith only [j.2,hp]⟩
  have c : (g + 1) / u ∈ Icc 0.999993334 0.999993351 := by
    rw [mem_Icc, le_div_iff₀ hp, div_le_iff₀ hp]
    exact ⟨by linarith only [t.2,f.1],by linarith only [t.1,f.2]⟩
  have i : root (z / (1 + 1)) ∈ Icc 0.99999334 0.99999335 := by
    have k := root_sq (a := z / (1 + 1)) (by positivity) (by linarith)
    have r := root_pos (a := z / (1 + 1)) (by positivity) (by linarith)
    exact ⟨by nlinarith only [k,r,w],by nlinarith only [k,r,l]⟩
  have o : root (z / (1 + 1)) + (g + 1) / u ∈ Icc 1.999986674 1.999986701 :=
    ⟨by linarith only [c.1,i.1],by linarith only [c.2,i.2]⟩
  have v := gap_product_box 1 le_rfl f j o (by norm_num) (by norm_num) (by norm_num)
  refine pointGap_box le_rfl p q hg hp a b v (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · have y := mul_le_mul hm.1 (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hz.1 4) two_pos.le) (by norm_num)
      (by linarith only [hm.1])
    linarith only [y]
  have y := mul_le_mul hm.2 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le hz.2 4)
    two_pos.le) (by positivity) (by norm_num)
  linarith only [y]

/-- For arbitrary spherical positive proton charge. νobs and δ are in MHz.
We use the direct Baird et al. level-crossing result 10969.13(10).
The input interval is a deterministic box, with no confidence claim. -/
theorem hydrogen_excess (hz : μ.real univ ∈ Icc 0.00729735246 0.00729735258)
    (hm : M ∈ Icc 123558996000000 123558997000000)
    (a : νobs = M * spinOrbitGap μ 1 + δ) :
    M * spinOrbitGap μ 1 < 10949.649 ∧
    (10969.13 ≤ νobs → 19.481 < δ) ∧
    (10969.13 - 0.10 ≤ νobs → 19.381 < δ) ∧
    (10969.13 - 3 * 0.10 ≤ νobs → 19.181 < δ) := by
  have j := (spinOrbit_extremum le_rfl (μ := μ) (by linarith only [hz.1])
    (by linarith only [hz.2])).1.2
  have y := (mul_le_mul_of_nonneg_left j (by linarith only [hm.1] : 0 ≤ M)).trans_lt
    (hydrogen_point hz hm).2
  exact ⟨y,fun i => by linarith only [y,i,a],fun i => by linarith only [y,i,a],
    fun i => by linarith only [y,i,a]⟩

end Zitter.BoundElectron
