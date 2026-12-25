/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundDProfile

/-!
# Coulomb energies and reference coefficients at tin charge
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k m z E e u v g b c s t r : ℝ} {V P Q A D : ℝ → ℝ}

theorem sn_d_parameters (hz : z ∈ Icc 0.3648676 0.3648677) :
    0.99257642 ≤ root (z / 3) ∧
    ∃ g u : ℝ, 1 < g ∧ 0 < u ∧ g ^ 2 = 4 - z ^ 2 ∧ u ^ 2 = 5 + 2 * g ∧
      g ∈ Icc 1.9664 1.9665 ∧ (g + 1) / u ∈ Icc 0.9925 0.99252044 ∧
      z / u ∈ Icc 0.122 0.1221 ∧ z / (u + g + 1) ∈ Icc 0.061 0.062 ∧
      dB z g u ∈ Icc 0.228 0.23 ∧ dC u ∈ Icc 2.48 2.49 := by
  have p : 0 < z := by linarith only [hz.1]
  have a := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.3648676) hz.1 2
  have b := pow_le_pow_left₀ p.le hz.2 2
  let g := √(4 - z ^ 2)
  let u := √(5 + 2 * g)
  have i : g ^ 2 = 4 - z ^ 2 := sq_sqrt (by linarith only [b])
  have j : 0 ≤ g := sqrt_nonneg _
  have l : 1.96643625 ≤ g := by
    apply (pow_le_pow_iff_left₀ (by norm_num) j (by decide : (2 : ℕ) ≠ 0)).mp
    linarith only [i, b]
  have t : g ≤ 1.96643628 := by
    apply (pow_le_pow_iff_left₀ j (by norm_num) (by decide : (2 : ℕ) ≠ 0)).mp
    linarith only [i, a]
  have k : u ^ 2 = 5 + 2 * g := sq_sqrt (by positivity)
  have d : 0 < u := sqrt_pos.mpr (by positivity)
  have f : 2.98879114 ≤ u := by
    apply (pow_le_pow_iff_left₀ (by norm_num) d.le (by decide : (2 : ℕ) ≠ 0)).mp
    linarith only [k, l]
  have w : u ≤ 2.98879116 := by
    apply (pow_le_pow_iff_left₀ d.le (by norm_num) (by decide : (2 : ℕ) ≠ 0)).mp
    linarith only [k, t]
  have y : dC u ∈ Icc 2.48 2.49 := by
    rw [dC, mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    exact ⟨by linarith only [k,l,w], by linarith only [k, f, t]⟩
  refine ⟨?_, g, u, by linarith only [l], d, i, k,
    ⟨by linarith only [l], by linarith only [t]⟩, ?_, ?_, ?_, ?_, y⟩
  · rw [root, Real.le_sqrt (by norm_num) (by linarith only [b])]
    linarith only [b]
  · rw [mem_Icc, le_div_iff₀ d, div_le_iff₀ d]
    exact ⟨by linarith only [l,w], by linarith only [t,f]⟩
  · rw [mem_Icc, le_div_iff₀ d, div_le_iff₀ d]
    exact ⟨by linarith only [hz.1,w], by linarith only [hz.2,f]⟩
  · rw [mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    exact ⟨by linarith only [t,w,hz.1], by linarith only [l,f,hz.2]⟩
  rw [dB, mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  exact ⟨by linarith only [t, mul_le_mul hz.1 y.1 (by norm_num) p.le], by
    linarith only [l, mul_le_mul hz.2 y.2 (by linarith only [y.1]) (by norm_num)]⟩

end Zitter.BoundElectron
