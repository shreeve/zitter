/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainEnds

/-!
# Orders that meet the extra crossings

For m = n+1 choose the integer j = floor(m/6). Apart from powers
ten and eleven this places a phase level between the two muon
test values at every m at least six. The tau test covers power ten.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Mixed
open Cut


variable {r b : ℝ} {n : ℕ}

theorem project_lt (p : 0 < r) (q : 0 < b)
    (e : r ^ 2 < b ^ 2 * (3.14159 ^ 2 + r ^ 2)) : project r < b := by
  rw [project,Real.sin_arctan,div_lt_iff₀ (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),div_pow]
  have h : 3.14159 ^ 2 < π^2 := by nlinarith [pi_gt_d6]
  field_simp
  nlinarith [mul_lt_mul_of_pos_left h (sq_pos_of_pos q)]

theorem lt_project (p : 0 < r) (q : 0 < b)
    (e : b ^ 2 * (3.14160 ^ 2 + r ^ 2) < r ^ 2) : b < project r := by
  rw [project,Real.sin_arctan,lt_div_iff₀ (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),div_pow]
  have h : π^2 < 3.14160 ^ 2 := by nlinarith [pi_pos,pi_lt_d6]
  field_simp
  nlinarith [mul_lt_mul_of_pos_left h (sq_pos_of_pos q)]

private theorem angle_bounds :
    0.866 ≤ Real.cos (π/6) ∧ Real.cos (π/9) ≤ 0.94 := by
  constructor
  · have a : (0.866:ℝ) ≤ Real.cos 0.5236 := by dyadic_interval [prec := 22]
    exact a.trans (strictAntiOn_cos.antitoneOn
      ⟨by positivity,by linarith [pi_pos]⟩ ⟨by norm_num,by linarith [pi_gt_d6]⟩
      (by linarith [pi_lt_d6]))
  have a : Real.cos 0.349 ≤ (0.94:ℝ) := by dyadic_interval [prec := 22]
  exact le_trans (strictAntiOn_cos.antitoneOn
    ⟨by norm_num,by linarith [pi_gt_d6]⟩ ⟨by positivity,by linarith [pi_pos]⟩
    (by linarith [pi_gt_d6])) a

/-- For 6 to 9 insertions and for every order from 12 onwards,
some level lies strictly inside the muon window. -/
theorem muon_level (h : 5 ≤ n) (g : n ≤ 8 ∨ 11 ≤ n) :
    ∃ c ∈ levels n, project 5.4 < c ∧ c < project 8.67 := by
  let k := (n+1)/6 - 1
  have a : 6*(k+1) ≤ n+1 := by unfold k; omega
  have b : n+1 ≤ 9*(k+1) := by unfold k; omega
  have p : 6*((k:ℝ)+1) ≤ (n:ℝ)+1 := by exact_mod_cast a
  have q : (n:ℝ)+1 ≤ 9*((k:ℝ)+1) := by exact_mod_cast b
  let t := ((k:ℝ)+1)*π/((n:ℝ)+1)
  have l : π/9 ≤ t := by
    unfold t
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left q pi_pos.le]
  have u : t ≤ π/6 := by
    unfold t
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left p pi_pos.le]
  have it : t ∈ Icc (0 : ℝ) π := ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  refine ⟨Real.cos t, Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),rfl⟩,?_,?_⟩
  · exact (project_lt (by norm_num : (0:ℝ) < 5.4) (by norm_num : (0:ℝ) < 0.866)
      (by norm_num)).trans_le (angle_bounds.1.trans
        (strictAntiOn_cos.antitoneOn it ⟨by positivity,by linarith [pi_pos]⟩ u))
  exact lt_of_le_of_lt ((strictAntiOn_cos.antitoneOn
    ⟨by positivity,by linarith [pi_pos]⟩ it l).trans angle_bounds.2)
    (lt_project (by norm_num) (by norm_num) (by norm_num))

theorem tau_level : ∃ c ∈ levels 9, project 9 < c ∧ c < project 9.72 := by
  have a : (0.95:ℝ) ≤ Real.cos 0.3142 := by dyadic_interval [prec := 22]
  have b : Real.cos 0.3141 ≤ (0.9512:ℝ) := by dyadic_interval [prec := 22]
  have it : π/10 ∈ Icc (0 : ℝ) π := ⟨by positivity,by linarith [pi_pos]⟩
  refine ⟨Real.cos (π/10), Finset.mem_image.mpr ⟨0,by simp,by norm_num⟩,?_,?_⟩
  · exact (project_lt (by norm_num : (0:ℝ) < 9) (by norm_num : (0:ℝ) < 0.95)
      (by norm_num)).trans_le (a.trans (strictAntiOn_cos.antitoneOn it
        ⟨by norm_num,by linarith [pi_gt_d6]⟩ (by linarith [pi_lt_d6])))
  exact lt_of_le_of_lt ((strictAntiOn_cos.antitoneOn
    ⟨by norm_num,by linarith [pi_gt_d6]⟩ it (by linarith [pi_gt_d6])).trans b)
    (lt_project (by norm_num) (by norm_num) (by norm_num))

end Mixed

end Zitter.BubbleChain
