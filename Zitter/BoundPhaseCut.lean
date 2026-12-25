/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPhaseThreshold

/-!
# The angular restriction at the inner end
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k E e z r x y a b s t u : ℝ} {V F G P Q : ℝ → ℝ}

/-- At the inner shooting boundary one starts along the upper component
for negative index, and along the negative lower component for positive index. -/
def startAngle (k : ℝ) := if k < 0 then 0 else -(π / 2)

theorem start_range (k : ℝ) : startAngle k ∈ Icc (-(π / 2)) 0 := by
  unfold startAngle
  split <;> constructor <;> linarith [pi_pos]

theorem start_turn (k x : ℝ) :
    k * sin (2 * (startAngle k + x)) = -|k| * sin (2 * x) ∧
    -k * cos (2 * (startAngle k + x)) = |k| * cos (2 * x) := by
  by_cases h : k < 0
  · simp [startAngle, h, abs_of_neg h]
  rw [startAngle, ite_eq_right h, show 2 * (-(π / 2) + x) = 2 * x - π by ring,
    sin_sub, cos_sub, sin_pi, cos_pi, abs_of_nonneg (le_of_not_gt h)]
  constructor <;> ring

theorem phase_zero (hk : k ≤ -1 ∨ 1 ≤ k) (hu : z < 1) (hr : 0 < r)
    (h : point z r ≤ V r) : phaseField k 0 V r (startAngle k + π / 4) ≤ 0 := by
  have u : 1 ≤ |k| := by rw [le_abs]; rcases hk with i|i <;> grind
  have t : cos (2 * (startAngle k + π / 4)) = 0 := by
    unfold startAngle
    split
    · rw [show 2 * (0 + π / 4) = π / 2 by ring, cos_pi_div_two]
    rw [show 2 * (-(π / 2) + π / 4) = -(π / 2) by ring, cos_neg, cos_pi_div_two]
  rw [phaseField, t, div_mul_eq_mul_div, (start_turn k _).1,
    show 2 * (π / 4) = π / 2 by ring, sin_pi_div_two, mul_one]
  have y : -|k| / r ≤ V r :=
    (div_le_div_of_nonneg_right (by linarith : -|k| ≤ -z) hr.le).trans h
  linarith only [y]

theorem phase_cut (hk : k ≤ -1 ∨ 1 ≤ k) (hu : z < 1) :
    ∃ c R : ℝ, 0 < c ∧ c < π / 4 ∧ 0 < R ∧ 2 * R + z ≤ |k| * sin (2 * c) := by
  have u : 1 ≤ |k| := by rw [le_abs]; rcases hk with i|i <;> grind
  have p : (0 : ℝ) < π / 4 := by positivity
  have h : Continuous (fun c : ℝ => |k| * sin (2 * c)) := by fun_prop
  have d : z < |k| * sin (2 * (π / 4)) := by
    rw [show 2 * (π / 4) = π / 2 by ring, sin_pi_div_two, mul_one]
    exact hu.trans_le u
  obtain ⟨c, i, j, y⟩ := ((show ∀ᶠ c in 𝓝[<] (π / 4), c < π / 4 from self_mem_nhdsWithin).and
    ((show ∀ᶠ c in 𝓝[<] (π / 4), 0 < c from mem_nhdsWithin_of_mem_nhds (lt_mem_nhds p)).and
      (h.continuousWithinAt.eventually (lt_mem_nhds d)))).exists
  change z < |k| * sin (2 * c) at y
  exact ⟨c, (|k| * sin (2 * c) - z) / 2, j, i, by linarith, by linarith⟩

theorem phase_near {R c : ℝ} (u : E ≤ 1) (hr : 0 < r) (j : r ≤ R)
    (w : point z r ≤ V r) (h : 2 * R + z ≤ |k| * sin (2 * c)) :
    phaseField k E V r (startAngle k + c) ≤ 0 := by
  rw [phaseField, div_mul_eq_mul_div, (start_turn k _).1]
  rw [point] at w
  field_simp at w ⊢
  linarith only [j, w, h, mul_le_mul_of_nonneg_left u hr.le,
    mul_le_mul_of_nonneg_left (neg_one_le_cos (2 * (startAngle k + c))) hr.le]

end Zitter.BoundElectron
