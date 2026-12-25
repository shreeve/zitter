/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundBarrier

/-!
# Confinement of the lower-to-upper component ratio
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m E z a b r t : ℝ} {V y : ℝ → ℝ}

theorem missing_over_radius (z : ℝ) (V : ℝ → ℝ) (hr : 0 < r) :
    V r - point z r = missing z V r / r := by
  unfold missing effective point
  field_simp
  ring

theorem perturbation_decreases (v : Source V)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0) :
    AntitoneOn (fun r => V r - point z r) (Ioi 0) := by
  intro r hr s hs rs
  dsimp only
  rw [missing_over_radius z V hs, missing_over_radius z V hr]
  exact (div_le_div_of_nonneg_right (show missing z V s ≤ missing z V r from
    sub_le_sub_left (v.charge hr hs rs) _) (mem_Ioi.mp hs).le).trans
    (div_le_div_of_nonneg_left (missing_strength hr (w r hr)).1 hr rs)

theorem shot_upper (m E : ℝ) (hz : 0 < z) (hu : z < 1) (hr : 0 < r)
    {x : ℝ} (a : ratio z ≤ x) (V : ℝ → ℝ) :
    shot m E z V r x = (1 + ratio z ^ 2) * (E - m * root z - (V r - point z r)) := by
  rw [shot, (trim_outside hz).2 a, ratioField, point]
  field_simp
  linear_combination ratio_double hz hu + m * r * ratio_balance hz hu

theorem shot_lower (m E : ℝ) (hz : 0 < z) {x : ℝ} (a : x ≤ 0) (V : ℝ → ℝ) (r : ℝ) :
    shot m E z V r x = E - m - V r := by
  simp [shot, ratioField, (trim_outside hz).1 a]

/-- No solution can exit the physical ratio interval and return.
This uses both orders of the spherical potential. -/
theorem trapped_between (hz : 0 < z) (hu : z < 1)
    (v : Source V) (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (dy : ∀ s, 0 < s → HasDerivAt y (shot m E z V s (y s)) s)
    (ha : 0 < a) (ht : t ∈ Icc a b)
    (i : y a ∈ Icc 0 (ratio z)) (j : y b ∈ Icc 0 (ratio z)) :
    y t ∈ Icc 0 (ratio z) := by
  constructor
  · apply neg_nonpos.mp
    refine no_excursion (g := fun r => -(E - m - V r)) (F := fun r => -y r)
      (D := fun r => -shot m E z V r (y r)) ha ht (fun _ h => (dy _ h).neg)
      (neg_nonpos.mpr i.1) (neg_nonpos.mpr j.1) ?_ ?_
    · intro r hr s hs rs
      exact neg_le_neg (sub_le_sub_left (v.potential hr hs rs) _)
    · intro r _ h
      rw [shot_lower m E hz (neg_pos.mp h).le]
  · apply sub_nonpos.mp
    refine no_excursion (g := fun r =>
      (1 + ratio z ^ 2) * (E - m * root z - (V r - point z r)))
      (F := fun r => y r - ratio z) (D := fun r => shot m E z V r (y r))
      ha ht (fun _ h => (dy _ h).sub_const _) (sub_nonpos.mpr i.2) (sub_nonpos.mpr j.2) ?_ ?_
    · intro r hr s hs rs
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (perturbation_decreases v w hr hs rs) _)
        (by positivity)
    · intro r hr h
      exact shot_upper m E hz hu hr (sub_pos.mp h).le V

theorem left_barrier (hz : 0 < z) (hu : z < 1)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (dy : ∀ s, 0 < s → HasDerivAt y (shot m (m * root z) z V s (y s)) s)
    (ha : 0 < a) (ab : a ≤ b) (i : y a ≤ ratio z) : y b ≤ ratio z := by
  apply sub_nonpos.mp
  refine no_entry (F := fun s => y s - ratio z)
    (D := fun s => shot m (m * root z) z V s (y s))
    ha ab (fun _ h => (dy _ h).sub_const _) (sub_nonpos.mpr i) ?_
  intro r hr h
  have p := ha.trans_le hr.1
  rw [shot_upper m _ hz hu p (sub_pos.mp h).le V]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [(w r p).1])

theorem right_barrier (hz : 0 < z) (v : Source V)
    (dy : ∀ s, 0 < s → HasDerivAt y (shot m m z V s (y s)) s)
    (ha : 0 < a) (ab : a ≤ b) (i : 0 ≤ y a) : 0 ≤ y b := by
  apply neg_nonpos.mp
  refine no_entry (F := fun s => -y s) (D := fun s => -shot m m z V s (y s))
    ha ab (fun _ h => (dy _ h).neg) (neg_nonpos.mpr i) ?_
  intro r hr h
  rw [shot_lower m m hz (neg_pos.mp h).le]
  linarith [v.nonpos (ha.trans_le hr.1)]

end Zitter.BoundElectron
