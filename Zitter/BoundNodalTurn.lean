/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTurnRatio

/-!
# Phase and amplitude of the point-charge reference states
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem nodal_parts (h : Channel k 1 e (point z) (dUpper g v b) (dSmall g v s c))
    (hr : 0 < r) :
    (g / r - v) * (r + b) + 1 =
      -k * (r + b) / r - (1 + e - point z r) * (s * r - c) ∧
    (g / r - v) * (s * r - c) + s =
      (e - 1 - point z r) * (r + b) + k * (s * r - c) / r := by
  have u := (coulombFactor_slope g v hr).mul ((hasDerivAt_id' r).add_const b)
  have l := (coulombFactor_slope g v hr).mul (((hasDerivAt_id' r).const_mul s).sub_const c)
  have f := u.unique (h.upper r hr)
  have j := l.unique (h.lower r hr)
  simp only [dUpper, dSmall, mul_one] at f j
  constructor <;> apply mul_left_cancel₀ (coulombFactor_pos g v hr).ne'
  · linear_combination f
  · linear_combination j

theorem nodal_turn (h : Channel k 1 e (point z) (dUpper g v b) (dSmall g v s c))
    (hb : 0 < b) (hr : 0 < r) :
    let y := (s * r - c) / (r + b)
    let d := (r + b) ^ 2 + (s * r - c) ^ 2
    spinTurn k r y = (s * b + c) / d - (e - point z r) ∧
    spinLength k r y = g / r - v + ((1 + s ^ 2) * r + b - s * c) / d := by
  intro y d
  have i : 1 + y ^ 2 = d / (r + b) ^ 2 := by
    unfold y d
    field_simp
  obtain ⟨f,j⟩ := nodal_parts h hr
  have dp : 0 < d := by unfold d; positivity
  unfold spinTurn spinLength
  rw [i]
  unfold y
  clear i y
  constructor
  · apply mul_left_cancel₀ dp.ne'
    unfold d
    linear_combination (norm := (field_simp; ring)) (s * r - c) * f - (r + b) * j
  apply mul_left_cancel₀ dp.ne'
  unfold d
  linear_combination (norm := (field_simp; ring)) -(r + b) * f - (s * r - c) * j

theorem circular_turn (n : ℝ) (ha : 0 < s) (hu : s < 1) (hr : 0 < r) :
    spinTurn (-n) r (ratio s) = -(root s - point (n * s) r) ∧
    spinLength (-n) r (ratio s) = n * root s / r - s := by
  unfold spinTurn spinLength point
  constructor <;> field_simp
  · linear_combination n * ratio_double ha hu + r * ratio_balance ha hu
  linear_combination r * ratio_double ha hu - n * ratio_balance ha hu

end Zitter.BoundElectron
