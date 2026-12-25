/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPhaseCut

/-!
# Controlling the angle between the shooting endpoints
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k E e z r x y a b s t u : ℝ} {V F G P Q : ℝ → ℝ}

theorem phase_lower (ha : 0 < a) (ar : a ≤ r) (he : 0 ≤ E) (v : PhaseSource k V)
    (d : ∀ r, 0 < r → HasDerivAt F (phaseField k E V r (F r)) r)
    (i : F a = startAngle k) : startAngle k ≤ F r ∨
      (k < 0 ∧ E - 1 - V r ≤ 0) := by
  rcases le_or_gt (E - 1 - V r) 0 with y|y
  · by_cases h : k < 0
    · exact Or.inr ⟨h, y⟩
    left
    refine (phase_up ha ar d ?_).1 i.ge
    intro x hx
    rw [phaseField, startAngle, ite_eq_right h, show 2 * (-(π / 2)) = -π by ring,
      cos_neg, cos_pi, sin_neg, sin_pi]
    linarith only [he, v.nonpos (ha.trans_le hx.1)]
  left
  refine (phase_up ha ar d ?_).1 i.ge
  intro x hx
  have p := ha.trans_le hx.1
  by_cases h : k < 0
  · rw [phaseField, startAngle, ite_eq_left h, mul_zero, cos_zero, sin_zero]
    linarith only [y, v.potential p (ha.trans_le ar) hx.2]
  rw [phaseField, startAngle, ite_eq_right h, show 2 * (-(π / 2)) = -π by ring,
    cos_neg, cos_pi, sin_neg, sin_pi]
  linarith only [he, v.nonpos p]

theorem phase_outer (hr : 0 < r) (rb : r ≤ b) (v : PhaseSource k V)
    (d : ∀ r, 0 < r → HasDerivAt F (phaseField k E V r (F r)) r)
    (j : 0 ≤ F b) (u : E - 1 - V r ≤ 0) : 0 ≤ F r := by
  refine (phase_down hr rb d ?_).2 j
  intro x hx
  rw [phaseField, mul_zero, cos_zero, sin_zero]
  linarith only [u, v.potential hr (hr.trans_le hx.1) hx.1]

theorem phase_upper (ha : 0 < a) (ar : a ≤ r) (rb : r ≤ b) (he : 0 ≤ E) (v : PhaseSource k V)
    (d : ∀ r, 0 < r → HasDerivAt F (phaseField k E V r (F r)) r)
    (i : F a = startAngle k) (j : F b ≤ π / 4) : F r ≤ π / 4 := by
  have l := ha.trans_le ar
  rcases le_total (phaseField k E V r (π / 4)) 0 with y|y
  · apply (phase_down ha ar d ?_).1
    · exact i.le.trans ((start_range k).2.trans (by positivity))
    exact fun _ hx => (v.upper he (ha.trans_le hx.1) hx.2).1 y
  apply (phase_up l rb d ?_).2 j
  exact fun _ hx => (v.upper he l hx.1).2 y

end Zitter.BoundElectron
