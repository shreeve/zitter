/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTurnSafe

/-!
# A common phase displacement for two different angular channels
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {G F Y W : ℝ → ℝ} {E₀ : ℝ}

/-- Apply to a second channel the same rotation that takes its partner's
Coulomb ratio t to the actual ratio F. The potential cancels out of the
error. Here G is the reference ratio for the second channel. -/
theorem shift_slope (hrf : HasDerivAt F
      ((1 + F r ^ 2) * (E - V r + spinTurn n r (F r))) r)
    (hrg : HasDerivAt G ((1 + G r ^ 2) * (e - W r + spinTurn k r (G r))) r)
    (b : spinTurn n r t = -(E₀ - W r))
    (p : 0 < 1 + t * F r) (q : 0 < 1 + G r * turnRatio t (F r)) :
    let R := fun x => turnRatio (G x) (turnRatio t (F x))
    let H := spinTurn n r (F r) - spinTurn k r (R r) -
      (spinTurn n r t - spinTurn k r (G r))
    HasDerivAt R ((1 + R r ^ 2) * (E - (E₀ - e) - V r + spinTurn k r (R r) + H)) r := by
  intro R H
  have a : HasDerivAt (fun _ : ℝ => t) ((1 + t ^ 2) * 0) r := by
    rw [mul_zero]
    exact hasDerivAt_const _ _
  have j := turnRatio_slope a hrf p
  refine (turnRatio_slope hrg j q).congr_deriv ?_
  unfold H R
  rw [b]
  ring

theorem shift_positive (i : x ∈ Icc 0 t) (j : 0 < 1 + y * turnRatio t x)
    (f : spinTurn n r t ≤ spinTurn k r y)
    (g : spinLength k r y < spinLength n r t) :
    let H := spinTurn n r x - spinTurn k r (turnRatio y (turnRatio t x)) -
      (spinTurn n r t - spinTurn k r y)
    0 ≤ H ∧ (H = 0 → x = t) := by
  obtain ⟨h,a,b⟩ := turnRatio_back i.1 i.2
  have d := turnRatio_order (show 0 < 1 + t * turnRatio t x from
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (i.1.trans i.2) h.1)) j h.1 f g
  dsimp only at d
  rw [a] at d
  exact ⟨sub_nonneg.mpr d.1, fun e => b (d.2 (sub_eq_zero.mp e).symm)⟩

end Zitter.BoundElectron
