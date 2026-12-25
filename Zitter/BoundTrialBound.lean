/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTurnRatio

/-!
# A Riccati lower bound in any angular channel
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {Y H : ℝ → ℝ}

/-- A right-derivative version for electrostatic potentials that may have
a kink at any shell. H is an additive error in the angular velocity. -/
theorem Channel.trial_square (h : Channel k 1 e V P Q) (hr : 0 < r)
    (a : HasDerivWithinAt Y
      ((1 + Y r ^ 2) * (E - V r + spinTurn k r (Y r) + u)) (Ici r) r) :
    HasDerivWithinAt (fun x => P x * Q x - Y x * P x ^ 2)
      ((e - E - u) * (1 + Y r ^ 2) * P r ^ 2 -
        (1 + e - V r) * (Q r - Y r * P r) ^ 2) (Ici r) r := by
  refine (((h.upper r hr).mul (h.lower r hr)).hasDerivWithinAt.sub
    (a.mul ((h.upper r hr).pow 2).hasDerivWithinAt)).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  unfold spinTurn
  rw [mul_add (1 + _ ^ 2), mul_add (1 + _ ^ 2),
    mul_div_cancel₀ _ (by positivity : 1 + Y r ^ 2 ≠ 0)]
  ring

/-- A trial phase with nonnegative angular error gives a lower bound E.
A tie forces the error to vanish at every radius. -/
theorem Channel.trial_phase_of (h : Channel k 1 e V P Q) (l : Regular P Q)
    (v : ∀ r, 0 < r → V r ≤ 0) (he : -1 < e) (p : ∀ r, 0 < r → 0 < P r)
    (c : ContinuousOn Y (Ioi 0))
    (d : ∀ r, 0 < r → HasDerivWithinAt Y
      ((1 + Y r ^ 2) * (E - V r + spinTurn k r (Y r) + H r)) (Ici r) r)
    (a : ∀ r, 0 < r → 0 ≤ H r)
    (lo : Tendsto (fun r => Y r * P r ^ 2) (𝓝[>] 0) (𝓝 0))
    (hi : Tendsto (fun r => Y r * P r ^ 2) atTop (𝓝 0)) :
    E ≤ e ∧ (e = E → ∀ r, 0 < r → H r = 0) := by
  rcases lt_or_ge E e with t|t
  · exact ⟨t.le, fun x => False.elim (t.ne x.symm)⟩
  have j (r : ℝ) (hr : 0 < r) :
      0 ≤ (1 + e - V r) * (Q r - Y r * P r) ^ 2 :=
    mul_nonneg (by linarith only [he,v _ hr]) (sq_nonneg _)
  have w (r : ℝ) (hr : 0 < r) : e - E - H r ≤ 0 := by linarith only [t,a r hr]
  have b := right_rigidity
    (F := fun x => P x * Q x - Y x * P x ^ 2)
    (by simpa using! (l.leftP.mul l.leftQ).sub lo)
    (by simpa using! (l.rightP.mul l.rightQ).sub hi)
    (fun r hr => ((h.upper r hr).continuousAt.continuousWithinAt.mul
      (h.lower r hr).continuousAt.continuousWithinAt).sub ((c r hr).mul
        ((h.upper r hr).continuousAt.continuousWithinAt.pow 2)))
    (fun r hr => ⟨_, h.trial_square hr (d r hr), sub_nonpos.mpr
      ((mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (w r hr) (by positivity)) (sq_nonneg _)).trans (j r hr))⟩)
  have i (r : ℝ) (hr : 0 < r) : 0 ≤ e - E - H r := by
    have q := sub_eq_zero.mp (b r hr _ (h.trial_square hr (d r hr)))
    exact nonneg_of_mul_nonneg_left
      (nonneg_of_mul_nonneg_left ((j r hr).trans q.ge) (sq_pos_of_pos (p r hr))) (by positivity)
  refine ⟨by linarith only [i 1 one_pos, a 1 one_pos], ?_⟩
  intro _ r hr
  linarith only [i r hr, a r hr, t]

theorem Channel.trial_phase (h : Channel k 1 e V P Q) (l : Regular P Q)
    (v : Source V) (he : -1 < e) (p : ∀ r, 0 < r → 0 < P r)
    (c : ContinuousOn Y (Ioi 0))
    (d : ∀ r, 0 < r → HasDerivWithinAt Y
      ((1 + Y r ^ 2) * (E - V r + spinTurn k r (Y r) + H r)) (Ici r) r)
    (a : ∀ r, 0 < r → 0 ≤ H r)
    (lo : Tendsto (fun r => Y r * P r ^ 2) (𝓝[>] 0) (𝓝 0))
    (hi : Tendsto (fun r => Y r * P r ^ 2) atTop (𝓝 0)) :
    E ≤ e ∧ (e = E → ∀ r, 0 < r → H r = 0) := by
  exact h.trial_phase_of l (fun _ hr => v.nonpos hr) he p c d a lo hi

theorem trial_end {L : Filter ℝ} (p : Tendsto P L (𝓝 0))
    (b : ∀ᶠ r in L, |Y r| ≤ a) :
    Tendsto (fun r => Y r * P r ^ 2) L (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun r => a * P r ^ 2) ?_
    (by simpa using! (p.pow 2).const_mul a)
  filter_upwards [b] with r hr
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (P r))]
  exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)

end Zitter.BoundElectron
