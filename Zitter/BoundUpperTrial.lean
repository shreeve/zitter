/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundLineRigidity

/-!
# An upper spectral bound from a displaced phase
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {Z q a₀ E₀ e₀ : ℝ} {W F G Y : ℝ → ℝ}

variable {H : ℝ → ℝ}

/-- If the trial ratio has a nonpositive angular error, a comparison
in the *upper* direction needs additional endpoint control. The two
eventual inequalities specify it explicitly. -/
theorem Channel.reverse_trial (h : Channel k 1 e V P Q) (l : Regular P Q)
    (p : ∀ r, 0 < r → 0 < P r) (g : ContinuousOn V (Ioi 0))
    (d : ∀ r, 0 < r → HasDerivAt Y
      ((1 + Y r ^ 2) * (e₀ - V r + spinTurn k r (Y r) + H r)) r)
    (u : ∀ r, 0 < r → |Y r| ≤ a) (w : ∀ r, 0 < r → H r ≤ 0)
    (i : ∀ᶠ r in 𝓝[>] 0, k / r + (1 + e - V r) * Y r ≤ 0)
    (j : ∀ᶠ r in atTop, 0 ≤ k / r + (1 + e - V r) * Y r) :
    e ≤ e₀ ∧ (e = e₀ → ∀ r, 0 < r → H r = 0) := by
  rcases lt_or_ge e e₀ with t|t
  · exact ⟨t.le,fun v => False.elim (t.ne v)⟩
  let C := fun r => k / r + (1 + e - V r) * Y r
  let B := fun r => (e - e₀ - H r) * (1 + Y r ^ 2) * P r
  let F := fun r => Q r - Y r * P r
  have endpt {L : Filter ℝ} (v : ∀ᶠ r in L, 0 < r)
      (t₀ : Tendsto P L (𝓝 0)) (t₁ : Tendsto Q L (𝓝 0)) : Tendsto F L (𝓝 0) := by
    have y : Tendsto (fun x => Y x * P x) L (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun x => a * |P x|) ?_
        (by simpa using! t₀.abs.const_mul a)
      filter_upwards [v] with x hx
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (u x hx) (abs_nonneg _)
    simpa only [F,sub_zero] using! t₁.sub y
  have a₁ (r : ℝ) (hr : 0 < r) : HasDerivAt F (C r * F r + B r) r := by
    refine (h.line_step hr (d r hr)).congr_deriv ?_
    unfold F C B spinTurn
    rw [mul_add (1 + _ ^ 2),mul_add (1 + _ ^ 2),mul_div_cancel₀ _ (by positivity :
      1 + Y r ^ 2 ≠ 0)]
    ring
  have c : ContinuousOn C (Ioi 0) := by
    have v : ContinuousOn Y (Ioi 0) := fun _ hr => (d _ hr).continuousAt.continuousWithinAt
    unfold C
    fun_prop (disch := intro x hx; exact (mem_Ioi.mp hx).ne')
  have v := line_rigidity (endpt self_mem_nhdsWithin l.leftP l.leftQ)
    (endpt (eventually_gt_atTop 0) l.rightP l.rightQ) a₁ c i j
    (fun r hr => mul_nonneg (mul_nonneg (by linarith only [w r hr,t]) (by positivity)) (p r hr).le)
  have z (r : ℝ) (hr : 0 < r) : e - e₀ - H r = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp (v r hr)).resolve_right (p r hr).ne')).resolve_right
      (by positivity)
  exact ⟨by linarith only [z 1 one_pos,w 1 one_pos],fun m r hr => by linarith only [z r hr,m]⟩

end Zitter.BoundElectron
