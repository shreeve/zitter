/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParitySpinOrder

/-!
# A spin tie is impossible in an attractive field with a Coulomb tail
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


theorem flat_after (c : ContinuousOn F (Ioi 0))
    (d : ∀ x, 0 < x → HasDerivWithinAt F (G x) (Ici x) x)
    (t : Tendsto F atTop (𝓝 0)) (hr : 0 < r) (p : 0 ≤ F r)
    (q : ∀ x, r ≤ x → 0 ≤ G x) : G r ≤ 0 := by
  by_contra! a
  obtain ⟨x,hx,b⟩ := right_fall (d r hr).neg (neg_lt_zero.mpr a) (lt_add_one r)
  have j : F x ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds t
    filter_upwards [eventually_ge_atTop x] with y hy
    exact right_segment hy (c.mono (fun _ hz => (hr.trans hx.1).trans_le hz.1))
      (fun _ hz => d _ ((hr.trans hx.1).trans_le hz.1))
      (fun _ hz => q _ (hx.1.le.trans hz.1))
  exact (neg_lt_neg_iff.mp b).not_ge (j.trans p)

theorem SpinPair.tie_sign (h : SpinPair k e V F G) (v : Electric z V Z) (hr : 0 < r)
    (p : 0 < cos (G r) * cos (F r)) (a : -π < G r - F r) : 0 ≤ spin k e V F G r := by
  rcases le_or_gt 0 (G r - F r) with j|j
  · exact h.sign v hr j (fun _ hx => (h.below v hx.1).le)
  rw [spin_eq]
  refine mul_nonneg (radiusProduct_pos _ _ _ _).le (sub_nonneg.mpr ?_)
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans (v.one h.energy.1 hr))
    (sin_neg_of_neg_of_neg_pi_lt j a).le)
    (div_nonneg (mul_nonneg (by linarith only [h.index]) p.le) hr.le)

end Zitter.BoundElectron.Parity
