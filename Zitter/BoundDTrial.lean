/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundChannelTrial

/-!
# A nonperturbative upper bound for the lower 3d level
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k m z E e u v g b c s t r : ℝ} {V P Q A D : ℝ → ℝ}

theorem Channel.d_trial_limit (h : Channel 2 1 E V P Q) (a : Regular P Q)
    (he : 0 < E) (w : Source V) (p : ∀ x, 0 < x → 0 < P x)
    {l : Filter ℝ} (v : ∀ᶠ x in l, 0 < x)
    (i : Tendsto A l (𝓝 0)) (j : Tendsto D l (𝓝 0))
    (b : Tendsto (fun x => A x ^ 2 / x) l (𝓝 0)) :
    Tendsto (fun x => Q x / P x * A x ^ 2 - A x * D x) l (𝓝 0) := by
  have k : Tendsto (fun x => Q x / P x * A x ^ 2) l (𝓝 0) := by
    have z : Tendsto (fun x => A x ^ 2) l (𝓝 0) := by simpa using i.pow 2
    have y : Tendsto (fun x => -2 * A x ^ 2 - 6 * (A x ^ 2 / x)) l (𝓝 0) := by
      simpa using! (z.const_mul (-2)).sub (b.const_mul 6)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' y z ?_ ?_
    · filter_upwards [v] with x hx
      refine le_trans (b := -(2 + 6 / x) * A x ^ 2) (le_of_eq (by ring)) ?_
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (p x hx)).mpr (h.d_lower a he w p hx))
        (sq_nonneg _)
    filter_upwards [v] with x hx using mul_le_of_le_one_left (sq_nonneg _)
      ((div_le_one (p x hx)).mpr (h.d_upper a he w p hx))
  simpa using! k.sub (i.mul j)

/-- Trial bounds on each side can be integrated separately. K can change
sign, W bounds the full finite-size term including the denominator change. -/
theorem Channel.d_trial (h : Channel 2 1 E V P Q) (a : Regular P Q)
    (p : ∀ x, 0 < x → 0 < P x) (f : Channel 2 1 e (point z) A D)
    (u : Regular A D) (b : Tendsto (fun x => A x ^ 2 / x) (𝓝[>] 0) (𝓝 0))
    (he : 0 < e) (j : e ≤ E) (w : Source V) (v : ∀ x, 0 < x → point z x ≤ V x)
    {K W : ℝ → ℝ} (i : IntegrableOn K (Ioi 0)) (d : IntegrableOn W (Ioi 0))
    (q : ∀ x, 0 < x → K x ≤ A x ^ 2)
    (t : ∀ x, 0 < x → (V x - point z x) *
      (A x ^ 2 + (1 + z / x / (1 + e)) * D x ^ 2) ≤ W x) :
    (E - e) * (∫ x in Ioi (0 : ℝ), K x) ≤ ∫ x in Ioi (0 : ℝ), W x := by
  have y : Tendsto (fun x => A x ^ 2 / x) atTop (𝓝 0) :=
    (u.rightP.pow 2).div_atTop tendsto_id
  apply sub_nonpos.mp
  rw [← integral_const_mul, ← integral_sub (i.integrable.const_mul _) d]
  refine ray_below
    (h.d_trial_limit a (he.trans_le j) w p self_mem_nhdsWithin u.leftP u.leftQ b)
    (h.d_trial_limit a (he.trans_le j) w p (eventually_gt_atTop _) u.rightP u.rightQ y)
    ((i.integrable.const_mul _).sub d) ?_
  intro x hx
  obtain ⟨r, l, g⟩ := h.trial_bound f he j hx (p x hx) ⟨v x hx, w.nonpos hx⟩
  exact ⟨r, l, le_trans (sub_le_sub (mul_le_mul_of_nonneg_left (q x hx) (sub_nonneg.mpr j))
    (t x hx)) g⟩

end Zitter.BoundElectron
