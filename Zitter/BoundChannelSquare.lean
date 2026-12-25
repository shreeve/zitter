/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundChannelBarrier

/-!
# A comparison identity valid for both angular branches
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k E e z r x y a b s t u : ℝ} {V F G P Q : ℝ → ℝ}

variable {m : ℝ} {A D : ℝ → ℝ}

variable {W : ℝ → ℝ}

theorem Channel.index_square (h : Channel k m E V P Q) (g : Channel k m e W A D)
    (hr : 0 < r) (p : 0 < P r) :
    HasDerivAt (fun x => A x * D x - Q x / P x * A x ^ 2)
      ((e - E + V r - W r) * (1 + (Q r / P r) ^ 2) * A r ^ 2 -
        (m + e - W r) * (D r - Q r / P r * A r) ^ 2) r := by
  refine (((g.upper r hr).mul (g.lower r hr)).sub
    (((h.lower r hr).fun_div (h.upper r hr) p.ne').mul ((g.upper r hr).pow 2))).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

theorem Channel.square_end (h : Channel k m E V P Q) (l : Regular P Q)
    (hm : 0 < m) (he : 0 ≤ E) (v : Source V)
    (p : ∀ x, 0 < x → 0 < P x ∧ Q x ≤ P x ∧ (k < 0 → 0 ≤ Q x))
    {L : Filter ℝ} (u : ∀ᶠ x in L, 0 < x)
    (i : Tendsto A L (𝓝 0)) (j : Tendsto D L (𝓝 0))
    (t : 1 ≤ k → Tendsto (fun x => A x ^ 2 / angularScale m E V x) L (𝓝 0)) :
    Tendsto (fun x => A x * D x - Q x / P x * A x ^ 2) L (𝓝 0) := by
  have b : Tendsto (fun x => A x ^ 2) L (𝓝 0) := by simpa using i.pow 2
  have y : Tendsto (fun x => Q x / P x * A x ^ 2) L (𝓝 0) := by
    have w : ∀ᶠ x in L, Q x / P x * A x ^ 2 ≤ A x ^ 2 := by
      filter_upwards [u] with x hx
      exact mul_le_of_le_one_left (sq_nonneg _) ((div_le_one (p x hx).1).mpr (p x hx).2.1)
    rcases h.index with hk|hk
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b ?_ w
      filter_upwards [u] with x hx
      exact mul_nonneg (div_nonneg ((p x hx).2.2 (by linarith)) (p x hx).1.le) (sq_nonneg _)
    have a : Tendsto (fun x => -4 * A x ^ 2 - 4 * (1 + 2 * k) *
        (A x ^ 2 / angularScale m E V x)) L (𝓝 0) := by
      simpa using! (b.const_mul (-4)).sub ((t hk).const_mul (4 * (1 + 2 * k)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a b ?_ w
    filter_upwards [u] with x hx
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (h.ratio_barrier l hk hm he v (fun x hx => (p x hx).1) hx) (sq_nonneg _))
    exact le_of_eq (by ring)
  simpa using! (i.mul j).sub y

theorem Channel.square_start (g : Channel k m e W A D) (b : Regular A D)
    (he : -m < e) (u : e ≤ E) (w : Source W)
    (a : ∀ r, 0 < r → V r ≤ W r) (hk : 1 ≤ k) :
    Tendsto (fun x => A x ^ 2 / angularScale m E V x) (𝓝[>] 0) (𝓝 0) := by
  have p (x : ℝ) (hr : 0 < x) :
      0 < angularScale m E W x ∧ angularScale m E W x ≤ angularScale m E V x := by
    rw [angularScale_eq, angularScale_eq]
    exact ⟨mul_pos (by linarith only [he,u,w.nonpos hr]) hr,
      mul_le_mul_of_nonneg_right (by linarith only [a x hr]) hr.le⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (g.origin_bound b w hk he u) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_nonneg (sq_nonneg _) ((p x hx).1.le.trans (p x hx).2)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact div_le_div_of_nonneg_left (sq_nonneg _) (p x hx).1 (p x hx).2

end Zitter.BoundElectron
