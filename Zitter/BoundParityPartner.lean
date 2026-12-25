/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityNeutral
import Zitter.BoundParityOrderAll

/-!
# A bound positive-index level forces the lower, opposite-parity partner to exist
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {n : ℕ}

theorem Pair.no_missing (h : Pair k e V F G) (v : Electric z V Z)
    (f : Mode k n e V F) (m : AntitoneOn Z (Ioi 0))
    (b : ∀ᶠ x in atTop, G x ≤ (↑(n + 1 : ℕ) : ℝ) * π) : False := by
  have j : MonotoneOn (fun x => -1 * Z x) (Ioi 0) := by simpa using m.neg
  have a := half_pos (edge_bounds f.energy).1
  have u : π - edge e / 2 < π := sub_lt_self _ a
  have t : edge e / 2 + n * π < edge e + n * π := by linarith only [a]
  have q : ∀ᶠ r in atTop, G r - F r ∈ Ioo 0 (π - edge e / 2) := by
    filter_upwards [eventually_gt_atTop 0,b,f.far.eventually (lt_mem_nhds t)] with r hr l p
    push_cast at l
    exact ⟨(arctan_pos.mpr (div_pos h.pos hr)).trans (sub_pos.mp (h.ahead hr)),
      by linarith only [l,p]⟩
  have w (r : ℝ) (hr : 0 < r) : response k F G r < 0 :=
    h.trapped (by
      filter_upwards [q,eventually_gt_atTop 0] with s i hs
      exact (sub_lt_self _ (arctan_pos.mpr (div_pos h.pos hs))).trans (i.2.trans u)) hr
  have p (r : ℝ) (hr : 0 < r) : 0 ≤ flux k e V Z F G r := by
    simpa using h.sign v j hr (fun _ hx => (w _ hx.1).le)
  exact h.cannot_close f v w (squeeze_phase u q (fun _ hy => f.squeeze v h.pos p hy))

/-- This implication survives complete screening. The upper energy
alone is an input, and the lower state is constructed in the proof. -/
theorem lower_parity (v : Electric z V Z) (m : AntitoneOn Z (Ioi 0))
    (w : ∃ r s, 0 < r ∧ r ≤ s ∧ Z s < Z r)
    (hk : 1 ≤ k) (f : Mode k n e V F) :
    ∃ E < e, ∃ G, Mode (-k) (n + 1) E V G := by
  obtain ⟨G,g⟩ := v.launch (.inl (neg_le_neg hk)) ⟨f.energy.1,f.energy.2.le⟩
  have h : Pair k e V F G := ⟨one_pos.trans_le hk,f.toShot,g⟩
  have a : ∃ E ≤ e, ∃ H, Mode (-k) (n + 1) E V H :=
    Classical.byContradiction (fun i => h.no_missing v f m (g.absent v f.energy i))
  obtain ⟨E,t,H,b⟩ := a
  obtain ⟨r,s,hr,j,d⟩ := w
  exact ⟨E,t.lt_of_ne (fun i => d.not_ge
    ((shield_order v m h.pos f b).2 i.symm r s hr j)),H,b⟩

end Zitter.BoundElectron.Parity
