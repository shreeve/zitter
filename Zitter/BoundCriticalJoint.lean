/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCriticalContinuous

/-!
# Joint evaluation of the distinguished phase with moving energy and radius
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


theorem Electric.trial_limit {l : Filter ℝ} (v : Electric z V Z)
    (hk : k ≤ -1 ∨ 1 ≤ k) (p : e ≤ 1) (hr : 0 < r)
    (u : Tendsto F l (𝓝 e)) (b : ∀ᶠ x in l, F x ≤ 1) (w : Tendsto G l (𝓝 r)) :
    Tendsto (fun x => trial k (F x) V (G x)) l (𝓝 (trial k e V r)) := by
  let a := min e 0 - 1
  have y : a < e := (sub_lt_self _ one_pos).trans_le (min_le_left _ _)
  have z₀ : a ≤ 0 := (sub_le_self _ zero_le_one).trans (min_le_right _ _)
  have s : Tendsto F l (𝓝[Icc a 1] e) := tendsto_nhdsWithin_iff.mpr
    ⟨u,((u.eventually (lt_mem_nhds y)).and b).mono (fun _ h => ⟨h.1.le,h.2⟩)⟩
  have t : Tendsto (fun x => trial k (F x) V r) l (𝓝 (trial k e V r)) :=
    ((v.trial_continuous hk z₀ hr) e ⟨y.le,p⟩).tendsto.comp s
  let K := 2 + 2 * |k| / (r / 2)
  have j := (((w.sub_const r).abs.const_mul (2 * K + 1)).rexp).mul
    (((t.sub_const (trial k e V r)).pow 2).add ((u.sub_const e).abs.pow 2))
  simp only [sub_self,abs_zero,mul_zero,exp_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,add_zero] at j
  have q : Tendsto (fun x => (trial k (F x) V (G x) - trial k e V (G x)) ^ 2) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds j
      (Eventually.of_forall (fun _ => sq_nonneg _)) ?_
    filter_upwards [b,w.eventually (lt_mem_nhds (half_lt_self hr))] with x hx i
    exact phase_stability (half_pos hr) (half_lt_self hr) i
      (v.trial_spec hk hx).step (v.trial_spec hk p).step
  have d : Tendsto (fun x => trial k (F x) V (G x) - trial k e V (G x)) l (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using! q.sqrt
  simpa using! d.add (((v.trial_spec hk p).step r hr).continuousAt.tendsto.comp w)

end Zitter.BoundElectron.Parity
