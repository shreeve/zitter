/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaLaw

/-!
# Continuity in the screening length without differentiating an eigenvalue
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}


theorem Electric.near_one (v : Electric z V Z) (hk : k ≤ -1 ∨ 1 ≤ k) (hr : 0 < r) :
    ContinuousAt (fun e => trial k e V r) 1 :=
  (v.wide_continuous hk (show (-1 : ℝ) ≤ 0 by norm_num) hr).continuousAt
    (Icc_mem_nhds (by norm_num) (by norm_num))

theorem Cloud.limit (h : Cloud z B C) (hk : k ≤ -1 ∨ 1 ≤ k) (hd : 0 < d) (hr : 0 < r) :
    ContinuousAt (fun b => trial k 1 (B b) r) d := by
  have v := h.electric hd
  let f := fun b : ℝ => |z / d - z / b|
  have m : Tendsto f (𝓝 d) (𝓝 0) := by
    have y : ContinuousAt f d := by unfold f; fun_prop (disch := positivity)
    simpa [f] using! y.tendsto
  have t := v.near_one hk hr
  have y : ∀ᶠ b in 𝓝 d, 0 < b ∧ f b < 1 :=
    (eventually_mem_set.mpr (lt_mem_nhds hd)).and (m.eventually (gt_mem_nhds one_pos))
  have i : Tendsto (fun b => 1 - f b) (𝓝 d) (𝓝 1) := by simpa using! m.const_sub 1
  have j : Tendsto (fun b => 1 + f b) (𝓝 d) (𝓝 1) := by simpa using! m.const_add 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (t.tendsto.comp i) (t.tendsto.comp j)
  · filter_upwards [y] with b hb
    apply (v.trial_spec hk (sub_le_self 1 (abs_nonneg (z / d - z / b)))).local_order
      ((h.electric hb.1).trial_spec hk le_rfl) _ hr
    intro s hs
    linarith only [(abs_le.mp (h.lip hd hb.1 hs.1)).2]
  filter_upwards [y] with b hb
  have a : 1 + f b ∈ Icc (-1) (1 - -1) :=
    ⟨by linarith only [show 0 ≤ f b from abs_nonneg _],by linarith only [hb.2]⟩
  apply ((h.electric hb.1).trial_spec hk le_rfl).local_order
    (v.trial_wide hk (by norm_num) a) _ hr
  intro s hs
  unfold f
  linarith only [(abs_le.mp (h.lip hd hb.1 hs.1)).1]

theorem Cloud.nearby (h : Cloud z B C) (hk : k ≤ -1 ∨ 1 ≤ k)
    (hd : 0 < d) (w : Binds k n (B d)) :
    ∃ b, 0 < b ∧ b < d ∧ Binds k n (B b) := by
  obtain ⟨r,hr,i⟩ := ((h.electric hd).test hk n).mp w
  have a := (h.limit hk hd hr).eventually (lt_mem_nhds i)
  obtain ⟨b,hb,t⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hd)).and
    (a.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨b,hb.1,hb.2,((h.electric hb.1).test hk n).mpr ⟨r,hr,t⟩⟩

end Zitter.BoundElectron.Parity
