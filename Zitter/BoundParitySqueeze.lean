/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParitySame

/-!
# A nonnegative far current squeezes the angular difference
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {n : ℕ}

theorem Mode.final_sine (f : Mode k n e V F) :
    Tendsto (fun r => sin (2 * F r)) atTop (𝓝 (sin (2 * edge e))) := by
  have t := (continuous_sin.tendsto _).comp (f.far.const_mul 2)
  rw [show 2 * (edge e + (n : ℝ) * π) = 2 * edge e + n * (2 * π) by ring,
    sin_add_nat_mul_two_pi] at t
  exact t

theorem Mode.correction (f : Mode k n e V F) (v : Electric z V Z) :
    Tendsto (fun r => cos (2 * F r) - e + V r + Z r / r) atTop (𝓝 0) := by
  have t := (continuous_cos.tendsto _).comp (f.far.const_mul 2)
  rw [show 2 * (edge e + (n : ℝ) * π) = 2 * edge e + n * (2 * π) by ring,
    cos_add_nat_mul_two_pi,edge_cos f.energy] at t
  have s : Tendsto (fun x => Z x / x) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := z)).div_atTop tendsto_id) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with r hr using div_nonneg (v.field _ hr).1 hr.le
    filter_upwards [eventually_gt_atTop 0] with r hr using
      div_le_div_of_nonneg_right (v.field _ hr).2 hr.le
  simpa using! ((t.sub_const e).add v.vanish).add s

theorem flux_ineq (p : 0 ≤ flux k e V Z F G r) :
    (Z r / k + sin (2 * F r)) * sin (G r - F r) ≤
      (cos (2 * F r) - e + V r + Z r / r) * cos (G r - F r) := by
  rw [flux_eq,wedge_eq,overlap_eq] at p
  apply le_of_mul_le_mul_left _ (product_pos k F G r)
  linarith only [p]

theorem Mode.squeeze (f : Mode k n e V F) (v : Electric z V Z) (hk : 0 < k)
    (p : ∀ r, 0 < r → 0 ≤ flux k e V Z F G r) (hy : 0 < y) :
    ∀ᶠ r in atTop, sin (G r - F r) < y := by
  have i := edge_sin f.energy
  have j := small_product (f.correction v) (G := fun r => cos (G r - F r))
    (Eventually.of_forall (fun _ => abs_cos_le_one _))
  filter_upwards [eventually_gt_atTop 0,f.final_sine.eventually (lt_mem_nhds (half_lt_self i)),
    j.eventually (gt_mem_nhds (mul_pos (half_pos i) hy))] with r hr a b
  by_contra! q
  have d := le_add_of_nonneg_left (a := sin (2 * F r)) (div_nonneg (v.field _ hr).1 hk.le)
  exact b.not_ge ((mul_le_mul (a.le.trans d) q hy.le
    ((half_pos i).le.trans (a.le.trans d))).trans (flux_ineq (p _ hr)))

theorem squeeze_phase (t : x < π) (a : ∀ᶠ r in atTop, F r ∈ Ioo 0 x)
    (w : ∀ y : ℝ, 0 < y → ∀ᶠ r in atTop, sin (F r) < y) : Tendsto F atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun y hy => a.mono (fun _ hi => hy.trans hi.1),?_⟩
  intro y hy
  rcases le_total x y with i|i
  · exact a.mono (fun _ hi => hi.2.trans_le i)
  obtain ⟨u,h,g⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr i) continuous_sin.continuousOn
  filter_upwards [w _ (sin_pos_of_pos_of_lt_pi (hy.trans_le h.1) (h.2.trans_lt t)),a] with r hr j
  exact lt_of_not_ge (fun m => hr.not_ge (g ⟨m,j.2.le⟩))

end Zitter.BoundElectron.Parity
