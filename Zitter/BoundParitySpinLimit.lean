/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityOrbitOrigin

/-!
# Endpoint control for the spin comparison form
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


theorem small_times_bounded {l : Filter ℝ} (t : Tendsto F l (𝓝 0))
    (h : ∀ᶠ x in l, |G x| ≤ a) : Tendsto (fun x => F x * G x) l (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero] at t ⊢
  have s := t.mul_const a
  rw [zero_mul] at s
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds s
    (Eventually.of_forall (fun _ => abs_nonneg _)) ?_
  filter_upwards [h] with x hx
  simp only [Function.comp_apply,abs_mul]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

theorem SpinPair.left (h : SpinPair k e V F G) (v : Electric z V Z) :
    Tendsto (spin k e V F G) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M,i⟩ := linear_origin h.minus.channel h.index h.energy v (aligned_start h.minus h.index)
  have a := small_times_bounded h.plus.leftQ (i.mono (fun _ j => j.1))
  have b := small_times_bounded h.plus.leftP (i.mono (fun _ j => j.2))
  have c := small_times_bounded h.plus.leftP (i.mono (fun _ j => j.1))
  have t := a.sub b
  rw [sub_zero] at t
  have f := small_product t (G := fun x => factor e V x * x) (by
    filter_upwards [factor_cut v h.energy.2,self_mem_nhdsWithin] with x hx j
    rw [abs_of_nonneg (mul_nonneg (zero_le_one.trans (v.one h.energy.1 j))
      (mem_Ioi.mp j).le)]
    exact hx)
  have d := f.add (c.const_mul (2 * k + 1))
  rw [mul_zero,zero_add] at d
  refine d.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have p := mem_Ioi.mp hx
  unfold spin spinForm area
  field_simp

theorem spin_right {n : ℕ} (f : Mode k n e V F) (g : Mode (-(k + 1)) n e V G)
    (v : Electric z V Z) : Tendsto (fun r => spin k e V F G r / factor e V r) atTop (𝓝 0) := by
  obtain ⟨_,_,a,d,_⟩ := g.reg
  obtain ⟨_,_,p,q,_⟩ := f.reg
  have t := v.vanish.const_sub (1 + e)
  have j := (t.mul ((a.mul q).sub (d.mul p))).add
    (((a.const_mul (2 * k + 1)).mul p).div_atTop tendsto_id)
  simpa [spin,spinForm,factor,area] using!
    j.div t (by linarith only [f.energy.1] : 1 + e - 0 ≠ 0)

end Zitter.BoundElectron.Parity
