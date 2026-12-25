/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityTurn

/-!
# The mixed dot product vanishes faster than radius at the origin
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


theorem sublinear_abs (t : Tendsto F (𝓝[>] 0) (𝓝 0))
    (d : ∀ x, 0 < x → HasDerivAt F (G x) x) (hr : 0 < r)
    (p : ∀ x, 0 < x → x ≤ r → |G x| ≤ a) : |F r / r| ≤ a := by
  have u : Tendsto (fun x : ℝ => a * x) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (α := ℝ)).mono_left
      (nhdsWithin_le_nhds (a := 0) (s := Ioi 0))).const_mul a
  have l := from_left hr (H := fun x => a * x + F x) (by simpa using u.add t)
    (fun x hx => ((hasDerivAt_id' x).const_mul a).add (d x hx))
    (fun x hx i => by linarith only [(abs_le.mp (p _ hx i)).1])
  have h := from_left hr (H := fun x => a * x - F x) (by simpa using u.sub t)
    (fun x hx => ((hasDerivAt_id' x).const_mul a).sub (d x hx))
    (fun x hx i => by linarith only [(abs_le.mp (p _ hx i)).2])
  rw [abs_div,abs_of_pos hr,div_le_iff₀ hr]
  exact abs_le.mpr ⟨by linarith only [l],by linarith only [h]⟩

theorem sublinear (t : Tendsto F (𝓝[>] 0) (𝓝 0))
    (d : ∀ x, 0 < x → HasDerivAt F (G x) x) (s : Tendsto G (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun x => F x / x) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro a ha
  obtain ⟨R,p,m⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (Metric.tendsto_nhds.mp s (a/2) (half_pos ha))
  filter_upwards [Ioc_mem_nhdsGT p] with r hr
  rw [Real.dist_eq,sub_zero]
  refine (sublinear_abs t d hr.1 (fun x hx i => ?_)).trans_lt (half_lt_self ha)
  have q : dist (G x) 0 < a/2 := m ⟨hx,i.trans hr.2⟩
  rw [Real.dist_eq,sub_zero] at q
  exact q.le

theorem small_product {l : Filter ℝ} (t : Tendsto F l (𝓝 0))
    (h : ∀ᶠ x in l, |G x| ≤ 1) : Tendsto (fun x => F x * G x) l (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero] at t ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall (fun _ => abs_nonneg _)) ?_
  filter_upwards [h] with x hx
  simp only [Function.comp_apply,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hx

theorem Electric.bounded (v : Electric z V Z) (hr : 0 < r) :
    |r * V r| ≤ 1 ∧ |Z r| ≤ 1 := by
  have h := (v.box r hr).1
  rw [point,div_le_iff₀ hr] at h
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr.le (v.box r hr).2),
    abs_of_nonneg (v.field _ hr).1]
  exact ⟨by linarith only [h,v.subcritical],(v.field _ hr).2.trans v.subcritical.le⟩

end Zitter.BoundElectron.Parity
