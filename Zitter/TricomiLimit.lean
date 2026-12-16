/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenLimit
import Zitter.TricomiPath

/-!
# Exact scalar equation for the common screening limit

Uniform agreement applies to the special-function trajectory as well
as to actual kernels. This proves the identification for every finite
hierarchy and after passage to the limit.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {d T : ℝ} {W H M J : ℝ → ℝ}

/-- Every long positive branch is close to the zero of the scalar
boundary equation obtained from the Tricomi integral. -/
theorem RunningGap.tricomi_bound (g : RunningGap T W H M J) (ht : 86 ≤ T)
    (hd : 4.5 ≤ d) (hb : screenB d = 0) :
    |W (exp T) - d| ≤ 300 * (T + 1) ^ 7 / exp T := by
  obtain ⟨z, w, p, he, hi, hw⟩ := tricomi_path hd hb ht
  obtain ⟨_, _, q, hu, hj⟩ := g.flux_path
  have hh := q.agreement p ht le_rfl le_rfl hj hi hu he
  rw [hw] at hh
  exact hh

/-- The scalar boundary equation has a unique root in the stated interval.
That root is also the unique constant with the uniform error bound. -/
theorem tricomi_limit_iff :
    (4.5 ≤ d ∧ screenB d = 0) ↔
      d ∈ Icc 4.71348682572 4.713486828 ∧
      ∀ (T : ℝ) (W H M J : ℝ → ℝ), RunningGap T W H M J → 86 ≤ T →
        |W (exp T) - d| ≤ 300 * (T + 1) ^ 7 / exp T := by
  have hf (d : ℝ) (hd : 4.5 ≤ d) (hb : screenB d = 0) :
      d ∈ Icc 4.71348682572 4.713486828 := by
    obtain ⟨_, _, p, he, _, hw⟩ := tricomi_path hd hb (T := 86) le_rfl
    have h := p.distance le_rfl he
    rw [hw] at h
    exact Ioo_subset_Icc_self h
  constructor
  · rintro ⟨hd, hb⟩
    exact ⟨hf _ hd hb, fun _ _ _ _ _ g ht => g.tricomi_bound ht hd hb⟩
  · intro h
    obtain ⟨y, ⟨hy, he⟩, _⟩ := screen_b_root
    have hh : d = y := screen_limit.unique h
      ⟨hf y hy he, fun _ _ _ _ _ g ht => g.tricomi_bound ht hy he⟩
    rw [hh]
    exact ⟨hy, he⟩

/-- The critical coupling of this specified kernel, including its
analytic characterization and certified rounding. -/
theorem tricomi_critical :
    ∃! d : ℝ, 4.5 ≤ d ∧ screenB d = 0 ∧
      3 * π / d ∈ Ioo 1.9995341675 1.9995341685 := by
  obtain ⟨y, ⟨hy, hb⟩, he⟩ := screen_b_root
  refine ⟨y, ⟨hy, hb, ?_⟩, fun x hx => he x ⟨hx.1, hx.2.1⟩⟩
  have h := (tricomi_limit_iff.mp ⟨hy, hb⟩).1
  exact screen_nine_places ⟨h.1, by linarith [h.2]⟩

end Zitter.MassScale
