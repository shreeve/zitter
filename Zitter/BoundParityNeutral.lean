/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityCounting

/-!
# A point nucleus with partial or complete screening
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


theorem cloud_electric (p : 0 < z) (l : μ.real univ ≤ z) (u : z < 1) :
    Electric z (shield z μ) (fun r => z - inside μ r) := by
  have y := spherical_source μ
  have c : ContinuousOn (shield z μ) (Ioi 0) := by
    have a : ContinuousOn (point z) (Ioi 0) :=
      continuousOn_const.div continuousOn_id (fun _ i => (mem_Ioi.mp i).ne')
    exact a.sub (potential_continuous y.2)
  have b (r : ℝ) (hr : 0 < r) : point z r ≤ shield z μ r ∧ shield z μ r ≤ 0 := by
    unfold shield
    have t := shells_above_point μ r hr
    exact ⟨by linarith only [t.2],sub_nonpos.mpr
      ((div_le_div_of_nonneg_right (neg_le_neg l) hr.le).trans t.1)⟩
  have a (r : ℝ) : 0 ≤ z - inside μ r := sub_nonneg.mpr ((inside_le μ r).trans l)
  have m := increasing_right c (fun x hx => ⟨_,gauss_shield μ z hx,
    div_nonneg (a x) (sq_nonneg _)⟩)
  refine ⟨p,u,c,b,fun r _ => ⟨a r,sub_le_self _ measureReal_nonneg⟩,
    fun _ hr => gauss_shield μ z hr,fun k hk => phase_of_edge hk m (fun _ hr => (b _ hr).2) ?_⟩
  intro r hr s hs w
  have t := y.1.potential hr hs w
  have i := div_le_div_of_nonneg_left (sub_nonneg.mpr u.le) hr w
  rw [sub_div,sub_div] at i
  simp only [shield,point,neg_div]
  linarith only [t,i]

theorem cloud_change (h : μ {0} = 0) (p : 0 < μ.real univ) (z : ℝ) :
    ∃ a b, 0 < a ∧ a ≤ b ∧ z - inside μ b < z - inside μ a := by
  obtain ⟨a,b,p,i,t⟩ := inside_cloud h p
  exact ⟨a,b,p,i,sub_lt_sub_left t z⟩

theorem cloud_decreases (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (z : ℝ) :
    AntitoneOn (fun r => z - inside μ r) (Ioi 0) :=
  fun _ _ _ _ i => sub_le_sub_left (inside_mono μ i) z

/-- A wholly screened shell with a point at its centre is allowed. -/
theorem complete_cloud {μ : Measure ℝ≥0} [IsFiniteMeasure μ] (p : 0 < μ.real univ)
    (u : μ.real univ < 1) :
    Electric (μ.real univ) (shield (μ.real univ) μ) (fun r => μ.real univ - inside μ r) :=
  cloud_electric p le_rfl u

end Zitter.BoundElectron.Parity
