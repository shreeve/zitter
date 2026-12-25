/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParitySpin

/-!
# Origin control for the aligned spin shot
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


theorem aligned_start (h : Shot (-(k + 1)) e V G) (hk : 1 ≤ k) :
    ∀ᶠ r in 𝓝[>] 0, 0 < large (-(k + 1)) G r ∧
      |small (-(k + 1)) G r| ≤ large (-(k + 1)) G r := by
  obtain ⟨a,_,u,p⟩ := h.origin
  simp only [startAngle,ite_eq_left (show -(k + 1) < 0 by linarith),sub_zero] at p
  filter_upwards [p] with r hr
  have b := abs_le.mp (hr.trans u.le)
  have c := phase_pair (x := G r) (by linarith only [b.1,pi_pos]) b.2
  have d := (phase_pair (x := -G r) (by linarith only [b.2,pi_pos])
    (by linarith only [b.1])).2
  rw [sin_neg,cos_neg] at d
  rw [large,small,abs_mul,abs_of_pos (exp_pos _)]
  exact ⟨mul_pos (exp_pos _) c.1,mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith only [d],c.2⟩) (exp_pos _).le⟩

theorem factor_cut (v : Electric z V Z) (he : e ≤ 1) :
    ∀ᶠ r in 𝓝[>] 0, factor e V r * r ≤ 1 := by
  filter_upwards [Ioc_mem_nhdsGT (half_pos (sub_pos.mpr v.subcritical))] with r hr
  have b := (v.box r hr.1).1
  rw [point,div_le_iff₀ hr.1] at b
  unfold factor
  linarith only [b,hr.2,mul_le_mul_of_nonneg_right he hr.1.le]

theorem linear_origin (h : Channel (-(k + 1)) 1 e V A D) (hk : 1 ≤ k) (he : e ∈ Icc 0 1)
    (v : Electric z V Z) (p : ∀ᶠ r in 𝓝[>] 0, 0 < A r ∧ |D r| ≤ A r) :
    ∃ M : ℝ, ∀ᶠ r in 𝓝[>] 0, |A r / r| ≤ M ∧ |D r / r| ≤ M := by
  obtain ⟨R,t,w⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (p.and (factor_cut v he.2))
  let B := fun r => A r / r
  have d (r : ℝ) (hr : 0 < r) : HasDerivAt B
      ((k * A r / r - factor e V r * D r) / r) r := by
    refine ((h.upper _ hr).div (hasDerivAt_id' _) hr.ne').congr_deriv ?_
    unfold factor
    field_simp
    ring
  have a : MonotoneOn B (Ioc 0 R) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
      (fun _ hx => (d _ hx.1).continuousAt.continuousWithinAt)
      (fun _ hx => (d _ (interior_subset hx).1).hasDerivWithinAt) ?_
    intro r hr
    have j : r ∈ Ioc 0 R := interior_subset hr
    obtain ⟨⟨y,l⟩,u⟩ := w j
    refine div_nonneg (sub_nonneg.mpr ?_) j.1.le
    have o := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) l)
      (zero_le_one.trans (v.one he.1 j.1))
    refine o.trans ((le_div_iff₀ j.1).mpr ?_)
    linarith only [mul_le_mul_of_nonneg_right (u.trans hk) y.le]
  refine ⟨B R,?_⟩
  filter_upwards [Ioc_mem_nhdsGT t] with r hr
  have l := a hr (right_mem_Ioc.mpr t) hr.2
  rw [abs_of_pos (div_pos (w hr).1.1 hr.1),abs_div,abs_of_pos hr.1]
  exact ⟨l,(div_le_div_of_nonneg_right (w hr).1.2 hr.1.le).trans l⟩

end Zitter.BoundElectron.Parity
