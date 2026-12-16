/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TricomiGrowth
import Zitter.ScreenData

/-!
# Comparison on the actual running coordinate

Evaluate the saturated linear solution at the nonlinear branch's
inverse coupling. Divide both linear components by T^(9/4) to leave
finite limits at every fixed fraction of the log hierarchy.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

namespace ScreenBranch

variable (b : ScreenBranch) {t : ℝ}

/-- Reference moment evaluated on the branch. -/
def refA (t : ℝ) := criticalMoment (b.w t) / criticalPower b.T

/-- Reference mass evaluated on the branch. -/
def refM (t : ℝ) := criticalMass (b.w t) / criticalPower b.T

theorem w_floor (ht : t ∈ Icc 0 b.T) : 4.5 ≤ b.w t := by
  linarith [(b.w_range ht).1]

theorem w_pos (ht : t ∈ Icc 0 b.T) : 0 < b.w t := by linarith [b.w_floor ht]

theorem refA_pos (ht : t ∈ Icc 0 b.T) : 0 < b.refA t :=
  div_pos (critical_moment_pos (b.w_floor ht)) (critical_power_pos b.positive)

theorem refM_pos (ht : t ∈ Icc 0 b.T) : 0 < b.refM t :=
  div_pos (critical_mass_pos (b.w_floor ht)) (critical_power_pos b.positive)

theorem refA_cont : ContinuousOn b.refA (Icc 0 b.T) := by
  intro t ht
  exact ((critical_moment_deriv (b.w_pos ht)).continuousAt.comp_continuousWithinAt
    (b.w_cont t ht)).div_const _

theorem refM_cont : ContinuousOn b.refM (Icc 0 b.T) := by
  intro t ht
  exact ((critical_mass_deriv (b.w_pos ht)).continuousAt.comp_continuousWithinAt
    (b.w_cont t ht)).div_const _

theorem refA_deriv (ht : t ∈ Ioo 0 b.T) :
    HasDerivAt b.refA (b.H (exp t) * (b.refM t - b.refA t)) t := by
  have he := (critical_moment_deriv (b.w_pos (Ioo_subset_Icc_self ht))).comp t (b.w_deriv ht)
  refine (he.div_const (criticalPower b.T)).congr_deriv ?_
  unfold refA refM
  ring

theorem refM_deriv (ht : t ∈ Ioo 0 b.T) :
    HasDerivAt b.refM
      (-2.25 * b.H (exp t) * (b.w t - 1) / b.w t ^ 2 * b.refA t) t := by
  have he := (critical_mass_deriv (b.w_pos (Ioo_subset_Icc_self ht))).comp t (b.w_deriv ht)
  refine (he.div_const (criticalPower b.T)).congr_deriv ?_
  unfold refA
  ring

theorem ratio_bound (ht : t ∈ Icc 0 b.T) : b.T / b.w t ≤ t + 2 := by
  rw [div_le_iff₀ (b.w_pos ht)]
  nlinarith [b.w_floor ht, (b.w_range ht).2.1, ht.1]

private theorem scale_bound {x y u : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : 1 ≤ u)
    (h : x / y ≤ u) : criticalPower x / criticalPower y ≤ u ^ 3 := by
  unfold criticalPower
  rw [← Real.div_rpow hx.le hy.le, ← Real.rpow_natCast u 3]
  exact (Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 2.25)).trans
    (Real.rpow_le_rpow_of_exponent_le hu (by norm_num))

theorem ref_bounds : ∃ K : ℝ, 1 ≤ K ∧ ∀ b : ScreenBranch, ∀ t ∈ Icc 0 b.T,
    b.refA t ≤ K ∧ b.refM t ≤ K ∧ 1 / b.refM t ≤ K * (t + 2) ^ 3 := by
  obtain ⟨C, hc, he⟩ := critical_growth
  have hcp : 0 ≤ C := by linarith
  refine ⟨8 * C, by linarith, fun b t ht => ?_⟩
  obtain ⟨ha, hm, hi⟩ := he _ (b.w_floor ht)
  have hp := critical_power_pos (b.w_pos ht)
  have hj := critical_power_pos b.positive
  have hv := critical_mass_pos (b.w_floor ht)
  have hs := scale_bound (b.w_pos ht) b.positive (by norm_num : (1 : ℝ) ≤ 2)
    ((div_le_iff₀ b.positive).mpr (by linarith [(b.w_range ht).2.2, ht.1, b.long]))
  have hr := scale_bound b.positive (b.w_pos ht) (by linarith [ht.1] : 1 ≤ t + 2)
    (b.ratio_bound ht)
  rw [div_le_iff₀ hp] at ha hm
  rw [div_le_iff₀ hv] at hi
  rw [div_le_iff₀ hj] at hs
  rw [div_le_iff₀ hp] at hr
  unfold refA refM
  rw [one_div, inv_div, div_le_iff₀ hj, div_le_iff₀ hj, div_le_iff₀ hv]
  have h3 : 0 ≤ (t + 2) ^ 3 := by have := ht.1; positivity
  have h4 := mul_le_mul_of_nonneg_left hs hcp
  refine ⟨by linarith, by linarith, ?_⟩
  linarith only [hr, mul_le_mul_of_nonneg_left hi h3, mul_nonneg hcp (mul_nonneg h3 hv.le)]

end ScreenBranch

end Zitter.MassScale
