/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenReference

/-!
# A determinant tracking the small nonlinear correction

Subtract the cross-products before differentiating. The exponential
factor cancels the linear contraction. The resulting derivative has
one mass term and one term proportional to incomplete screening.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

namespace ScreenBranch

variable (b : ScreenBranch) {t d : ℝ}

/-- Weighted determinant of the actual mass pair and the reference pair. -/
def det (t : ℝ) := exp t * (b.m t * b.refA t - b.a t * b.refM t)

/-- Part of the determinant derivative due to incomplete screening. -/
def driftTerm (t : ℝ) :=
  b.loss t * (b.m t * (b.refA t - b.refM t) - 2.25 / b.w t * b.a t * b.refA t)

/-- Complete determinant derivative, retaining the nonlinear denominator. -/
def forcing (t : ℝ) := b.f t * b.m t ^ 3 * b.refM t + b.driftTerm t

/-- Relative amplitude of the two mass components. -/
def relative (t : ℝ) := b.m t / b.refM t

theorem det_cont : ContinuousOn b.det (Icc 0 b.T) :=
  continuous_exp.continuousOn.mul
    ((b.m_cont.mul b.refA_cont).sub (b.a_cont.mul b.refM_cont))

theorem relative_cont : ContinuousOn b.relative (Icc 0 b.T) :=
  b.m_cont.div b.refM_cont fun _ ht => (b.refM_pos ht).ne'

private theorem nonlinear_identity (x m : ℝ) (hx : 0 < x) :
    x * (1 - x / (x + m ^ 2)) * m = x / (x + m ^ 2) * m ^ 3 := by
  field_simp
  ring

theorem det_deriv (ht : t ∈ Ioo 0 b.T) :
    HasDerivAt b.det (b.forcing t) t := by
  have hv := b.w_pos (Ioo_subset_Icc_self ht)
  have h : exp t * (1 - b.f t) * b.m t = b.f t * b.m t ^ 3 :=
    nonlinear_identity _ _ (exp_pos t)
  refine ((hasDerivAt_exp t).fun_mul (((b.m_deriv ht).fun_mul (b.refA_deriv ht)).sub
    ((b.a_deriv ht).fun_mul (b.refM_deriv ht)))).congr_deriv ?_
  simp only [Pi.sub_apply, forcing, driftTerm, loss, ← h]
  field_simp
  ring

theorem relative_deriv (ht : t ∈ Ioo 0 b.T) :
    HasDerivAt b.relative (2.25 / b.w t / exp t / b.refM t ^ 2 *
      ((1 - b.H (exp t) / b.w t) * b.det t - b.loss t * b.m t * b.refA t)) t := by
  have hv := b.w_pos (Ioo_subset_Icc_self ht)
  have hm := b.refM_pos (Ioo_subset_Icc_self ht)
  refine ((b.m_deriv ht).fun_div (b.refM_deriv ht) hm.ne').congr_deriv ?_
  unfold det loss
  field_simp
  ring

theorem det_boundary (hd : 4.5 ≤ d) (he : screenB d = 0) :
    b.det b.T / b.T = (exp b.T * (d - b.w b.T) / (b.T ^ (5.5 : ℝ))) *
      ((criticalPower b.T * b.m b.T) * dslope criticalResidual d (b.w b.T)) := by
  have hw := b.w_pos (right_mem_Icc.mpr b.positive.le)
  have hh : b.a b.T = b.w b.T / 2.25 * b.m b.T := by
    have h := b.law.uv
    unfold screenSource at h
    have h1 : 0 < b.W (exp b.T) := hw
    unfold a w m
    field_simp at h ⊢
    linarith
  have hl := sub_smul_dslope criticalResidual d (b.w b.T)
  rw [smul_eq_mul, critical_source_zero hd he, sub_zero, criticalResidual] at hl
  have ht := b.positive
  have hp := critical_power_pos ht
  have hx : b.T ^ (5.5 : ℝ) = criticalPower b.T * criticalPower b.T * b.T := by
    unfold criticalPower
    rw [← Real.rpow_add ht, ← Real.rpow_add_one ht.ne']
    ring_nf
  unfold det refA refM
  rw [hh, hx]
  have hf : 2.25 * ((b.w b.T - d) * dslope criticalResidual d (b.w b.T)) =
      b.w b.T * criticalMass (b.w b.T) - 2.25 * criticalMoment (b.w b.T) := by
    rw [hl]
    ring
  field_simp
  linear_combination b.m b.T * hf

end ScreenBranch

end Zitter.MassScale
