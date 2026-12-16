/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AxialIdentity
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Spatial derivatives after integration over a finite time interval

Work on compact time intervals at each spatial point. There is
no uniform bound at spatial infinity on any derivative.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

variable {T : ℝ} {F : ℝ × Space → ℝ}

private theorem time_measure (T : ℝ) : volume (Ioc (0:ℝ) T) ≠ ⊤ :=
  ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne

theorem time_integrated_smooth (h : ContDiff ℝ 1 F) (T : ℝ) :
    ContDiff ℝ 1 (fun x => ∫ t in Ioc 0 T, F (t,x)) := by
  exact ContDiff.parametric_integral (f := fun x t => F (t,x))
    (n := 1) isCompact_Icc Ioc_subset_Icc_self (time_measure T)
    (h.comp (contDiff_snd.prodMk contDiff_fst))

private theorem partial_continuous (h : ContDiff ℝ 1 F) (x : Space) :
    Continuous (fun t => fderiv ℝ (fun y => F (t,y)) x) := by
  let L := ContinuousLinearMap.inr ℝ ℝ Space
  have e (t : ℝ) : fderiv ℝ (fun y => F (t,y)) x = (fderiv ℝ F (t,x)).comp L := by
    have d : HasFDerivAt (fun y => (t,y)) L x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    exact (((h.differentiable one_ne_zero) (t,x)).hasFDerivAt.comp x d).fderiv
  simp_rw [e]
  exact ((h.continuous_fderiv one_ne_zero).comp
    (continuous_id.prodMk continuous_const)).clm_comp continuous_const

theorem time_integrated_pd (h : ContDiff ℝ 1 F) (T : ℝ) (i : Fin 3) (x : Space) :
    pd (fun y => ∫ t in Ioc 0 T, F (t,y)) i x =
      ∫ t in Ioc 0 T, pd (fun y => F (t,y)) i x := by
  have a := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (f := fun y t => F (t,y))
    (x₀ := x) univ_mem isCompact_Icc (time_measure T) Ioc_subset_Icc_self
    (h.comp (contDiff_snd.prodMk contDiff_fst)).contDiffOn
  have b := (partial_continuous h x).integrableOn_Icc (μ := volume) (a := 0) (b := T)
  unfold pd
  erw [a.fderiv]
  exact ContinuousLinearMap.integral_apply (b.mono_set Ioc_subset_Icc_self) _

theorem time_integrable_pd (h : ContDiff ℝ 1 F) (T : ℝ) (i : Fin 3) (x : Space) :
    IntegrableOn (fun t => pd (fun y => F (t,y)) i x) (Ioc 0 T) :=
  (((partial_continuous h x).clm_apply (continuous_const (y := Pi.single i 1))).integrableOn_Icc
    (a := 0) (b := T)).mono_set Ioc_subset_Icc_self

end Zitter.SelfField
