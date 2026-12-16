/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TimeIntegrated
import Zitter.SpinDipole
import Zitter.SectorOverlap

/-!
# Axial transport over a movie of finite duration

Integrate time first. The spatial divergence of the integrated
spin contains a boundary contribution from the axial time component.
This makes the endpoint correction explicit and requires no
integrability of derivatives at spatial infinity.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
private abbrev β₀ := CorrelationCircle.B
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}
variable {t d c : ℝ} {y : Space}
variable {T E : ℝ}

theorem integrated_axial_divergence (eq : DiracMatrixA m 1 q a ψ)
    (hψ : ContDiff ℝ 1 ψ) (hT : 0 ≤ T) (y : Space) :
    ∑ i : Fin 3, pd (fun z => ∫ t in Ioc 0 T, axialCurrent (profile ψ (t,z)) i.succ) i y =
      2 * m * (∫ t in Ioc 0 T, pseudoDensity (profile ψ (t,y))) -
      (axialCurrent (profile ψ (T,y)) 0 - axialCurrent (profile ψ (0,y)) 0) := by
  let J (i : Fin 4) (z : ℝ × Space) := axialCurrent (profile ψ z) i
  let G (x : Spacetime) := axialCurrent (ψ x) 0
  have c (i) : ContDiff ℝ 1 (J i) := (smooth_axial 1 i).comp (smooth_profile hψ)
  have a : ContDiff ℝ 1 G := (smooth_axial 1 0).comp hψ
  have cs : Continuous (fun t => slice t y) :=
    continuous_iff_continuousAt.mpr (fun t => (slice_time differentiable_id t y).continuousAt)
  have g : Continuous (fun t => firstD G 0 (slice t y)) :=
    ((a.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp cs
  have p : Continuous (fun t => 2*m*pseudoDensity (profile ψ (t,y))) :=
    continuous_const.mul (((smooth_pseudo 1).continuous.comp
      (profile_continuous hψ.continuous)).comp (continuous_id.prodMk continuous_const))
  have v (t : ℝ) : ∑ i : Fin 3, pd (fun z => J i.succ (t,z)) i y =
      2*m*pseudoDensity (profile ψ (t,y)) - firstD G 0 (slice t y) := by
    have h := axial_divergence eq hψ (slice t y)
    rw [Fin.sum_univ_succ, add_comm] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (eq_sub_of_add_eq h)
    exact pd_slice (((smooth_axial 1 i.succ).comp hψ).differentiable one_ne_zero) t y i
  have d : (∫ t in Ioc 0 T, firstD G 0 (slice t y)) = J 0 (T,y) - J 0 (0,y) := by
    rw [← intervalIntegral.integral_of_le hT]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => slice_time (a.differentiable one_ne_zero) t y) (g.intervalIntegrable _ _)
  change (∑ i : Fin 3, pd (fun z => ∫ t in Ioc 0 T, J i.succ (t,z)) i y) =
    _ - (J 0 (T,y) - J 0 (0,y))
  simp_rw [time_integrated_pd (c _)]
  rw [← integral_finsetSum (f := fun (i : Fin 3) t => pd (fun z => J i.succ (t,z)) i y)
    (μ := volume.restrict (Ioc 0 T)) _ (fun i _ => time_integrable_pd (c i.succ) T i y)]
  simp_rw [v]
  rw [integral_sub (p.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (g.integrableOn_Icc.mono_set Ioc_subset_Icc_self), integral_const_mul, d]

theorem axial_bulk (hψ : Continuous ψ)
    (hi : Integrable (fun z => waveCurrent (profile ψ z) 0) (slab T)) (i : Fin 4) :
    Integrable (fun z => axialCurrent (profile ψ z) i) (slab T) := by
  have c := (smooth_axial 1 i).continuous.comp (profile_continuous hψ)
  exact hi.mono' c.aestronglyMeasurable (Eventually.of_forall fun _ => axial_le_density _ _)

theorem pseudo_bulk (hψ : Continuous ψ)
    (hi : Integrable (fun z => waveCurrent (profile ψ z) 0) (slab T)) :
    Integrable (fun z => pseudoDensity (profile ψ z)) (slab T) := by
  have c := (smooth_pseudo 1).continuous.comp (profile_continuous hψ)
  exact hi.mono' c.aestronglyMeasurable (Eventually.of_forall fun _ => pseudo_le_density _)

end Zitter.SelfField
