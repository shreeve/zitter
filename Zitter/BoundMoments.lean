/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundKernel

/-!
# Charge moments from the electrostatic potential of a spherical source
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {s r : ℝ}

/-- A raw electric moment. The total coupling, rather than one, is the
normalization of the charge measure. Finiteness is required separately. -/
def electricMoment (μ : Measure ℝ≥0) (s : ℝ) := ∫ R, (R : ℝ) ^ s ∂μ

theorem raw_shell (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (s : ℝ) (hr : 0 < r) :
    rawMoment (μ.real univ) (shells μ) s r = ∫ R, unitKernel s R r ∂μ := by
  have i : Integrable (fun R : ℝ≥0 => r / max r (R : ℝ)) μ := by
    simpa only [div_eq_mul_inv] using (shell_int μ hr).const_mul r
  rw [rawMoment, missing, shell_charge]
  unfold unitKernel
  rw [integral_mul_const, integral_sub (integrable_const _) i, integral_const, smul_eq_mul, mul_one]

/-- Integrate the shell contribution in either order. The formula is exact
for an arbitrary nonnegative finite charge measure with the stated moment,
including mixtures with atoms at the origin. -/
theorem missing_moment (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hs : 0 < s)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ s) μ) :
    IntegrableOn (rawMoment (μ.real univ) (shells μ) s) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), rawMoment (μ.real univ) (shells μ) s r) =
      electricMoment μ s / (s * (s + 1)) := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  have m : Measurable (Function.uncurry (unitKernel s)) := by
    unfold Function.uncurry unitKernel
    fun_prop
  have j : Integrable (Function.uncurry (unitKernel s)) (μ.prod ν) := by
    refine (integrable_prod_iff m.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall (fun R => (shell_power hs R).1), ?_⟩
    apply (i.div_const (s * (s + 1))).congr
    filter_upwards with R
    rw [← (shell_power hs R).2]
    exact setIntegral_congr_fun measurableSet_Ioi (fun r hr =>
      (Real.norm_of_nonneg (unitKernel_nonneg s R hr)).symm)
  have e : EqOn (rawMoment (μ.real univ) (shells μ) s) (fun r => ∫ R, unitKernel s R r ∂μ)
      (Ioi 0) := fun _ hr => raw_shell μ s hr
  refine ⟨IntegrableOn.congr_fun j.integral_prod_right e.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e]
  refine (integral_integral_swap (f := unitKernel s) j).symm.trans ?_
  rw [electricMoment, ← integral_div]
  exact integral_congr_ae (Eventually.of_forall (fun R => (shell_power hs R).2))

end Zitter.BoundElectron
