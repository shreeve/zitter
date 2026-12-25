/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundStretchedJ

/-!
# Separation of the angular weight in Cartesian probability integrals
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open CorrelationCircle SelfField
open scoped NNReal

variable {m E e v p q r : ℝ} {P Q V : ℝ → ℝ} {x : Position} {l : ℕ}

abbrev UnitDirections := Metric.sphere (0 : Position) 1

/-- Integral of the squared angular amplitude over the unit sphere. -/
def angularNorm (l : ℕ) := ∫ u : UnitDirections, ‖azimuth u ^ l‖ ^ 2
  ∂(volume : Measure Position).toSphere

theorem angularNorm_pos (l : ℕ) : 0 < angularNorm l := by
  have t : Continuous (fun u : UnitDirections => ‖azimuth u ^ l‖ ^ 2) := by
    unfold azimuth
    fun_prop
  have a : axis 0 ∈ UnitDirections := mem_sphere_zero_iff_norm.mpr
    (by simpa only [one_smul] using horizontal_norm one_pos)
  let x : UnitDirections := ⟨axis 0,a⟩
  apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _)
    (t.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr
  apply Measure.measure_pos_of_mem_nhds _ (x := x)
  have j : 0 < ‖azimuth x ^ l‖ ^ 2 := by simp [x,azimuth,axis_coord]
  exact t.continuousAt.eventually (lt_mem_nhds j) |>.mono (fun _ h => ne_of_gt h)

theorem angular_volume (l : ℕ) (w : ℝ → ℝ) :
    (∫ x : Position, ‖winding l x‖ ^ 2 * w ‖x‖) =
      angularNorm l * ∫ r in Ioi (0 : ℝ), r ^ 2 * w r := by
  let μ := (volume : Measure Position)
  let F : UnitDirections × Ioi (0 : ℝ) → ℝ :=
    fun y => ‖azimuth y.1 ^ l‖ ^ 2 * w y.2
  have i (x : ({0}ᶜ : Set Position)) :
      F (homeomorphUnitSphereProd Position x) = ‖winding l x‖ ^ 2 * w ‖x.val‖ := by
    simp only [F,homeomorphUnitSphereProd_apply_snd_coe,homeomorphUnitSphereProd_apply_fst_coe,
      winding, azimuth, PiLp.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_inv]
    congr 3
    ring
  calc
    _ = ∫ x : ({0}ᶜ : Set Position), ‖winding l x‖ ^ 2 * w ‖x.val‖ ∂μ.comap (↑) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl
        (fun x => ‖winding l x‖ ^ 2 * w ‖x‖), restrict_compl_singleton]
    _ = ∫ y, F y ∂μ.toSphere.prod (.volumeIoiPow (Module.finrank ℝ Position - 1)) := by
      simp_rw [← i]
      exact μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _) F
    _ = _ := by
      unfold F
      rw [integral_prod_mul (fun u : UnitDirections => ‖azimuth u ^ l‖ ^ 2)
        (fun r : Ioi (0 : ℝ) => w r)]
      apply congrArg (angularNorm l * ·)
      simp only [Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul,
        integral_subtype_comap measurableSet_Ioi
          (fun a => Real.toNNReal (a ^ (Module.finrank ℝ Position - 1)) • w a)]
      · apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        dsimp only
        rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg (mem_Ioi.mp hr).le _),
          show Module.finrank ℝ Position = 3 by simp [Position],smul_eq_mul]
      exact (measurable_subtypeVal.pow_const _).real_toNNReal

end Zitter.BoundElectron
