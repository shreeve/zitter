/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BentField
import Zitter.BendProfiles
import Zitter.TranslatedGaussian

/-!
# Exact mass, polarization and width integrals of the tilted solution

Every integral has the same factor from normalization, transverse
integration and the two equal halves about z = 0.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {e L z k t : ℝ} {x : Spacetime} {y : Space}

private def sectionScale (e L : ℝ) (y : Space) :=
  exp (-((y 0 - bendShift e L (y 2)) ^ 2 + y 1 ^ 2))

private theorem section_integral (e L k : ℝ) (f : ℝ → ℝ) (h : ∀ z, f (-z) = f z) :
    (∫ y, k ^ 2 * (sectionScale e L y * f (y 2))) =
      (k ^ 2 * π * 2) * ∫ z in Ioi 0, f z := by
  unfold sectionScale
  have a : (∫ z, f z) = 2 * ∫ z in Ioi 0, f z := by
    have eq : (fun z => f |z|) = f := by
      funext z
      rcases le_total 0 z with hz|hz
      · rw [abs_of_nonneg hz]
      rw [abs_of_nonpos hz, h]
    have v := integral_comp_abs (f := f)
    rw [eq] at v
    exact v
  rw [integral_const_mul, shift_cross_section (bendShift_smooth e L).continuous, a]
  ring

private theorem bent_density (e L k t : ℝ) (y : Space) :
    waveCurrent (bentWave e L k (slice t y)) 0 =
      k ^ 2 * (sectionScale e L y * bendNumber e L (y 2)) := by
  rw [bentWave, bend_density, bendLog_square]
  rfl

theorem bent_charge (e L k t : ℝ) :
    chargeAt (bentWave e L k) t = (k ^ 2 * π * 2) * ∫ z in Ioi 0, bendNumber e L z := by
  rw [← profile_charge]
  simp_rw [profile, bent_density]
  exact section_integral _ _ _ _ (bendNumber_even e L)

theorem bent_spin (e L k t : ℝ) :
    (∫ y, axialCurrent (bentWave e L k (slice t y)) 3) =
      (k ^ 2 * π * 2) * ∫ z in Ioi 0, bendFlux e L z := by
  have eq (y : Space) : axialCurrent (bentWave e L k (slice t y)) 3 =
      k ^ 2 * (sectionScale e L y * bendFlux e L (y 2)) := by
    rw [bentWave, (bend_axial _ _ _).1, bendTilt_cos, bendLog_square]
    change k ^ 2 * (sectionScale e L y * (bendStretch e L (y 2) * bendFlux e L (y 2))) *
      (1 / bendStretch e L (y 2)) = _
    have := bendStretch_pos e L (y 2)
    field_simp
  simp_rw [eq]
  exact section_integral _ _ _ _ (bendFlux_even e L)

theorem bent_width (e L k t : ℝ) :
    (∫ y : Space, y 2 ^ 2 * waveCurrent (bentWave e L k (slice t y)) 0) =
      (k ^ 2 * π * 2) * ∫ z in Ioi 0, z ^ 2 * bendNumber e L z := by
  have eq (y : Space) : y 2 ^ 2 * waveCurrent (bentWave e L k (slice t y)) 0 =
      k ^ 2 * (sectionScale e L y * (y 2 ^ 2 * bendNumber e L (y 2))) := by
    rw [bent_density]
    ring
  simp_rw [eq]
  exact section_integral e L k (fun z => z ^ 2 * bendNumber e L z)
    (fun z => by rw [neg_sq, bendNumber_even])

theorem bendNumber_moment_pos (he : 0 < e) (hL : 0 ≤ L) (n : ℕ) :
    0 < ∫ z in Ioi 0, z ^ n * bendNumber e L z := by
  have p : ∀ z ∈ Ioi (0:ℝ), 0 < z ^ n * bendNumber e L z :=
    fun _ hz => mul_pos (pow_pos hz _) (bendNumber_pos _ _ _)
  have q : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun z => z ^ n * bendNumber e L z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact (p z hz).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae q (bendNumber_moment he hL n)).mpr
  apply lt_of_lt_of_le (show 0 < volume (Ioi (0:ℝ)) by simp)
  exact measure_mono fun z hz => ⟨(p z hz).ne', hz⟩

end Zitter.SelfField
