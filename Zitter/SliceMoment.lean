/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SliceUncertainty
import Zitter.DensityMoment

/-!
# Magnetic uncertainty about an arbitrary center

Take compact cutoffs of the spinor, with no bound on the full
covariant momentum required in the hypotheses. Only the action,
the field energy and the second moment have to be finite.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}


open Real
variable {t : ℝ} {y : Space}

private theorem moment_cut (hψ : Continuous ψ)
    {f : Spacetime → ℝ} (hf : Continuous f) (hr : ∀ z, f z ∈ Icc (0 : ℝ) 1)
    (mi : Integrable (fun x => radius3 (x - y) ^ 2 * waveCurrent (profile ψ (t, x)) 0)) :
    (∫ x, radius3 (x - y) ^ 2 * waveCurrent (f (slice t x) • ψ (slice t x)) 0) ≤
    (∫ x, radius3 (x - y) ^ 2 * waveCurrent (profile ψ (t, x)) 0) := by
  let g (x : Space) := radius3 (x - y) ^ 2 * waveCurrent (f (slice t x) • ψ (slice t x)) 0
  have ng (x) : 0 ≤ g x := mul_nonneg (sq_nonneg _) (density_nonneg _)
  have h (x) : g x ≤ radius3 (x-y)^2 * waveCurrent (profile ψ (t, x)) 0 := by
    simp only [g, profile, current_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (density_nonneg _) (pow_le_one₀ (hr _).1 (hr _).2)) (sq_nonneg _)
  have cm : Continuous (fun x => radius3 (x - y) ^ 2) := by
    simp only [radius3_sq, Pi.sub_apply]
    fun_prop
  have hg : Continuous g := cm.mul ((current_continuous 0).comp
    ((hf.smul hψ).comp (smooth_slice t).continuous))
  have i : Integrable g := mi.mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_of_nonneg (ng x)).trans_le (h x))
  exact integral_mono i mi h

/-- No field equations, support or tail hypotheses beyond the three
displayed integrability conditions and charge normalization. -/
theorem slice_moment (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ)
    (charge : chargeAt ψ t = 1) (hv : Integrable (fun x => actionDensity q a ψ (t, x)))
    (he : Integrable (fun x => fieldDensity a (t, x)))
    (mi : Integrable (fun x => radius3 (x - y) ^ 2 * waveCurrent (profile ψ (t, x)) 0)) :
    3/2 ≤ √(∫ x, radius3 (x - y) ^ 2 * waveCurrent (profile ψ (t, x)) 0) *
      (√(32/27) * √(∫ x, actionDensity q a ψ (t, x)) +
      √(256/27)*q^2 * ∫ x, fieldDensity a (t, x)) := by
  obtain ⟨f, C, _, hf, hr, cp, hg, lim⟩ := spacetime_cutoffs
  let χ (n : ℕ) (z : Spacetime) := f n z • ψ z
  let S := ∫ x, radius3 (x - y) ^ 2 * waveCurrent (profile ψ (t, x)) 0
  have cost (n : ℕ) : 3/2 * rulerReading (χ n) t 0 ≤ √S *
      (√(32/27) * √(∫ x, actionDensity q a (χ n) (t, x)) +
      √(256/27)*q^2 * ∫ x, fieldDensity a (t, x)) := by
    have hc : ContDiff ℝ 2 (χ n) := (hf n).smul hψ
    have h : ContDiff ℝ 1 (χ n) := hc.of_le (by decide)
    have cs : HasCompactSupport (fun x => χ n (slice t x)) :=
      HasCompactSupport.smul_right (f' := fun x => ψ (slice t x)) (cp n t)
    obtain ⟨hρ, cρ⟩ := density_on_slice h cs
    have mu := magnetic_momentum ha hc cs (charge_cut charge (hf n).continuous (hr n)) he q
    rw [rulerReading, weightedCharge_zero]
    refine (density_moment hρ cρ (momentumSquare_integrable ha hc cs q)
      (fun _ => density_nonneg _) (fun _ => momentumSquare_nonneg _ _ _ _)
      (density_gradient h q a t) y).trans ?_
    exact mul_le_mul (sqrt_le_sqrt (moment_cut hψ.continuous (hf n).continuous (hr n) mi))
      mu (sqrt_nonneg _) (sqrt_nonneg _)
  have w := reading_limit charge hf hr lim 0
  rw [show rulerReading ψ t 0 = 1 by
    rw [rulerReading, weightedCharge_zero, profile_charge, charge]] at w
  have v := action_limit ha.continuous hψ charge hv hf hr hg lim
  have e := le_of_tendsto_of_tendsto' (w.const_mul (3/2))
    ((((v.sqrt).const_mul _).add_const _).const_mul _) cost
  rwa [mul_one] at e

end Zitter.SelfField
