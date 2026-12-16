/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpatialLaplacian

/-!
# A spatial average from weak derivatives

A compact radial test turns the derivative of a scaled average
into a divergence test. A nonnegative Laplacian makes the average
increase, while integrability of the Laplacian bounds the increase.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {f g χ φ : Space → ℝ} {i j : Fin 3} {x : Space} {r : ℝ}

theorem mean_scaled_pd (hf : ContDiff ℝ 1 f) (x y : Space) (r : ℝ) (i : Fin 3) :
    pd (fun z => f (x + r • z)) i y = r * pd f i (x + r • y) := by
  have a := ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul r).const_add x
  have b := (hf.differentiable one_ne_zero (x + r • y)).hasFDerivAt.comp y a
  unfold pd
  erw [b.fderiv]
  simp

theorem pd_commute (hf : ContDiff ℝ 2 f) (i j : Fin 3) (x : Space) :
    pd (pd f i) j x = pd (pd f j) i x := by
  have e (i j) : pd (pd f i) j x = fderiv ℝ (fderiv ℝ f) x
      (Pi.single j 1) (Pi.single i 1) := by
    have a := (hf.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
      one_ne_zero x
    have r := a.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (Pi.single i 1 : Space) x)
    unfold pd
    erw [r.fderiv]
    simp
  rw [e,e]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

theorem expand_fderiv (f : Space → ℝ) (x y : Space) :
    fderiv ℝ f x y = ∑ i, y i * pd f i x := by
  have v : y = ∑ i, y i • (Pi.single i 1 : Space) := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  conv => lhs; rw [v,map_sum]
  simp only [pd,map_smul,smul_eq_mul]

/-- Difference of the weighted averages of f at two scales.
The right side involves only the Laplacian of f. -/
theorem radial_difference (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hf : ContDiff ℝ 2 f) (grad : ∀ y i, pd φ i y = y i * χ y)
    (x : Space) (a b : ℝ) :
    let g := fun r : ℝ => -r * ∫ y, φ y * spatialLaplacian f (x + r • y)
    IntervalIntegrable g volume a b ∧
    (∫ y, χ y * f (x + b • y)) - (∫ y, χ y * f (x + a • y)) = ∫ r in a..b, g r := by
  intro g
  have hf' : ContDiff ℝ 1 f := hf.of_le (by decide)
  let A := fun (r : ℝ) (y : Space) => χ y * f (x + r • y)
  have c : Localized (tsupport χ) A := by
    constructor
    · exact (hχ.comp contDiff_snd).mul (hf'.comp (by fun_prop :
        ContDiff ℝ 1 (fun z : ℝ × Space => x + z.1 • z.2)))
    intro _ y hy
    exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hy) _
  have z (r : ℝ) : (∫ y, dt A r y) = g r := by
    have e (y : Space) : dt A r y = ∑ i, pd φ i y * pd f i (x + r • y) := by
      have v := (((hasDerivAt_id' r).smul_const y).const_add x)
      rw [one_smul] at v
      have d := (hf'.differentiable one_ne_zero (x + r • y)).hasFDerivAt.comp_hasDerivAt r v
      rw [c.dt_eq (d.const_mul (χ y)),expand_fderiv,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [grad]; ring)
    simp_rw [e]
    rw [integral_finsetSum]
    · have u (i) : ContDiff ℝ 1 (fun y => pd f i (x + r • y)) :=
        (pd_smooth hf i).comp (by fun_prop : ContDiff ℝ 1 (fun y : Space => x + r • y))
      have v (y) : ∑ i, pd (fun z => pd f i (x + r • z)) i y =
          r * spatialLaplacian f (x + r • y) := by
        simp only [mean_scaled_pd (pd_smooth hf _),← Finset.mul_sum,spatialLaplacian]
      have p := test_divergence u (hφ.of_le (by decide)) hφc v
      have w (y) : φ y * (r * spatialLaplacian f (x + r • y)) =
          r * (φ y * spatialLaplacian f (x + r • y)) := by ring
      simp only [w,integral_const_mul] at p
      unfold g
      linarith
    intro i _
    simp_rw [grad]
    exact (((continuous_apply i).mul hχ.continuous).mul ((continuous_pd hf' i).comp
      (by fun_prop : Continuous (fun y : Space => x + r • y)))).integrable_of_hasCompactSupport
        hc.mul_left.mul_right
  have t := slab_ftc c hc a b
  have u := (integrable_slab c.continuous_dt hc (fun t x hx => c.dt_supp t hx) a b)
  constructor
  · rw [← funext z, intervalIntegrable_iff]
    exact u.integral_prod_left
  simp only [z] at t
  exact t.symm

end Zitter.SelfField
