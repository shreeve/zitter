/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SliceSobolev
import Zitter.RulerGradient

/-!
# A spatial uncertainty estimate with no radius moment

Test a compact density with x/(1+k²|x|²). Its divergence is w+2w²,
where w is the weight of the charge detector. Its Euclidean norm
is at most 1/(2k). The gradient assumption will follow from the
covariant spatial momenta, without choosing a gauge.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Real
variable {ρ d : Space → ℝ} {k : ℝ}

private theorem radial_div (k : ℝ) (x : Space) :
    ∑ i, pd (fun y => y i * radialWeight k y) i x =
      radialWeight k x + 2 * radialWeight k x ^ 2 := by
  have p (i : Fin 3) : pd (fun y => y i * radialWeight k y) i x =
      radialWeight k x + x i * pd (radialWeight k) i x := by
    have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt
      (x := x)).mul ((radialWeight_smooth k).differentiable one_ne_zero x).hasFDerivAt
    unfold pd
    erw [h.fderiv]
    simp [add_comm]
  simp only [p, radialWeight_pd]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, radialWeight, ← mul_div_assoc,
    ← Finset.sum_div, show ∀ i, x i * (-2*k^2*x i) = -2*k^2*(x i)^2 by intro i; ring,
    ← Finset.mul_sum, ← radius3_sq]
  field_simp
  ring

private theorem radial_pair (k : ℝ) (x : Space) (grad : ∑ i, pd ρ i x ^ 2 ≤ 4 * ρ x * d x)
    (hn : 0 ≤ ρ x) (hd : 0 ≤ d x) :
    (k * ∑ i, x i * radialWeight k x * pd ρ i x)^2 ≤ ρ x * d x := by
  have len : 4*k^2 * (∑ i, (x i * radialWeight k x)^2) ≤ 1 := by
    simp only [mul_pow, ← Finset.sum_mul, ← radius3_sq, radialWeight]
    field_simp
    linarith only [sq_nonneg (1 - k^2 * radius3 x ^ 2)]
  rw [mul_pow]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => x i * radialWeight k x)
    (fun i => pd ρ i x)
  apply (mul_le_mul_of_nonneg_left cs (sq_nonneg k)).trans
  rw [← mul_assoc]
  have p := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => sq_nonneg (x i * radialWeight k x))
  apply (mul_le_mul_of_nonneg_left grad (mul_nonneg (sq_nonneg _) p)).trans
  linarith only [mul_le_mul_of_nonneg_right len (mul_nonneg hn hd)]


/-- The probability mass may be less than one, as happens after
a spatial cutoff. d bounds the density gradient in squared units. -/
theorem density_uncertainty (hc : ContDiff ℝ 1 ρ) (cp : HasCompactSupport ρ)
    (hi : Integrable d) (nn : ∀ x, 0 ≤ ρ x) (nd : ∀ x, 0 ≤ d x)
    (mass : (∫ x, ρ x) ≤ 1) (grad : ∀ x, ∑ i, pd ρ i x ^ 2 ≤ 4 * ρ x * d x)
    (hk : 0 < k) :
    k * (weightedCharge ρ k + 2 * weightedCharge ρ k ^ 2) ≤ √(∫ x, d x) := by
  let B (i : Fin 3) := fun x : Space => x i * radialWeight k x
  let g (x : Space) := ∑ i, pd ρ i x * B i x
  let w := radialWeight k
  have hb (i) : ContDiff ℝ 1 (B i) :=
    (contDiff_apply ℝ (fun _ => ℝ) i).mul (radialWeight_smooth k)
  have hw := (radialWeight_smooth k).continuous
  have hr : Integrable ρ := hc.continuous.integrable_of_hasCompactSupport cp
  have hw₁ : Integrable (fun x => w x * ρ x) := weightedCharge_integrable hr k
  have hw₂ : Integrable (fun x => w x ^ 2 * ρ x) :=
    ((hw.pow _).mul hc.continuous).integrable_of_hasCompactSupport cp.mul_left
  have ig₁ (i) : Integrable (fun x => pd ρ i x * B i x) :=
    ((continuous_pd hc i).mul (hb i).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_pd cp i).mul_right
  have ig : Integrable g := integrable_finsetSum _ (fun i _ => ig₁ i)
  have z := test_divergence (F := B) (g := fun x => w x + 2*w x^2)
    hb hc cp (radial_div k)
  have e (x) : ρ x * (w x + 2*w x^2) = w x * ρ x + 2 * (w x ^ 2 * ρ x) := by ring
  simp_rw [e] at z
  rw [← integral_finsetSum _ (fun i _ => ig₁ i), integral_add hw₁ (hw₂.const_mul 2),
    integral_const_mul (2:ℝ)] at z
  change (∫ x, w x * ρ x) + 2 * (∫ x, w x ^ 2 * ρ x) = -∫ x, g x at z
  have j := integral_sq_of_pointwise hr hw₂ hw₁ nn
    (fun x => mul_nonneg (sq_nonneg _) (nn x)) (fun x => le_of_eq (by ring))
  have j2 : 0 ≤ ∫ x, w x ^ 2 * ρ x :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (nn x)
  have v := j.trans (mul_le_of_le_one_left j2 mass)
  have d1 := integral_sq_of_pointwise hr hi (ig.const_mul k) nn nd
    (fun x => by
      simp only [g, B, mul_comm (pd ρ _ _)]
      exact radial_pair k x (grad x) (nn x) (nd x))
  rw [integral_const_mul] at d1
  refine le_trans (b := -(k * ∫ x, g x)) ?_ (Real.le_sqrt_of_sq_le ?_)
  · change k * ((∫ x, w x * ρ x) + 2*(∫ x, w x * ρ x)^2) ≤ _
    rw [← mul_neg]
    apply mul_le_mul_of_nonneg_left _ hk.le
    linarith only [z, v]
  rw [neg_sq]
  exact d1.trans (mul_le_of_le_one_left (integral_nonneg nd) mass)

end Zitter.SelfField
