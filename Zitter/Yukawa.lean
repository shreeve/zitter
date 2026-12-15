/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CoulombBounds

/-!
# An L² estimate for the three-dimensional free resolvent

The kernel below solves (−Δ + κ²)G = δ in three dimensions, κ > 0. We
evaluate its squared norm. The application to the stationary Dirac system
uses the Green representation as an explicit hypothesis.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory
open scoped RealInnerProductSpace

private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Radial Yukawa kernel. At the null set r = 0 the value defaults to zero. -/
def yukawa (κ r : ℝ) : ℝ := Real.exp (-κ*r) / (4 * Real.pi * r)

theorem yukawa_square {κ : ℝ} (hk : 0 < κ) (x : Space) :
    (∫ y : Space, yukawa κ ‖y - x‖ ^ 2) = 1 / (8 * Real.pi * κ) := by
  have hp := Real.pi_pos
  rw [integral_sub_right_eq_self (μ := volume) (fun y : Space => yukawa κ ‖y‖ ^ 2) x,
    integral_fun_norm_addHaar volume (fun r => yukawa κ r ^ 2)]
  have e : Module.finrank ℝ Space = 3 := by simp [Space]
  rw [e, Measure.real, EuclideanSpace.volume_ball_fin_three]
  norm_num [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  have he : ∫ r in Set.Ioi (0:ℝ), r^2 * yukawa κ r ^ 2 =
      ∫ r in Set.Ioi (0:ℝ), Real.exp ((-2*κ)*r) / (4*Real.pi)^2 := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr' : 0 < r := hr
    unfold yukawa
    rw [div_pow, sq (Real.exp _), ← Real.exp_add, show -κ*r + -κ*r = -2*κ*r by ring]
    field_simp
  rw [he, integral_div, integral_exp_mul_Ioi (by linarith : -2*κ < 0)]
  rw [mul_zero, Real.exp_zero]
  field_simp
  ring

/-- Hardy's inequality about the chosen centre. The vector field f is
r/|r|² with div f = |f|² in dimension three. The weak identity at the
singularity is an input, and w is the logarithmic amplitude gradient. -/
theorem hardy_bound {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace X] (μ : Measure X) (f w : X → E) {P : ℝ}
    (hf : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hw : Integrable (fun x => ‖w x‖ ^ 2) μ)
    (hi : Integrable (fun x => ⟪f x, w x⟫) μ)
    (hp : (∫ x, ‖w x‖ ^ 2 ∂μ) ≤ P ^ 2)
    (hardyIBP : (∫ x, ‖f x‖ ^ 2 ∂μ) = -2 * ∫ x, ⟪f x, w x⟫ ∂μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ 4 * P^2 := by
  have h := integral_mono (hi.const_mul (-4)) (hf.add (hw.const_mul 4)) (by
    intro x
    change -4 * ⟪f x, w x⟫ ≤ ‖f x‖^2 + 4 * ‖w x‖^2
    have sq := sq_nonneg ‖f x + (2:ℝ) • w x‖
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_ofNat] at sq
    linarith)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hf (hw.const_mul _), integral_const_mul] at h
  linarith

/-- Cauchy–Schwarz written with an arbitrary positive reciprocal kernel norm.
It also holds for a zero right-hand bound. -/
private theorem normalized_pairing {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (k f : X → ℝ) {N F : ℝ} (hN : 0 < N) (hF : 0 ≤ F)
    (hk : Integrable (fun x => k x ^ 2) μ) (hf : Integrable (fun x => f x ^ 2) μ)
    (hi : Integrable (fun x => k x * f x) μ)
    (hn : (∫ x, k x ^ 2 ∂μ) = 1 / N ^ 2) (hb : (∫ x, f x ^ 2 ∂μ) ≤ F ^ 2) :
    N * (∫ x, k x * f x ∂μ) ≤ F := by
  let b := N * (∫ x, k x * f x ∂μ)
  have h := integral_mono (hi.const_mul (2*b*N)) ((hk.const_mul ((b*N)^2)).add hf) (by
    intro x
    change 2*b*N * (k x * f x) ≤ (b*N)^2 * k x^2 + f x^2
    linarith [sq_nonneg (b*N*k x - f x)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add (hk.const_mul _) hf, integral_const_mul, hn,
    show (b*N)^2 * (1/N^2) = b^2 by field_simp] at h
  unfold b at h
  nlinarith

/-- The free Dirac Green representation, estimated by its two radial
terms. f is the norm of Vψ, h the norm of ψ divided by distance to x.
The last integral estimate is Hardy's inequality at this centre. -/
theorem yukawa_bound (x : Space) (f h : Space → ℝ) {κ m V P g amp : ℝ}
    (hk : 0 < κ) (hm : 0 < m) (hV : 0 ≤ V) (hP : 0 ≤ P) (hg : 0 ≤ g) (ha : 0 ≤ amp)
    (hf : Integrable (fun y => f y ^ 2)) (hh : Integrable (fun y => h y ^ 2))
    (hfk : Integrable (fun y => yukawa κ ‖y - x‖ * f y))
    (hhk : Integrable (fun y => yukawa κ ‖y - x‖ * h y))
    (hF : (∫ y, f y ^ 2) = V ^ 2)
    (hardy : (∫ y, h y ^ 2) ≤ 4 * P ^ 2)
    (green : amp ≤ (2 * m + κ) * (∫ y, yukawa κ ‖y - x‖ * f y) +
      2 * g * P * (∫ y, yukawa κ ‖y - x‖ * h y)) :
    8*Real.pi*κ * amp^2 ≤ ((2*m + κ)*V + 4*g*P^2)^2 := by
  let N := Real.sqrt (8*Real.pi*κ)
  have hp := Real.pi_pos
  have hn : 0 < N := by unfold N; positivity
  have ns : N^2 = 8*Real.pi*κ := Real.sq_sqrt (by positivity)
  have k : (∫ y : Space, yukawa κ ‖y - x‖ ^ 2) = 1 / N^2 := by
    rw [ns, yukawa_square hk]
  have ki := Integrable.of_integral_ne_zero (k.trans_ne (by positivity))
  have af := normalized_pairing volume (fun y => yukawa κ ‖y - x‖) f hn hV ki hf hfk k hF.le
  have ah := normalized_pairing volume (fun y => yukawa κ ‖y - x‖) h hn
    (by positivity : 0 ≤ 2*P) ki hh hhk k (by linarith)
  have e : N*amp ≤ (2*m + κ)*V + 4*g*P^2 := by
    linarith [mul_le_mul_of_nonneg_left green hn.le,
      mul_le_mul_of_nonneg_left af (by positivity : 0 ≤ 2*m + κ),
      mul_le_mul_of_nonneg_left ah (by positivity : 0 ≤ 2*g*P)]
  rw [← ns, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) e 2

end Zitter.SelfField
