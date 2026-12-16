/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfCost

/-!
# Unequal weights for the two linear Hopf factors

The spatial volume element gives the two complex sphere coordinates
different norms. Permute the three Euclidean axes and use the radial
integrals to calculate both weights exactly.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

open Real
private abbrev W := radialWeight 1

private theorem axial_weight_sum (x : Space) :
    ∑ i, x i ^ 2 * W x ^ 4 = W x ^ 3 - W x ^ 4 := by
  rw [← Finset.sum_mul, ← radius3_sq]
  simp only [W, radialWeight, one_pow, one_mul]
  have h : 0 < 1 + radius3 x ^ 2 := by positivity
  field_simp
  ring

private theorem axial_weight_integrable (i : Fin 3) :
    Integrable (fun x : Space => x i ^ 2 * W x ^ 4) := by
  have h : Integrable (fun y => W y ^ 3) :=
    Integrable.of_integral_ne_zero (radial_weight_moments.2.1.trans_ne (by positivity))
  have c : Continuous (fun x : Space => x i ^ 2 * W x ^ 4) :=
    ((continuous_apply i).pow 2).mul ((radialWeight_smooth 1).continuous.pow 4)
  refine h.mono' c.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity)]
  refine (Finset.single_le_sum (f := fun j => x j ^ 2 * W x ^ 4)
    (fun _ _ => by positivity) (Finset.mem_univ i)).trans ?_
  rw [axial_weight_sum]
  exact sub_le_self _ (by positivity)

private theorem axial_weight_same (i j : Fin 3) :
    (∫ x : Space, x i ^ 2 * W x ^ 4) = ∫ x : Space, x j ^ 2 * W x ^ 4 := by
  let e := Equiv.swap i j
  let f := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) e
  have p : MeasurePreserving f volume volume :=
    volume_measurePreserving_piCongrLeft _ e
  have a (x : Space) (k : Fin 3) : f x (e k) = x k :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e x k
  have b (x : Space) : W (f x) = W x := by
    have h := Equiv.sum_comp e (fun k => (f x k)^2)
    simp only [a] at h
    simp only [W, radialWeight, radius3_sq, h]
  have c (x : Space) : f x j = x i := by simpa only [e, Equiv.swap_apply_left] using a x i
  simpa only [b, c] using p.integral_comp' (fun x : Space => x j ^ 2 * W x ^ 4)

theorem axial_radial_weight (i : Fin 3) :
    (∫ x : Space, x i ^ 2 * radialWeight 1 x ^ 4) = π ^ 2 / 24 := by
  have h : Integrable (fun y => W y ^ 3) :=
    Integrable.of_integral_ne_zero (radial_weight_moments.2.1.trans_ne (by positivity))
  have k : Integrable (fun y => W y ^ 4) :=
    Integrable.of_integral_ne_zero (radial_weight_moments.2.2.trans_ne (by positivity))
  have p : (∫ x, ∑ j, x j ^ 2 * W x ^ 4) = (∫ x, W x ^ 3 - W x ^ 4) := by
    simp only [axial_weight_sum]
  rw [integral_finsetSum _ (fun j _ => axial_weight_integrable j), integral_sub h k,
    radial_weight_moments.2.1, radial_weight_moments.2.2] at p
  simp only [axial_weight_same _ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at p
  change (∫ x : Space, x i ^ 2 * W x ^ 4) = _
  linarith

theorem hopfU_weight (t : ℝ) :
    (∫ y, ‖hopfU (slice t y)‖ ^ 2 * radialWeight 1 y ^ 2) = π ^ 2 / 3 := by
  have e (y : Space) : ‖hopfU (slice t y)‖ ^ 2 * W y ^ 2 =
      4 * (y 0 ^ 2 * W y ^ 4 + y 1 ^ 2 * W y ^ 4) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hopfU, div_eq_mul_inv,
      lossDen_slice]
    change (2 * y 0 * W y * (2 * y 0 * W y) + 2 * y 1 * W y * (2 * y 1 * W y)) *
      W y ^ 2 = _
    ring
  change (∫ y, ‖hopfU (slice t y)‖ ^ 2 * W y ^ 2) = _
  simp only [e, integral_const_mul]
  rw [integral_add (axial_weight_integrable _) (axial_weight_integrable _),
    axial_radial_weight, axial_radial_weight]
  ring

theorem hopfU_integrable (t : ℝ) :
    Integrable (fun y => ‖hopfU (slice t y)‖ ^ 2 * radialWeight 1 y ^ 2) :=
  Integrable.of_integral_ne_zero ((hopfU_weight t).trans_ne (by positivity))

theorem hopfV_weight (t : ℝ) :
    (∫ y, ‖hopfV (slice t y)‖ ^ 2 * radialWeight 1 y ^ 2) = π ^ 2 * 2 / 3 := by
  have i : Integrable (fun y => radialWeight 1 y ^ 2) :=
    Integrable.of_integral_ne_zero (radial_weight_moments.1.trans_ne (by positivity))
  have e (y : Space) : ‖hopfV (slice t y)‖ ^ 2 * radialWeight 1 y ^ 2 =
      radialWeight 1 y ^ 2 - ‖hopfU (slice t y)‖ ^ 2 * radialWeight 1 y ^ 2 := by
    linear_combination (radialWeight 1 y ^ 2) * hopf_coordinates (slice t y)
  simp only [e]
  rw [integral_sub i (hopfU_integrable t), radial_weight_moments.1, hopfU_weight]
  ring

theorem hopfV_integrable (t : ℝ) :
    Integrable (fun y => ‖hopfV (slice t y)‖ ^ 2 * radialWeight 1 y ^ 2) :=
  Integrable.of_integral_ne_zero ((hopfV_weight t).trans_ne (by positivity))

theorem hopf_linear_weights : hopfWeight [(1, 0)] = π ^ 2 / 3 ∧
    hopfWeight [(0, 1)] = π ^ 2 * 2 / 3 := by
  simp only [hopfWeight_integral, hopfProduct_cons, hopfProduct_nil, mul_one, hopfLinear_U,
    hopfLinear_V, hopfU_weight, hopfV_weight, and_self]

end Zitter.SelfField
