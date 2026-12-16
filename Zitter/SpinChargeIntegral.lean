/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpinChargePoint
import Zitter.SliceSobolev

/-!
# Integrated charge including the spin term

K, A, E and H below are squared norms of the Killing generator,
spinor, covariant derivative and derivative of a regularized amplitude.
J and U are the two signed terms of the tested Kosmann identity.
The differential-geometric derivation of that identity, the spectral
inputs and the action normalization are in the companion note.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
variable {K A E H J U : X → ℝ} {q d b R : ℝ}

private theorem charge_square {r s a e h j v : ℝ} (hd : 0 ≤ h)
    (he : h ≤ e) (ha : 0 ≤ a) (hu : j ^ 2 ≤ r * (e - h))
    (hv : v ^ 2 ≤ r * (4 * s ^ 2 * a + h)) :
    0 ≤ 8 * e + 8 * s ^ 2 * a - 6 * h ∧ (2 * j - v) ^ 2 ≤ r * (8 * e + 8 * s ^ 2 * a - 6 * h) := by
  constructor
  · linarith [mul_nonneg (sq_nonneg s) ha]
  · linarith only [hu, hv, sq_nonneg (2 * j + v)]

/-- Charge estimate after testing the spinorial Lie derivative.
Inputs are the tested identity, pointwise orbital and Clifford estimates,
unit probability and the integrated Lichnerowicz relation. The parameter
b is the tested overlap. R is the probability-weighted scalar curvature. -/
theorem spin_charge_integral (ik : Integrable K ν) (ia : Integrable A ν)
    (ie : Integrable E ν) (ih : Integrable H ν)
    (iu : Integrable (fun x => 2 * J x - U x) ν)
    (hk : ∀ x, 0 ≤ K x) (ha : ∀ x, 0 ≤ A x) (hh : ∀ x, H x ∈ Icc 0 (E x))
    (hj : ∀ x, J x ^ 2 ≤ K x * (E x - H x))
    (hv : ∀ x, U x ^ 2 ≤ K x * (4 * d ^ 2 * A x + H x))
    (ht : (∫ x, 2 * J x - U x ∂ν) = 4 * q * b)
    (hn : (∫ x, A x ∂ν) = 1) (hl : (∫ x, E x ∂ν) = d ^ 2 - R / 4) :
    q ^ 2 * b ^ 2 ≤ (∫ x, K x ∂ν) * (d ^ 2 - R / 8 - 3 / 8 * (∫ x, H x ∂ν)) := by
  let W (x : X) := 8 * E x + 8 * d ^ 2 * A x - 6 * H x
  have iw : Integrable W ν :=
    ((ie.const_mul 8).add (ia.const_mul (8 * d ^ 2))).sub (ih.const_mul 6)
  have hw (x : X) := charge_square (hh x).1 (hh x).2 (ha x) (hj x) (hv x)
  have he := SelfField.integral_sq_of_pointwise ik iw iu hk
    (fun x => (hw x).1) (fun x => (hw x).2)
  have he' : (∫ x, W x ∂ν) = 8 * (d ^ 2 - R / 4) + 8 * d ^ 2 - 6 * (∫ x, H x ∂ν) := by
    unfold W
    erw [integral_sub ((ie.const_mul 8).add (ia.const_mul (8 * d ^ 2))) (ih.const_mul 6),
      integral_add (ie.const_mul 8) (ia.const_mul (8 * d ^ 2)), integral_const_mul,
      integral_const_mul, integral_const_mul, hn, hl, mul_one]
  rw [ht, he'] at he
  linarith only [he]

end Zitter.MassScale
