/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Mathlib

/-!
# Integrating a trace-free quadratic polynomial over a four-ball

Invariance of volume under individual reflections removes every linear
and mixed term. Coordinate permutations make all diagonal integrals equal.
Thus only the constant term of a trace-free quadratic survives, for any
continuous radial weight. The radius is finite throughout.
-/

noncomputable section
namespace Zitter.Vertex
open MeasureTheory Set Metric

abbrev FourSpace := EuclideanSpace ℝ (Fin 4)

private lemma rotation (R : ℝ) (e : FourSpace ≃ₗᵢ[ℝ] FourSpace) (f : FourSpace → ℝ) :
    (∫ x in ball (0 : FourSpace) R, f (e x)) = ∫ x in ball (0 : FourSpace) R, f x := by
  have h : e ⁻¹' ball (0 : FourSpace) R = ball (0 : FourSpace) R := by
    ext x
    simp [mem_ball]
  have t := (e.measurePreserving.restrict_preimage (s := ball 0 R) measurableSet_ball)
    |>.integral_comp e.toHomeomorph.measurableEmbedding f
  change (∫ x in e ⁻¹' ball (0 : FourSpace) R, f (e x)) = _ at t
  rwa [h] at t

private lemma first_zero (R : ℝ) (w : ℝ → ℝ) (i : Fin 4) :
    (∫ x in ball (0 : FourSpace) R, w ‖x‖ * x i) = 0 := by
  have h := rotation R (LinearIsometryEquiv.neg ℝ) (fun x => w ‖x‖ * x i)
  change (∫ x in ball (0 : FourSpace) R, w ‖-x‖ * (-x) i) = _ at h
  simp only [norm_neg, PiLp.neg_apply, mul_neg, integral_neg] at h
  linarith

private lemma mixed_zero (R : ℝ) (w : ℝ → ℝ) {i j : Fin 4} (ne : i ≠ j) :
    (∫ x in ball (0 : FourSpace) R, w ‖x‖ * x i * x j) = 0 := by
  let signs := fun k : Fin 4 => if k = i then (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ)
    else LinearIsometryEquiv.refl ℝ ℝ
  let e : FourSpace ≃ₗᵢ[ℝ] FourSpace := LinearIsometryEquiv.piLpCongrRight 2 signs
  have a (x : FourSpace) : e x i = -x i := by simp [e,signs]
  have b (x : FourSpace) : e x j = x j := by simp [e,signs, ne.symm]
  have h := rotation R e (fun x => w ‖x‖ * x i * x j)
  simp only [e.norm_map, a, b, mul_neg, neg_mul, integral_neg] at h
  linarith

private lemma diagonal (R : ℝ) (w : ℝ → ℝ) (i : Fin 4) :
    (∫ x in ball (0 : FourSpace) R, w ‖x‖ * x i * x i) =
      ∫ x in ball (0 : FourSpace) R, w ‖x‖ * x 0 * x 0 := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 4) i)
  have t (x : FourSpace) : e x 0 = x i := by
    change x ((Equiv.swap (0 : Fin 4) i).symm 0) = _
    simp
  have h := rotation R e (fun x => w ‖x‖ * x 0 * x 0)
  simpa only [e.norm_map, t] using h

private lemma compact_int {f : FourSpace → ℝ} (R : ℝ) (h : Continuous f) :
    IntegrableOn f (ball 0 R) :=
  (h.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall

private theorem linear_zero (R : ℝ) {w : ℝ → ℝ} (hw : Continuous w) (a : Fin 4 → ℝ) :
    (∫ x in ball (0 : FourSpace) R, w ‖x‖ * (∑ i, x i * a i)) = 0 := by
  have i (k : Fin 4) (_ : k ∈ Finset.univ) :
      IntegrableOn (fun x : FourSpace => w ‖x‖ * (x k * a k)) (ball 0 R) :=
    compact_int R (by fun_prop)
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ i]
  apply Finset.sum_eq_zero
  intro k _
  simp_rw [← mul_assoc, integral_mul_const, first_zero, zero_mul]

private theorem quadratic_zero (R : ℝ) {w : ℝ → ℝ} (hw : Continuous w)
    (b : Fin 4 → Fin 4 → ℝ) (hb : ∑ i, b i i = 0) :
    (∫ x in ball (0 : FourSpace) R, w ‖x‖ * (∑ i, ∑ j, (x i * x j) * b i j)) = 0 := by
  have i (k : Fin 4) (_ : k ∈ Finset.univ) :
      IntegrableOn (fun x : FourSpace => ∑ j, w ‖x‖ * ((x k*x j) * b k j)) (ball 0 R) :=
    compact_int R (by fun_prop)
  have j (k l : Fin 4) (_ : l ∈ Finset.univ) :
      IntegrableOn (fun x : FourSpace => w ‖x‖ * ((x k*x l) * b k l)) (ball 0 R) :=
    compact_int R (by fun_prop)
  let A := ∫ x in ball (0 : FourSpace) R, w ‖x‖ * x 0 * x 0
  have e (k : Fin 4) : (∫ x in ball (0 : FourSpace) R, ∑ l, w ‖x‖ * ((x k*x l) * b k l)) =
      A * b k k := by
    rw [integral_finsetSum _ (j k), Finset.sum_eq_single k]
    · simp_rw [← mul_assoc, integral_mul_const, diagonal]
      rfl
    · intro l _ ne
      simp_rw [← mul_assoc, integral_mul_const, mixed_zero R w ne.symm, zero_mul]
    · simp
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ i]
  simp_rw [e]
  rw [← Finset.mul_sum, hb, mul_zero]

/-- Exact Euclidean cancellation on a finite ball. The condition on b
is a zero trace, not a pointwise cancellation of the quadratic terms. -/
theorem radial_quadratic (R : ℝ) {w : ℝ → ℝ} (hw : Continuous w) (c : ℝ) (a : Fin 4 → ℝ)
    (b : Fin 4 → Fin 4 → ℝ) (hb : ∑ i, b i i = 0) :
    (∫ x in ball (0 : FourSpace) R, w ‖x‖ *
      (c + (∑ i, x i * a i) + ∑ i, ∑ j, (x i * x j) * b i j)) =
        (∫ x in ball (0 : FourSpace) R, w ‖x‖) * c := by
  have i : IntegrableOn (fun x : FourSpace => w ‖x‖ * c) (ball 0 R) :=
    compact_int R (by fun_prop)
  have j : IntegrableOn (fun x : FourSpace => w ‖x‖ * ∑ k, x k * a k) (ball 0 R) :=
    compact_int R (by fun_prop)
  have k : IntegrableOn (fun x : FourSpace => w ‖x‖ * ∑ s, ∑ t, (x s * x t) * b s t) (ball 0 R) :=
    compact_int R (by fun_prop)
  simp_rw [mul_add]
  have h : IntegrableOn (fun x : FourSpace => w ‖x‖ * c + w ‖x‖ * ∑ l, x l * a l)
      (ball 0 R) := i.add j
  rw [integral_add h k, integral_add i j, linear_zero R hw a, quadratic_zero R hw b hb,
    integral_mul_const, add_zero, add_zero]

end Zitter.Vertex
