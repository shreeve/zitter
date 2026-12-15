/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpatialTest

/-!
# The energy cost of keeping charge in a moving region

Use a compact scalar test in Gauss's law. The charge density is number
charge and is nonnegative for either sign of q. The square estimate
uses the full, time-dependent Maxwell energy.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

theorem smooth_slice (t : ℝ) : ContDiff ℝ 1 (slice t) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_apply ℝ (fun _ => ℝ) (0 : Fin 3)
  · exact contDiff_apply ℝ (fun _ => ℝ) (1 : Fin 3)
  · exact contDiff_apply ℝ (fun _ => ℝ) (2 : Fin 3)

theorem smooth_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Spacetime → E} (hf : ContDiff ℝ 2 f) (i : Fin 4) :
    ContDiff ℝ 1 (firstD f i) :=
  (hf.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

theorem smooth_strength (ha : ContDiff ℝ 2 a) (i j : Fin 4) :
    ContDiff ℝ 1 (strength a i j) := by
  have hi := smooth_partial ha i
  have hj := smooth_partial ha j
  unfold strength
  exact (contDiff_const.mul (contDiff_pi.mp hi j)).sub
    (contDiff_const.mul (contDiff_pi.mp hj i))

/-- The time component of the Maxwell source equation on a spatial
slice. Fᵢ₀ has the sign of minus the electric field in these conventions. -/
theorem gauss_slice (src : MaxwellSource q a ψ) (ha : ContDiff ℝ 2 a)
    (t : ℝ) (x : Space) :
    ∑ i : Fin 3, pd (fun y => strength a i.succ 0 (slice t y)) i x =
      -(q * waveCurrent (ψ (slice t x)) 0) := by
  have e := src.divergence ha (slice t x) 0
  have d (i : Fin 3) : pd (fun y => strength a i.succ 0 (slice t y)) i x =
      dStrength a i.succ i.succ 0 (slice t x) := by
    have h := (smooth_strength ha i.succ 0).differentiable one_ne_zero
    rw [pd_slice h]
    exact (first_line h (slice t x) i.succ).unique (strength_line ha _ _ _ _)
  have z : dStrength a 0 0 0 (slice t x) = 0 := by rw [dStrength, sub_self]
  simp only [Fin.sum_univ_four, z, η, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at e
  simp only [d, Fin.sum_univ_three, show (0 : Fin 3).succ = 1 from rfl,
    show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl]
  linarith

private theorem grad_prod (ha : ContDiff ℝ 2 a) {f : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (t : ℝ) (k : Fin 3) :
    Integrable (fun x => pd f k x * strength a k.succ 0 (slice t x)) :=
  ((continuous_pd hf k).mul ((smooth_strength ha _ _).continuous.comp
    (smooth_slice t).continuous)).integrable_of_hasCompactSupport
      (hasCompactSupport_pd hc k).mul_right

theorem grad_square {f : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (k : Fin 3) : Integrable (fun x => pd f k x ^ 2) := by
  simp only [sq]
  exact ((continuous_pd hf k).mul (continuous_pd hf k)).integrable_of_hasCompactSupport
    (hasCompactSupport_pd hc k).mul_right

private theorem grad_bound (a : Pot) (t v : ℝ) (f : Space → ℝ) (x : Space) :
    2 * v * (∑ k, pd f k x * strength a k.succ 0 (slice t x)) ≤
      v ^ 2 * (∑ k, pd f k x ^ 2) + 2 * radiationStress a 0 0 (slice t x) := by
    have step (k : Fin 3) : 2 * v * (pd f k x * strength a k.succ 0 (slice t x)) ≤
        v ^ 2 * pd f k x ^ 2 + strength a k.succ 0 (slice t x) ^ 2 :=
      by nlinarith only [sq_nonneg (v * pd f k x - strength a k.succ 0 (slice t x))]
    have e := Finset.sum_le_sum (s := Finset.univ) (fun k _ => step k)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at e
    apply e.trans
    gcongr
    rw [radiation_energy]
    simp only [Fin.sum_univ_three, show (0 : Fin 3).succ = 1 from rfl,
      show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl]
    linarith [sq_nonneg (strength a 1 2 (slice t x)), sq_nonneg (strength a 2 3 (slice t x)),
      sq_nonneg (strength a 3 1 (slice t x))]

private theorem integrate_bound {X : Type*} [MeasureSpace X]
    (g h : Fin 3 → X → ℝ) (e : X → ℝ)
    (hi : ∀ k, Integrable (g k)) (hj : ∀ k, Integrable (h k)) (he : Integrable e) (v : ℝ)
    (ineq : ∀ x, 2 * v * (∑ k, g k x) ≤ v ^ 2 * (∑ k, h k x) + 2 * e x) :
    2 * v * (∑ k, ∫ x, g k x) ≤ v ^ 2 * (∑ k, ∫ x, h k x) + 2 * ∫ x, e x := by
  have i := integrable_finsetSum Finset.univ (fun k _ => hi k)
  have j := integrable_finsetSum Finset.univ (fun k _ => hj k)
  rw [← integral_finsetSum _ (fun k _ => hi k), ← integral_finsetSum _ (fun k _ => hj k),
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (j.const_mul (v ^ 2)) (he.const_mul 2)]
  exact integral_mono (i.const_mul _) ((j.const_mul _).add (he.const_mul _)) ineq

/-- Test Gauss's law and complete a square. No time-independence,
gauge choice at infinity or sign of the electric charge is required
in the estimate. The source uses the project's Lorenz gauge. -/
theorem gauss_test (src : MaxwellSource q a ψ) (ha : ContDiff ℝ 2 a)
    (t : ℝ) (he : Integrable (fun x => radiationStress a 0 0 (slice t x)))
    {f : Space → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v : ℝ) :
    2 * v * (q * ∫ x, f x * waveCurrent (ψ (slice t x)) 0) ≤
      v ^ 2 * (∑ k, ∫ x, pd f k x ^ 2) + 2 * ∫ x, radiationStress a 0 0 (slice t x) := by
  let F := fun (k : Fin 3) x => strength a k.succ 0 (slice t x)
  have smooth (k) : ContDiff ℝ 1 (F k) := (smooth_strength ha _ _).comp (smooth_slice t)
  have ib := test_divergence smooth hf hc (gauss_slice src ha t)
  have split (x) : f x * -(q * waveCurrent (ψ (slice t x)) 0) =
      -(q * (f x * waveCurrent (ψ (slice t x)) 0)) := by ring
  simp only [split, integral_neg, integral_const_mul, neg_inj] at ib
  rw [ib]
  exact integrate_bound (fun k x => pd f k x * F k x) (fun k x => pd f k x ^ 2)
    _ (grad_prod ha hf hc t) (grad_square hf hc) he v (grad_bound a t v f)

end Zitter.SelfField
