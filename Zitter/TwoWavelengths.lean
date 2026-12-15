/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.FreeDirac

/-!
# One positive classical current cannot reproduce two Dirac transition amplitudes

Units ħ = c = 1. In the Breit frame compare the sine component of the transverse
current at transfer Q with the cosine component of charge at 2Q. The proposed
classical interpretation uses the same normalized, single-sign charge distribution
and speed-bounded flow for both probes. The Dirac quantities are transition matrix
elements between unit-normalized free spinors, not static Sachs form factors.
-/

noncomputable section

namespace Zitter.TwoWavelengths

open MeasureTheory

/-- In a classical model θ = Q x, with x the position along the transfer axis,
and v the transverse velocity component. P is charge divided by total charge.
The inequality follows by averaging (v sin θ - J)² ≥ 0 and using v² ≤ 1. -/
theorem classical {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ v : Ω → ℝ) (speed : ∀ a, v a ^ 2 ≤ 1)
    (hi : Integrable (fun a => v a * Real.sin (θ a)) P)
    (hf : Integrable (fun a => Real.cos (2 * θ a)) P)
    {J F : ℝ} (hj : (∫ a, v a * Real.sin (θ a) ∂P) = J)
    (he : (∫ a, Real.cos (2 * θ a) ∂P) = F) :
    2 * J ^ 2 + F ≤ 1 := by
  have h := integral_mono ((hi.const_mul (4 * J)).add hf)
      (integrable_const (1 + 2 * J ^ 2)) (by
    intro a
    change 4 * J * (v a * Real.sin (θ a)) + Real.cos (2 * θ a) ≤ 1 + 2 * J ^ 2
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (θ a), sq_nonneg (J - v a * Real.sin (θ a)),
      mul_nonneg (sub_nonneg.mpr (speed a)) (sq_nonneg (Real.sin (θ a)))])
  simp only [Pi.add_apply] at h
  rw [integral_add (hi.const_mul (4 * J)) hf, integral_const_mul, hj, he, integral_const] at h
  simp only [probReal_univ, one_smul] at h
  linarith

/-- Unnormalized spin-up eigenvector at p = (mx,0,0) with E = ms, s² = 1+x². -/
def w (s x : ℝ) : Fin 4 → ℂ := ![↑s + 1, 0, 0, -↑x]

/-- Check both signs of momentum using the existing free Hamiltonian. -/
theorem eigen (m s x : ℝ) (hs : s ^ 2 = 1 + x ^ 2) :
    (freeHamiltonian standardCoeffs m ![m * x, 0, 0]).mulVec (w s x) = (m * s) • w s x := by
  have sq : (s : ℂ) ^ 2 = 1 + (x : ℂ) ^ 2 := by exact_mod_cast hs
  funext i
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, freeHamiltonian, standardCoeffs, Fin.isValue,
      Matrix.cons_val_zero, Matrix.smul_of, Matrix.smul_cons, Complex.real_smul, mul_one,
      smul_zero, Matrix.smul_empty, smul_neg, Matrix.cons_val_succ, Fin.sum_univ_three,
      Complex.ofReal_mul, Matrix.cons_val_one, zero_smul, add_zero, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.add_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, w, Fin.sum_univ_four, mul_zero, zero_add,
      mul_neg, neg_mul, neg_neg, Pi.smul_apply, smul_add, zero_mul, neg_zero]
  all_goals first | ring1 | linear_combination -(m : ℂ) * sq

/-- The common squared norm of the ±x spinors. -/
theorem norm_sq (s x : ℝ) (hs : s ^ 2 = 1 + x ^ 2) :
    star (w s x) ⬝ᵥ w s x = (2 : ℂ) * s * (s + 1) := by
  have sq : (s : ℂ) ^ 2 = 1 + (x : ℂ) ^ 2 := by exact_mod_cast hs
  simp [dotProduct, Fin.sum_univ_four, w]
  linear_combination -sq

/-- Charge and transverse current use the identity and α_y. Common normalization
is division by 2s(s+1). Here Q = 2mx and the charge factor is stripped off. -/
theorem transition (s x : ℝ) (hs : s ^ 2 = 1 + x ^ 2) (hp : 0 < s) :
    (star (w s x) ⬝ᵥ w s (-x)) / (2 * (s : ℂ) * (s + 1)) = ↑(1 / s : ℝ) ∧
    (star (w s x) ⬝ᵥ (standardCoeffs 2).mulVec (w s (-x))) / (2 * (s : ℂ) * (s + 1)) =
      Complex.I * ↑(x / s : ℝ) := by
  have sq : (s : ℂ) ^ 2 = 1 + (x : ℂ) ^ 2 := by exact_mod_cast hs
  have nz : (s : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have nz' : (s : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : s + 1 ≠ 0)
  constructor
  · simp [w, dotProduct, Fin.sum_univ_four]
    field_simp
    linear_combination sq
  · simp [w, standardCoeffs, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    field_simp
    ring

/-- Taking J at x = Q/(2m) and F at 2x violates the classical bound at every
nonzero transfer. The positive discrepancy does not require a series expansion. -/
theorem violation {x : ℝ} (hx : x ≠ 0) :
    1 < 2 * (x / Real.sqrt (1 + x ^ 2)) ^ 2 + 1 / Real.sqrt (1 + (2 * x) ^ 2) := by
  let t := Real.sqrt (1 + (2 * x) ^ 2)
  have sq : t ^ 2 = 1 + (2 * x) ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : 1 < t := by
    have hp : 0 < t := by unfold t; positivity
    nlinarith [sq_pos_of_ne_zero hx]
  have ht : 0 < t := by linarith
  rw [div_pow, Real.sq_sqrt (by positivity)]
  change 1 < 2 * (x ^ 2 / (1 + x ^ 2)) + 1 / t
  have key : 1 - 1 / t = 4 * x ^ 2 / (t * (t + 1)) := by
    field_simp
    nlinarith
  rw [← sub_lt_iff_lt_add, key]
  field_simp
  nlinarith [mul_pos (sq_pos_of_ne_zero hx) (show 0 < t - 1 + 2 * x ^ 2 by nlinarith),
    congrArg (fun a : ℝ => a * x ^ 2) sq]

/-- No single classical flow can reproduce both normalized Dirac amplitudes
at transfers Q and 2Q, where x = Q/(2m). -/
theorem no_common_flow {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ v : Ω → ℝ) (speed : ∀ a, v a ^ 2 ≤ 1)
    (hi : Integrable (fun a => v a * Real.sin (θ a)) P)
    (hf : Integrable (fun a => Real.cos (2 * θ a)) P)
    {x : ℝ} (hx : x ≠ 0) :
    ¬ ((∫ a, v a * Real.sin (θ a) ∂P) = x / Real.sqrt (1 + x ^ 2) ∧
       (∫ a, Real.cos (2 * θ a) ∂P) = 1 / Real.sqrt (1 + (2 * x) ^ 2)) :=
  fun h => (violation hx).not_ge (classical P θ v speed hi hf h.1 h.2)

end Zitter.TwoWavelengths
