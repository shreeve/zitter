/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.MaxwellScaling
import Zitter.DiracGreen
import Zitter.DilationTest

/-!
# Scaling the full electric minus magnetic interaction

A unit-preserving spatial compression multiplies the double integral by
the inverse length factor. Both densities in the numerator and the
Jacobian of each copy of space are included.
-/

noncomputable section
namespace Zitter.SelfField
open CorrelationCircle MeasureTheory
open scoped RealInnerProductSpace

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Column := Fin 4 → ℂ

/-- The Lorentz contraction of two number currents. -/
def pairSource (u v : Column) : ℝ :=
  waveCurrent u 0 * waveCurrent v 0 - ⟪current3 u, current3 v⟫

theorem causal_current (u : Column) : ‖current3 u‖ ≤ waveCurrent u 0 := by
  have h0 : 0 ≤ waveCurrent u 0 :=
    (column_norm_sq (WithLp.toLp 2 u)).symm ▸ sq_nonneg _
  rw [← sq_le_sq₀ (norm_nonneg _) h0, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  change waveCurrent u 1 ^ 2 + waveCurrent u 2 ^ 2 + waveCurrent u 3 ^ 2 ≤ waveCurrent u 0 ^ 2
  have e := current_square u
  rw [Q_apply] at e
  nlinarith [sq_nonneg (scalarDensity u),
    sq_nonneg (2 * (star (u 0) * u 2 + star (u 1) * u 3).im)]

theorem pairSource_nonneg (u v : Column) : 0 ≤ pairSource u v := by
  apply sub_nonneg.mpr
  exact (real_inner_le_norm _ _).trans (mul_le_mul (causal_current u) (causal_current v)
    (norm_nonneg _) ((norm_nonneg _).trans (causal_current _)))

/-- There are nonzero columns giving zero interaction and others giving
positive interaction. -/
theorem pairSource_examples :
    pairSource ![1, 0, 0, -1] ![1, 0, 0, -1] = 0 ∧
    pairSource ![1, 0, 0, -1] ![1, 0, 0, 1] = 8 := by
  norm_num [pairSource, current3, waveCurrent, A, standardCoeffs, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]

/-- Complete double integral before the coupling and the energy factor 1/2. -/
def coulombPair (ψ : Space → Column) : ℝ :=
  ∫ x, ∫ y, pairSource (ψ x) (ψ y) / ‖x - y‖

theorem coulombPair_nonneg (ψ : Space → Column) : 0 ≤ coulombPair ψ :=
  integral_nonneg fun _ => integral_nonneg fun _ =>
    div_nonneg (pairSource_nonneg _ _) (norm_nonneg _)

private theorem pairSource_smul (r : ℝ) (u v : Column) :
    pairSource (r • u) (r • v) = r^4 * pairSource u v := by
  have k (x : Column) : current3 (r • x) = r^2 • current3 x := by
    ext i
    simp [current3, current_smul]
  rw [pairSource, pairSource, k, k, current_smul, current_smul, real_inner_smul_left,
    real_inner_smul_right, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- This is the Coulomb diagonal scaling used by dilation_test. -/
theorem coulombPair_scale {r : ℝ} (hr : 0 < r) (ψ : Space → Column) :
    coulombPair (fun x => (r * Real.sqrt r) • ψ (r • x)) = r * coulombPair ψ := by
  let f := fun x y => pairSource (ψ x) (ψ y) / ‖x - y‖
  have point (x y : Space) :
      pairSource ((r * Real.sqrt r) • ψ (r • x)) ((r * Real.sqrt r) • ψ (r • y)) /
        ‖x - y‖ = r^7 * f (r • x) (r • y) := by
    unfold f
    rw [pairSource_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      mul_pow, show Real.sqrt r ^ 4 = r^2 by rw [show 4 = 2*2 by decide, pow_mul,
        Real.sq_sqrt hr.le]]
    rw [div_mul_eq_div_div]
    field_simp
  have scale (g : Space → ℝ) :
      (∫ x : Space, g (r • x)) = (r^3)⁻¹ * ∫ x, g x := by
    rw [Measure.integral_comp_smul_of_nonneg volume g r (hR := hr.le),
      finrank_euclideanSpace_fin, smul_eq_mul]
  unfold coulombPair
  simp only [point, integral_const_mul]
  have inner (x) : (∫ y, f (r • x) (r • y)) = (r^3)⁻¹ * ∫ y, f (r • x) y :=
    scale (f (r • x))
  simp only [inner, integral_const_mul]
  rw [scale (fun x => ∫ y, f x y)]
  unfold f
  field_simp

end Zitter.SelfField
