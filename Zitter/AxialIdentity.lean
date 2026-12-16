/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AxialColumn
import Zitter.DiracContinuity

/-!
# The classical axial divergence identity

Take the imaginary part of the Dirac equation after multiplication by
the chirality matrix. For real vector coupling each potential term
drops out separately. No Maxwell equation, nonzero mass, normalization
or division by a bilinear is used. This is a commuting wave identity.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
private abbrev β₀ := CorrelationCircle.B
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}
variable {t d c : ℝ} {y : Space}

private theorem axial_pair (i : Fin 4) (u d : Col) (b : ℝ) :
    (star u ⬝ᵥ (axialMatrix i).mulVec (Complex.I • d - b • u)).im =
    columnPair u ((axialMatrix i).mulVec d) := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, Complex.sub_im, Complex.smul_im,
    real_quadratic _ _ (axial_adjoint i u u), smul_zero, sub_zero]
  simp [columnPair]

theorem axial_derivative (hψ : ContDiff ℝ 1 ψ) (x : Spacetime) (i j : Fin 4) :
    firstD (fun y => axialCurrent (ψ y) i) j x =
      2 * columnPair (ψ x) ((axialMatrix i).mulVec (firstD ψ j x)) := by
  have h := first_line (hψ.differentiable one_ne_zero) x j
  have w := inner_line h (mulVec_line (axialMatrix i) h)
  have s := columnPair_swap (firstD ψ j x) ((axialMatrix i).mulVec (ψ x))
  unfold columnPair at s
  rw [axial_adjoint] at s
  simp only [zero_smul, add_zero, Complex.add_re, s, ← two_mul] at w
  exact (first_line (((smooth_axial 1 i).comp hψ).differentiable one_ne_zero) x j).unique w

/-- The minimally coupled Dirac equation implies ∂μ A⁽⁵⁾μ = 2mP. -/
theorem axial_divergence (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (x : Spacetime) :
    ∑ i, firstD (fun y => axialCurrent (ψ y) i) i x = 2 * m * pseudoDensity (ψ x) := by
  have h := congrArg (fun v : Col => (star (ψ x) ⬝ᵥ chiralityMatrix.mulVec v).im)
    (contracted_equation eq (hψ.differentiable one_ne_zero) x)
  have e (i) :
      chiralityMatrix.mulVec ((currentMatrix i).mulVec (kineticColumn q a ψ i x)) =
      (axialMatrix i).mulVec (kineticColumn q a ψ i x) :=
    Matrix.mulVec_mulVec _ _ _
  simp only [Matrix.mulVec_sum, e] at h
  simp only [dotProduct_sum, Complex.im_sum, kineticColumn, axial_pair,
    Matrix.mulVec_smul, dotProduct_smul, Complex.smul_im, chirality_beta, smul_eq_mul] at h
  simp only [axial_derivative hψ, ← Finset.mul_sum, h, mul_assoc]

/-- To use a single slice it suffices to know the time derivative
of the axial time component vanishes on that slice. -/
theorem axial_slice (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (ht : ∀ z, firstD (fun w => axialCurrent (ψ w) 0) 0 (slice t z) = 0) (y : Space) :
    ∑ i : Fin 3, pd (fun z => axialCurrent (ψ (slice t z)) i.succ) i y =
      2 * m * pseudoDensity (ψ (slice t y)) := by
  have e := axial_divergence eq hψ (slice t y)
  rw [Fin.sum_univ_succ, ht, zero_add] at e
  rw [← e]
  apply Finset.sum_congr rfl
  intro i _
  exact pd_slice (((smooth_axial 1 i.succ).comp hψ).differentiable one_ne_zero) t y i

/-- Time-independent density matrices suffice. Time-dependent common
phases are allowed. -/
theorem steady_axial_time (hψ : ContDiff ℝ 1 ψ)
    (steady : ∀ z (r : ℝ), densityMatrix (ψ (z + r • basis 0)) = densityMatrix (ψ z))
    (x : Spacetime) : firstD (fun w => axialCurrent (ψ w) 0) 0 x = 0 := by
  have h := first_line (((smooth_axial 1 0).comp hψ).differentiable one_ne_zero) x 0
  have e (r : ℝ) : axialCurrent (ψ (x + r • basis 0)) 0 = axialCurrent (ψ x) 0 := by
    rw [← axial_trace, steady, axial_trace]
  simp only [Function.comp_def, e] at h
  exact h.unique (hasDerivAt_const (0:ℝ) (axialCurrent (ψ x) 0))

end Zitter.SelfField
