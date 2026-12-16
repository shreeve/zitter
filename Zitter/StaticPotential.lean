/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.StationaryBounds

/-!
# Electric and magnetic terms of the stationary self-interaction

Use columns normalized separately at each point with number measure ρ dx.
The matrix here is Φ − α·A, before multiplication by the positive coupling.
The Coulomb kernel and integration by parts enter only in the integral estimates.
-/

noncomputable section
namespace Zitter.SelfField
open CorrelationCircle MeasureTheory
open scoped RealInnerProductSpace

private abbrev Column := Fin 4 → ℂ
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The three spatial components of the matrix current, with Euclidean norm. -/
def current3 (u : Column) : Space := WithLp.toLp 2 fun i => waveCurrent u i.succ

theorem current3_bound (u : Column) (hu : waveCurrent u 0 = 1) : ‖current3 u‖ ≤ 1 := by
  have e := current_square u
  rw [Q_apply, hu] at e
  have h : ‖current3 u‖^2 ≤ 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change waveCurrent u 1 ^ 2 + waveCurrent u 2 ^ 2 + waveCurrent u 3 ^ 2 ≤ 1
    nlinarith [sq_nonneg (scalarDensity u),
      sq_nonneg (2 * (star (u 0) * u 2 + star (u 1) * u 3).im)]
  nlinarith

/-- Electric minus magnetic multiplication, with the spatial signs of
standardCoeffs. -/
def staticAction (φ : ℝ) (a : Space) (u : Column) : Column :=
  φ • u - ∑ i : Fin 3, a i • (A i).mulVec u

theorem static_work (φ : ℝ) (a : Space) (u : Column) :
    (star u ⬝ᵥ staticAction φ a u).re =
      φ * waveCurrent u 0 - ⟪a, current3 u⟫ := by
  simp [staticAction, Fin.sum_univ_three, current3, waveCurrent, dotProduct_sub,
    dotProduct_smul, dotProduct_add, PiLp.inner_apply]
  ring

set_option maxHeartbeats 2500000 in
-- Expand the squared norm and compare all three components of the current.
/-- The square uses the Clifford identity (α·A)² = |A|². -/
theorem static_square (φ : ℝ) (a : Space) (u : Column) :
    waveCurrent (staticAction φ a u) 0 =
      (φ^2 + ‖a‖^2) * waveCurrent u 0 - 2*φ*⟪a, current3 u⟫ := by
  simp [Matrix.vecHead, Matrix.vecTail, staticAction, current3, waveCurrent, A,
    standardCoeffs, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, Fin.sum_univ_four, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply]
  ring

/-- A causal vector potential gives a positive semidefinite potential
matrix whose square is bounded by twice Φ times the matrix itself. -/
theorem static_bounds {φ : ℝ} {a : Space} {u : Column}
    (hu : waveCurrent u 0 = 1) (ha : ‖a‖ ≤ φ) :
    0 ≤ (star u ⬝ᵥ staticAction φ a u).re ∧
    waveCurrent (staticAction φ a u) 0 ≤ 2*φ*(star u ⬝ᵥ staticAction φ a u).re ∧
    waveCurrent (staticAction φ a u) 0 ≤ 4*φ^2 := by
  have i := (abs_real_inner_le_norm a (current3 u)).trans
    ((mul_le_of_le_one_right (norm_nonneg a) (current3_bound u hu)).trans ha)
  obtain ⟨l, h⟩ := abs_le.mp i
  have p := (norm_nonneg a).trans ha
  rw [static_work, static_square, hu]
  exact ⟨by linarith, by nlinarith [norm_nonneg a], by nlinarith [norm_nonneg a]⟩

/-- A lightlike source saturates the vector bound. Alignment annihilates the
column and reversing the field attains the upper factor four. Taking a larger
vector potential would violate the nonnegative work conclusion. -/
theorem static_examples :
    let u : Column := ![1/2, 1/2, -1/2, -1/2]
    let a := current3 u
    waveCurrent u 0 = 1 ∧ ‖a‖ = 1 ∧ staticAction 1 a u = 0 ∧
      waveCurrent (staticAction 1 (-a) u) 0 = 4 ∧
      (star u ⬝ᵥ staticAction 1 (2 • a) u).re < 0 := by
  intro u a
  have h : waveCurrent u 0 = 1 ∧ ‖a‖^2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [a, current3, u, waveCurrent, A, standardCoeffs, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, Fin.sum_univ_four, Complex.mul_re, Complex.mul_im]
  refine ⟨h.1, by nlinarith [h.2, norm_nonneg a], ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> norm_num [staticAction, current3, a, u, waveCurrent, A, standardCoeffs,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four, Complex.real_smul,
      Complex.mul_re, Complex.mul_im]
  · rw [static_square, norm_neg, inner_neg_left, real_inner_self_eq_norm_sq, h.1, h.2]
    norm_num
  · rw [static_work, two_smul, inner_add_left, real_inner_self_eq_norm_sq, h.1, h.2]
    norm_num

variable {X : Type*} [MeasurableSpace X]

/-- The same nonnegative Coulomb kernel acts on the scalar and vector
sources. Averaging causal columns gives a causal potential at each point. -/
theorem field_cone (μ : Measure X) (k : X → ℝ) (u : X → Column)
    (hk : ∀ᵐ x ∂μ, 0 ≤ k x) (hu : ∀ᵐ x ∂μ, waveCurrent (u x) 0 = 1)
    (hi : Integrable k μ) (hj : Integrable (fun x => k x • current3 (u x)) μ) :
    ‖∫ x, k x • current3 (u x) ∂μ‖ ≤ ∫ x, k x ∂μ := by
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hj.norm hi ?_)
  filter_upwards [hk, hu] with x hx hu'
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hx]
  exact mul_le_of_le_one_right hx (current3_bound _ hu')

/-- A single integration-by-parts formula at arbitrary centres gives both
the uniform electric bound and the improved pair bound. The direction field
is antisymmetric. Its value on the diagonal can be zero. -/
theorem coulomb_from_centres {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (μ : Measure X) [IsProbabilityMeasure μ] (w : X → E)
    (u : X × X → E) (φ : X → ℝ) {P : ℝ} (hP : 0 ≤ P)
    (hi : Integrable w μ) (hs : Integrable (fun x => ‖w x‖ ^ 2) μ)
    (hp : (∫ x, ‖w x‖ ^ 2 ∂μ) ≤ P ^ 2)
    (hu : ∀ z, ‖u z‖ ≤ 1) (ha : ∀ z, u z.swap = -u z)
    (hj : Integrable (fun z => ⟪u z, w z.1⟫) (μ.prod μ))
    (hc : ∀ y, Integrable (fun x => ⟪u (x, y), w x⟫) μ)
    (centreIBP : ∀ y, (∫ x, ⟪u (x, y), w x⟫ ∂μ) = -φ y) :
    (∀ y, φ y ≤ P) ∧ 2 * (∫ x, φ x ∂μ)^2 ≤ P^2 := by
  constructor
  · intro y
    have e := direction_bound μ (fun x => u (x, y)) w (ae_of_all μ fun x => hu _) (hc y) hs
    rw [centreIBP] at e
    nlinarith
  · have e := antisymmetric_bound μ w u hi hs hu ha hj
    rw [integral_prod_symm _ hj] at e
    simp only [centreIBP, integral_neg, neg_sq] at e
    linarith [sq_nonneg ‖∫ x, w x ∂μ‖]

end Zitter.SelfField
