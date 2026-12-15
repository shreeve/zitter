/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.StaticPotential

/-!
# A cancellation for the magnetic part of the static Dirac potential

Use the normalized number law μ and the static potentials with the coupling
removed. Test −ΔA = 4π j ρ on ΦA and −ΔΦ = 4πρ on |A|². A product rule
eliminates the mixed gradients and leaves only a positive field integral.
The weak Poisson tests are inputs. The product rule and the cancellation
are proved below.
-/

noncomputable section
namespace Zitter.SelfField
open CorrelationCircle MeasureTheory
open scoped RealInnerProductSpace

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Column := Fin 4 → ℂ

/-- Pointwise Euclidean contraction of gradients over the three spatial
directions. Applies both to real functions and to vector potentials. -/
def gradPair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f g : Space → E) (x : Space) : ℝ :=
  ∑ i : Fin 3, ⟪fderiv ℝ f x (EuclideanSpace.single i 1),
    fderiv ℝ g x (EuclideanSpace.single i 1)⟫

theorem gradPair_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Space → E) (x : Space) : 0 ≤ gradPair f f x :=
  Finset.sum_nonneg fun _ _ => real_inner_self_nonneg

theorem gradPair_product {φ : Space → ℝ} {a : Space → Space} {x : Space}
    (hφ : DifferentiableAt ℝ φ x) (ha : DifferentiableAt ℝ a x) :
    2 * gradPair a (φ • a) x =
    2 * φ x * gradPair a a x + gradPair φ (fun y => ⟪a y, a y⟫) x := by
  unfold gradPair
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_smul hφ ha, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, fderiv_inner_apply ℝ ha ha, real_inner_comm (a x),
    Real.inner_apply]
  ring

/-- Magnetic energy is nonnegative by testing the vector Poisson equation
on the vector potential itself. -/
theorem magnetic_nonneg (μ : Measure Space) (a j : Space → Space)
    (test : (∫ x, gradPair a a x) = 4 * Real.pi * ∫ x, ⟪a x, j x⟫ ∂μ) :
    0 ≤ ∫ x, ⟪a x, j x⟫ ∂μ := by
  have h : 0 ≤ 4 * Real.pi * ∫ x, ⟪a x, j x⟫ ∂μ :=
    test ▸ integral_nonneg (gradPair_nonneg a)
  exact nonneg_of_mul_nonneg_right h (by positivity : 0 < 4 * Real.pi)

/-- The weighted weak Poisson equations determine the complete magnetic
correction, including its sign. The extra integral is over ordinary volume. -/
theorem magnetic_identity (μ : Measure Space) (φ : Space → ℝ) (a j : Space → Space)
    (hφ : Differentiable ℝ φ) (ha : Differentiable ℝ a)
    (hi : Integrable (fun x => φ x * gradPair a a x))
    (he : Integrable (gradPair φ (fun y => ⟪a y, a y⟫)))
    (scalarTest : (∫ x, gradPair φ (fun y => ⟪a y, a y⟫) x) =
      4 * Real.pi * ∫ x, ‖a x‖ ^ 2 ∂μ)
    (vectorTest : (∫ x, gradPair a (φ • a) x) =
      4 * Real.pi * ∫ x, φ x * ⟪a x, j x⟫ ∂μ) :
    2 * (∫ x, φ x * ⟪a x, j x⟫ ∂μ) =
      (∫ x, ‖a x‖ ^ 2 ∂μ) + (∫ x, φ x * gradPair a a x) / (2 * Real.pi) := by
  have h : (∫ x, 2 * gradPair a (φ • a) x) =
      ∫ x, 2 * (φ x * gradPair a a x) + gradPair φ (fun y => ⟪a y, a y⟫) x := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [gradPair_product (hφ x) (ha x), mul_assoc]
  rw [integral_const_mul, integral_add (hi.const_mul 2) he, integral_const_mul,
    scalarTest, vectorTest] at h
  have hp := Real.pi_pos
  field_simp
  linarith

/-- Work and squared norm of the unscaled static matrix, with j the
spatial current of the normalized column. Inputs are the electric and
cone bounds, first derivatives, integrability and three weak Poisson tests.
In particular dropping A in the squared norm gives an upper bound *after*
integration. The pointwise inequality in that direction fails. -/
theorem poisson_bounds (μ : Measure Space) [IsProbabilityMeasure μ]
    (φ : Space → ℝ) (a : Space → Space) (u : Space → Column) {P : ℝ}
    (hu : ∀ᵐ x ∂μ, waveCurrent (u x) 0 = 1)
    (cone : ∀ x, ‖a x‖ ≤ φ x) (peak : ∀ x, φ x ≤ P)
    (hφ : Differentiable ℝ φ) (ha : Differentiable ℝ a)
    (hj : Integrable (fun x => ⟪a x, current3 (u x)⟫) μ)
    (hi : Integrable (fun x => φ x * gradPair a a x))
    (he : Integrable (gradPair φ (fun y => ⟪a y, a y⟫)))
    (scalarTest : (∫ x, gradPair φ (fun y => ⟪a y, a y⟫) x) =
      4 * Real.pi * ∫ x, ‖a x‖ ^ 2 ∂μ)
    (vectorTest : (∫ x, gradPair a (φ • a) x) =
      4 * Real.pi * ∫ x, φ x * ⟪a x, current3 (u x)⟫ ∂μ)
    (energyTest : (∫ x, gradPair a a x) =
      4 * Real.pi * ∫ x, ⟪a x, current3 (u x)⟫ ∂μ) :
    let work := ∫ x, (star (u x) ⬝ᵥ staticAction (φ x) (a x) (u x)).re ∂μ
    let square := ∫ x, waveCurrent (staticAction (φ x) (a x) (u x)) 0 ∂μ
    0 ≤ work ∧ work ≤ (∫ x, φ x ∂μ) ∧ square ≤ P * ∫ x, φ x ∂μ := by
  intro work square
  have pos (x) := (norm_nonneg (a x)).trans (cone x)
  have sup : ∀ᵐ x ∂μ, ‖φ x‖ ≤ P := ae_of_all μ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (pos x)]
    exact peak x
  have hf : Integrable φ μ :=
    (integrable_const P).mono' hφ.continuous.aestronglyMeasurable sup
  have hf2 : Integrable (fun x => φ x ^ 2) μ := by
    simp only [sq]
    exact hf.bdd_mul hf.aestronglyMeasurable sup
  have ha2 : Integrable (fun x => ‖a x‖ ^ 2) μ := by
    refine hf2.mono' (ha.continuous.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (cone x) 2
  have hw : work = (∫ x, φ x ∂μ) - ∫ x, ⟪a x, current3 (u x)⟫ ∂μ := by
    rw [← integral_sub hf hj]
    refine integral_congr_ae ?_
    filter_upwards [hu] with x hx
    rw [static_work, hx, mul_one]
  refine ⟨integral_nonneg_of_ae (hu.mono fun x hx => (static_bounds hx (cone x)).1),
    hw.trans_le (sub_le_self _ (magnetic_nonneg μ a (fun x => current3 (u x)) energyTest)), ?_⟩
  have hsq : square = (∫ x, φ x ^ 2 ∂μ) + (∫ x, ‖a x‖ ^ 2 ∂μ) -
      2 * ∫ x, φ x * ⟪a x, current3 (u x)⟫ ∂μ := by
    erw [← integral_add hf2 ha2, ← integral_const_mul,
      ← integral_sub (hf2.add ha2) ((hj.bdd_mul hf.aestronglyMeasurable sup).const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [hu] with x hx
    simp only [Pi.add_apply, static_square, hx, mul_one, mul_assoc]
  have e := magnetic_identity μ φ a (fun x => current3 (u x)) hφ ha hi he scalarTest vectorTest
  have l : 0 ≤ (∫ x, φ x * gradPair a a x) / (2 * Real.pi) :=
    div_nonneg (integral_nonneg fun x => mul_nonneg (pos x) (gradPair_nonneg a x)) (by positivity)
  have b : (∫ x, φ x ^ 2 ∂μ) ≤ P * ∫ x, φ x ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hf2 (hf.const_mul P) fun x => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (peak x) (pos x)
  linarith

end Zitter.SelfField
