/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.WeightedSpin

/-!
# Testing the stationary Gordon identity with a weighted rotation

Use a real scalar weight k, with spatial gradient d. The test vector is
k(x) (−y,x,0). A product rule produces a curl term and an imaginary
divergence term. The latter disappears from the real expectation.
-/

noncomputable section
namespace Zitter.SelfField
open CorrelationCircle
open scoped RealInnerProductSpace

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Column := Fin 4 → ℂ
private abbrev beta (u : Column) := CorrelationCircle.B.mulVec u

/-- Curl of k(x)(−y,x,0) with d = ∇k. -/
def axialCurl (k : ℝ) (d x : Space) : Space :=
  WithLp.toLp 2 ![-x 0*d 2, -x 1*d 2, 2*k + x 0*d 0 + x 1*d 1]

/-- β times the weighted moment operator, used in the commutator. -/
def weightedZ (k : ℝ) (x : Space) (u : Column) : Column := k • beta (momentZ x u)

private def weightedDerivative (k : ℝ) (d x : Space) (u : Column)
    (D : Fin 3 → Column) (i : Fin 3) : Column :=
  d i • beta (momentZ x u) + k • beta (momentDerivative x u D i)

/-- The commutator with β k Z. It integrates to zero in a stationary
state under the Hamiltonian symmetry test. -/
def weightedCommutator (m g φ k : ℝ) (a d x : Space) (u : Column)
    (D : Fin 3 → Column) : Column :=
  staticHamiltonian m g φ a (weightedZ k x u) (weightedDerivative k d x u D) -
    weightedZ k x (staticHamiltonian m g φ a u D)

private def spinAction (c : Space) (u : Column) : Column :=
  let w := (c 0:ℂ) + Complex.I * (c 1:ℂ)
  ![c 2 • u 0 + star w * u 1, w * u 0 - c 2 • u 1,
    -(c 2 • u 2 + star w * u 3), -(w * u 2 - c 2 • u 3)]

private theorem spin_test (c : Space) (u : Column) :
    (star u ⬝ᵥ spinAction c u).re = ⟪c, betaSpin u⟫ := by
  simp [spinAction, betaSpin, dotProduct, PiLp.inner_apply, Fin.sum_univ_three,
    Fin.sum_univ_four, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.sq_norm, Complex.normSq_apply]
  ring

set_option maxHeartbeats 6000000 in
-- Compare four operator components with independent potential and weight jets.
private theorem weighted_operator (m g φ k : ℝ) (a d x : Space) (u : Column)
    (D : Fin 3 → Column) :
    weightedCommutator m g φ k a d x u D =
      (2*m*k) • momentZ x u - (2*k) • beta (orbitalZ x D) +
      (2*k*g*crossZ x a) • beta u + Complex.I • (crossZ x d • beta u) -
      spinAction (axialCurl k d x) u := by
  funext i
  fin_cases i <;>
    simp [Matrix.vecHead, Matrix.vecTail, weightedCommutator, weightedZ, weightedDerivative,
      staticHamiltonian, momentZ, momentDerivative, orbitalZ, staticAction, crossZ, beta,
      spinAction, axialCurl, A, CorrelationCircle.B, standardCoeffs, dotProduct,
      Fin.sum_univ_four, Fin.sum_univ_three, Complex.real_smul]
    <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Pointwise weighted Gordon identity at definite Jz = 1/2. The angular
hypothesis says Lz is zero on the up slots and one on the down slots.
The current and potential use the same sign convention as moment_identity. -/
theorem weighted_gordon (m g φ k : ℝ) (a d x : Space) (u : Column) (D : Fin 3 → Column)
    (angular : orbitalZ x D = ![0, u 1, 0, u 3]) :
    2*m*k*crossZ x (current3 u) =
    (star u ⬝ᵥ weightedCommutator m g φ k a d x u D).re +
      2*k*(‖u 1‖^2 - ‖u 3‖^2) - 2*g*k*crossZ x a*scalarDensity u +
      ⟪axialCurl k d x, betaSpin u⟫ := by
  have e : (star u ⬝ᵥ beta (orbitalZ x D)).re = ‖u 1‖^2 - ‖u 3‖^2 := by
    rw [angular]
    simp [beta, CorrelationCircle.B, standardCoeffs, dotProduct, Fin.sum_univ_four,
      Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
    ring
  have h : (star u ⬝ᵥ beta u).im = 0 := by
    simp [beta, CorrelationCircle.B, standardCoeffs, dotProduct, Fin.sum_univ_four,
      Complex.mul_im]
    ring
  rw [weighted_operator]
  simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, Complex.add_re, Complex.sub_re,
    Complex.smul_re, Complex.smul_im, spin_test, e, moment_current, smul_eq_mul, h,
    Complex.mul_re, Complex.I_re, Complex.I_im]
  unfold scalarDensity beta
  ring

end Zitter.SelfField
