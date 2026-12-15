/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CoherenceMass
import Zitter.PhaseGradient

/-!
# The effective potential up to one mass and a component phase

When the scalar density is nonzero, projecting the observed
derivative onto the four Clifford axes recovers a vector that is
affine in the mass. Everything on the data side is evaluated on
the unnormalized density matrix and its first derivatives.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
private abbrev β₀ := CorrelationCircle.B
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}
variable {k i j : Fin 4} {z : Spacetime → ℂ}

/-- Current evaluated directly on a local density matrix. -/
def matrixCurrent (F : M) : Spacetime := fun i => (currentMatrix i * F).trace.re

/-- The direction j/σ on the patch of nonzero scalar density.
Its invariant square is one when the pseudoscalar vanishes. -/
def massDirection (F : M) : Spacetime :=
  (β₀ * F).trace.re⁻¹ • matrixCurrent F

/-- Coefficient independent of the mass in the current projection.
Use only when the scalar density and trace are nonzero. -/
def projectedPotential (F : M) (Z : Fin 4 → M) : Spacetime :=
  let J := matrixCurrent F
  let T := fun i => (standardCoeffs i * (densityOperator Z * F)).trace.re
  fun i => ((T 0 / (β₀ * F).trace.re) * J i - (if i = 0 then 0 else T i)) / J 0 ^ 2

theorem density_current (u : Col) :
    matrixCurrent (densityMatrix u) = waveCurrent u := by
  funext i
  rw [matrixCurrent, density_trace, columnPair, current_entry]

theorem density_direction (u : Col) :
    massDirection (densityMatrix u) = (scalarDensity u)⁻¹ • waveCurrent u := by
  rw [massDirection, density_current, density_trace]
  rfl

theorem scalar_density_nonzero {u : Col} (h : scalarDensity u ≠ 0) : waveCurrent u 0 ≠ 0 := by
  intro e
  apply h
  rw [density_zero e]
  simp [scalarDensity]

/-- The real Clifford projections recover the apparent potential
with the mass and phase terms still included. -/
theorem projectedPotential_column (u : Col) (Z : Fin 4 → M) (m : ℝ) (w : Spacetime)
    (hs : scalarDensity u ≠ 0)
    (h : (densityOperator Z).mulVec u = columnSource (waveCurrent u 0 * m) w u) :
    projectedPotential (densityMatrix u) Z =
      (waveCurrent u 0)⁻¹ • w + m • massDirection (densityMatrix u) := by
  let c := Fin.cons (α := fun _ => ℝ) (waveCurrent u 0 * m) (fun i => -w i.succ)
  have p (i : Fin 4) :
      (standardCoeffs i * (densityOperator Z * densityMatrix u)).trace.re =
        w 0 * massMoments u i + c i * waveCurrent u 0 := by
    rw [density_column, h, columnSource]
    exact (massFrame_expansion u (w 0) c).2 i
  have e : (β₀ * densityMatrix u).trace.re = scalarDensity u :=
    density_moments u 0
  have nz := scalar_density_nonzero hs
  simp only [projectedPotential, density_direction, density_current, e, p, massMoments_zero]
  funext i
  cases i using Fin.cases with
  | zero =>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c, Fin.cons_zero, ↓reduceIte, sub_zero]
    field_simp
  | succ i =>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c, Fin.cons_zero, Fin.cons_succ,
      massMoments_succ, Fin.succ_ne_zero, ↓reduceIte]
    field_simp
    ring

private theorem density_product (u v : Col) (k : Fin 4) :
    ((Matrix.vecMulVec v (star u) + Matrix.vecMulVec u (star v)) * densityMatrix u) k k =
      (v k * star (u k)) * ↑(waveCurrent u 0) +
        ↑(Complex.normSq (u k)) * star (star u ⬝ᵥ v) := by
  have e : star u ⬝ᵥ u = (waveCurrent u 0 : ℂ) :=
    (Complex.conj_eq_iff_re.mp (Matrix.star_dotProduct u u).symm).symm
  rw [densityMatrix, Matrix.mul_vecMulVec, Matrix.add_mulVec, Matrix.vecMulVec_mulVec,
    Matrix.vecMulVec_mulVec, Matrix.vecMulVec_apply, e, Matrix.star_dotProduct v u,
    Pi.add_apply, Pi.star_apply, Complex.normSq_eq_conj_mul_self]
  change (v k * _ + u k * _) * star (u k) = _
  simp only [Complex.star_def, MulOpposite.unop_op]
  ring

private theorem phase_correction (u v : Col) (k : Fin 4) (nz : u k ≠ 0) :
    (((Matrix.vecMulVec v (star u) + Matrix.vecMulVec u (star v)) * densityMatrix u) k k).im /
      (densityMatrix u k k).re =
        waveCurrent u 0 * (v k / u k).im - (star u ⬝ᵥ v).im := by
  have g : (densityMatrix u k k).re = Complex.normSq (u k) := by
    rw [densityMatrix_entry, coherence, mul_comm, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have h : Complex.normSq (u k) ≠ 0 := mt Complex.normSq_eq_zero.mp nz
  rw [density_product, g, Complex.add_im, Complex.div_im]
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.star_def,
    Complex.conj_im, Complex.conj_re]
  field_simp
  ring

/-- A vector computed solely from D and its first derivatives,
on a patch where σ ≠ 0 and Dₖₖ ≠ 0. The index k selects a local
phase reference. -/
def chartPotential (F : Spacetime → M) (k : Fin 4) (y : Spacetime) : Spacetime :=
  let Z := densityJet F y
  fun i => projectedPotential (F y) Z i +
    η i * (((Z i * F y) k k).im / (F y k k).re) / (matrixCurrent (F y) 0)

theorem density_data_zero :
    matrixCurrent 0 = 0 ∧ massDirection 0 = 0 ∧
    (∀ Z, projectedPotential 0 Z = 0) ∧ (∀ k, chartPotential (fun _ => 0) k = 0) := by
  have a : matrixCurrent 0 = 0 := by funext i; simp [matrixCurrent]
  have b (Z) : projectedPotential 0 Z = 0 := by funext i; simp [projectedPotential, a]
  refine ⟨a, by rw [massDirection, a, smul_zero], b, fun k => ?_⟩
  funext y i
  simp [chartPotential, b, a]

/-- On a local patch the chart returns qA + m j/σ plus the raised
derivative of the phase of the chosen spinor component. -/
theorem chartPotential_dirac (eq : DiracMatrixA m 1 q a ψ) (hψ : Differentiable ℝ ψ)
    (hs : scalarDensity (ψ x) ≠ 0) (hk : ψ x k ≠ 0) :
    chartPotential (densityMatrix ∘ ψ) k x =
      q • a x + m • massDirection (densityMatrix (ψ x)) + phaseGradient (fun y => ψ y k) x := by
  obtain ⟨D,h,e⟩ := dirac_column_iff.mp eq x
  have r := densityOperator_action (a := a) (q := q) h e
  have g := projectedPotential_column _ _ _ _ hs r
  have nz := scalar_density_nonzero hs
  have f (i : Fin 4) : firstD (fun y => ψ y k) i x = D i k :=
    (first_line (differentiable_pi.mp hψ k) x i).unique (hasDerivAt_pi.mp (h i) k)
  funext i
  simp only [chartPotential, Function.comp_apply, g, density_current, phaseGradient, f,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [densityJet_value (h i), phase_correction _ _ _ hk]
  field_simp
  ring

theorem massDirection_smooth (hψ : ContDiff ℝ 2 ψ) (hs : scalarDensity (ψ x) ≠ 0) :
    ContDiffAt ℝ 2 (massDirection ∘ densityMatrix ∘ ψ) x := by
  have c : ContDiff ℝ 2 (waveCurrent ∘ ψ) :=
    contDiff_pi.mpr fun i => (smooth_current_order 2 i).comp hψ
  have s := (smooth_scalar_order 2).comp hψ
  simp only [Function.comp_def, density_direction]
  exact (s.contDiffAt.inv hs).smul c.contDiffAt

end Zitter.SelfField
