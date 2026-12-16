/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.DiracDisplacement
import Zitter.RulerIntegral

/-!
# The Loss–Yau magnetic zero mode

Use the explicit Pauli spinor and potential of Loss and Yau (1986),
in the coordinates of Adam, Muratori and Nash, hep-th/9910139,
equations (4)–(6). The field is prescribed, with q ≠ 0. Two copies
have independent complex amplitudes, with time phases ∓mt. Their
Dirac equation and Maxwell test are proved in subsequent files.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

private abbrev β₀ := CorrelationCircle.B
variable {x : Spacetime} {z w : ℂ}
open Real (pi)

/-- Converse to the Hamiltonian reduction. Multiplication by β is
invertible, so no solutions are introduced by the reduction. -/
theorem dirac_of_spatialAction (hψ : Differentiable ℝ ψ)
    (h : ∀ x, spatialAction q a ψ x = kineticColumn q a ψ 0 x - m • β₀.mulVec (ψ x)) :
    DiracMatrixA m 1 q a ψ := by
  have inj : Function.Injective (Matrix.mulVec β₀) := by
    intro u v h
    have e := congrArg (Matrix.mulVec β₀) h
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      show β₀ * β₀ = 1 from standard_relations.square 0, Matrix.one_mulVec,
      Matrix.one_mulVec] at e
  intro x
  refine ⟨fun i => firstD ψ i x, first_line hψ x, ?_⟩
  have e : ∑ i, (currentMatrix i).mulVec (kineticColumn q a ψ i x) =
      m • β₀.mulVec (ψ x) := by
    rw [Fin.sum_univ_succ, current_entries 0, Matrix.cons_val_zero, Matrix.one_mulVec]
    have u := h x
    unfold spatialAction at u
    linear_combination (norm := abel) -u
  have g (i) : η i • (γhatUp i).mulVec (ψ x) = (γhat i).mulVec (ψ x) := by
    rw [γhatUp, Matrix.smul_mulVec, smul_smul, η_mul_self, one_smul]
  have p (i) : (γhatUp i).mulVec (kineticColumn q a ψ i x) =
      Complex.I • (γhatUp i).mulVec (firstD ψ i x) - q • a x i • (γhat i).mulVec (ψ x) := by
    rw [kineticColumn, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      mul_right_comm q, mul_smul, mul_smul, g]
  simp only [currentMatrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sum, p,
    Finset.sum_sub_distrib, ← Finset.smul_sum] at e
  apply inj
  rw [one_smul, Matrix.mulVec_smul]
  exact e

/-- One plus squared spatial radius. -/
def lossDen (x : Spacetime) : ℝ := 1 + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)

/-- The direction polynomial N, with length 1 + r² and zero time component. -/
def lossAxis (x : Spacetime) : Spacetime :=
  ![0, 2*x 1*x 3 - 2*x 2, 2*x 2*x 3 + 2*x 1, 1-x 1^2-x 2^2+x 3^2]

/-- Prescribed static potential with zero electric component. -/
def lossPotential (q : ℝ) (x : Spacetime) : Spacetime :=
  (3 / (q * lossDen x ^ 2)) • lossAxis x

/-- Spatial decay multiplying the affine numerator. -/
def lossFactor (x : Spacetime) : ℝ := (lossDen x * √(lossDen x))⁻¹

/-- Two copies of the affine Pauli spinor with arbitrary multipliers. -/
def lossSeed (z w : ℂ) (x : Spacetime) : Col :=
  let u := 1 + Complex.I * x 3
  let v := Complex.I * x 1 - x 2
  ![z*u,z*v,w*u,w*v]

/-- Amplitudes z,w are arbitrary. Their phases are opposite in time. -/
def lossWave (m : ℝ) (z w : ℂ) (x : Spacetime) : Col :=
  lossFactor x • lossSeed (Complex.exp (↑(-m*x 0) * Complex.I) * z)
    (Complex.exp (↑(m*x 0) * Complex.I) * w) x

theorem lossDen_pos (x : Spacetime) : 0 < lossDen x := by unfold lossDen; positivity

theorem lossDen_slice (t : ℝ) (y : Space) :
    (lossDen (slice t y))⁻¹ = radialWeight 1 y := by
  simp [radialWeight, radius3_sq, lossDen, slice, Fin.sum_univ_three, add_assoc]

theorem lossAxis_length (x : Spacetime) :
    ∑ i : Fin 3, lossAxis x i.succ ^ 2 = lossDen x ^ 2 := by
  simp [Fin.sum_univ_three, lossAxis, lossDen]
  ring

theorem lossFactor_sq (x : Spacetime) : lossFactor x ^ 2 = (lossDen x)⁻¹ ^ 3 := by
  rw [lossFactor, inv_pow, mul_pow, Real.sq_sqrt (lossDen_pos x).le, inv_pow, pow_succ _ 2]

theorem lossDen_smooth : ContDiff ℝ 2 lossDen := by unfold lossDen; fun_prop

theorem lossAxis_smooth : ContDiff ℝ 2 lossAxis := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [lossAxis] <;> fun_prop

theorem lossPotential_smooth (hq : q ≠ 0) : ContDiff ℝ 2 (lossPotential q) := by
  exact (contDiff_const.div (contDiff_const.mul (lossDen_smooth.pow 2))
    (fun x => mul_ne_zero hq (pow_ne_zero 2 (lossDen_pos x).ne'))).smul lossAxis_smooth

theorem lossFactor_smooth : ContDiff ℝ 2 lossFactor := by
  apply (lossDen_smooth.mul (lossDen_smooth.sqrt (fun x => (lossDen_pos x).ne'))).inv
  exact fun x => mul_ne_zero (lossDen_pos x).ne' (Real.sqrt_pos.mpr (lossDen_pos x)).ne'

@[local fun_prop] private theorem complex_embed_smooth : ContDiff ℝ 2 ((↑) : ℝ → ℂ) :=
  Complex.ofRealCLM.contDiff

theorem lossWave_smooth (m : ℝ) (z w : ℂ) : ContDiff ℝ 2 (lossWave m z w) := by
  apply ContDiff.smul lossFactor_smooth
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [lossSeed] <;> fun_prop

end Zitter.SelfField
