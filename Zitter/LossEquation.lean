/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LossDerivative

/-!
# Loss–Yau cancellation in the four-component equation

Two polynomial identities suffice. First the spinor is aligned
with the polynomial N. Then its free spatial Dirac action, after
the radial derivative is included, is 3/(1+r²) times the spinor
with the two sectors exchanged. The magnetic term cancels it.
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

private abbrev α (i : Fin 3) := currentMatrix i.succ

set_option maxHeartbeats 900000 in
-- Expand eight real cubic expressions, two per Dirac component.
/-- The α matrices use the negative Pauli blocks in this representation. -/
theorem loss_alignment (z w : ℂ) (x : Spacetime) :
    ∑ i : Fin 3, (α i).mulVec (lossAxis x i.succ • lossSeed z w x) =
      -lossDen x • lossSeed w z x := by
  funext j
  fin_cases j <;> apply Complex.ext <;>
    simp [Fin.sum_univ_three, α, current_entries, A, standardCoeffs, lossSeed, lossAxis,
      lossDen, sq, Complex.mul_re, Complex.mul_im] <;> ring

set_option maxHeartbeats 900000 in
-- Expand eight real cubic expressions, two per Dirac component.
/-- The spatial derivative identity after clearing the denominator. -/
theorem loss_free_action (z w : ℂ) (x : Spacetime) :
    ∑ i : Fin 3, (α i).mulVec (Complex.I • (lossDen x • lossSeedD z w i -
        (3*x i.succ) • lossSeed z w x)) = (3:ℝ) • lossSeed w z x := by
  funext j
  fin_cases j <;> apply Complex.ext <;>
    simp [Fin.sum_univ_three, α, current_entries, A, standardCoeffs, lossSeedD, lossSeed, basis,
      lossDen, sq, Complex.mul_re, Complex.mul_im] <;> ring

private theorem scale_term {R : ℝ} (hq : q ≠ 0) (hR : R ≠ 0)
    (v u : Col) (b f X : ℝ) :
    R^2 • (Complex.I • f • (v + (-(3*X) / R) • u) -
      (q * -1 * (3 / (q*R^2) * b)) • f • u) =
      f • (R • Complex.I • (R • v - (3*X) • u) + (3:ℝ) • b • u) := by
  have e : R^2 * (-(3*X) / R) = -(3*X*R) := by field_simp
  have p : R^2 * (q * -1 * (3 / (q*R^2) * b)) = -(3*b) := by field_simp
  rw [smul_sub, smul_comm (R^2) Complex.I, smul_comm (R^2) f, smul_add,
    smul_smul (R^2) (-(3*X)/R), smul_smul (R^2) (q * -1 * _), e, p]
  module

/-- The spatial Dirac action vanishes everywhere for the prescribed
potential, with arbitrary amplitudes in the two sectors. -/
theorem loss_zero_mode (hq : q ≠ 0) (m : ℝ) (z w : ℂ) (x : Spacetime) :
    spatialAction q (lossPotential q) (lossWave m z w) x = 0 := by
  let a := Complex.exp (↑(-m*x 0) * Complex.I) * z
  let b := Complex.exp (↑(m*x 0) * Complex.I) * w
  have hR := (lossDen_pos x).ne'
  have h (i : Fin 3) : lossDen x ^ 2 •
      kineticColumn q (lossPotential q) (lossWave m z w) i.succ x =
      lossFactor x • (lossDen x • Complex.I •
        (lossDen x • lossSeedD a b i - (3*x i.succ) • lossSeed a b x) +
        (3:ℝ) • lossAxis x i.succ • lossSeed a b x) := by
    have k : η i.succ = -1 := by fin_cases i <;> rfl
    rw [kineticColumn, lossWave_spatial, k, lossPotential, Pi.smul_apply, smul_eq_mul]
    exact scale_term hq hR _ _ _ _ _
  rw [spatialAction, neg_eq_zero]
  suffices e : lossDen x ^ 2 • ∑ i : Fin 3,
      (α i).mulVec (kineticColumn q (lossPotential q) (lossWave m z w) i.succ x) = 0 from
    (smul_eq_zero.mp e).resolve_left (pow_ne_zero _ hR)
  rw [Finset.smul_sum]
  simp only [α, ← Matrix.mulVec_smul, h]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_add, Finset.sum_add_distrib, ← Finset.smul_sum]
  have d := loss_free_action a b x
  have p := loss_alignment a b x
  simp only [α, Matrix.mulVec_smul] at d p
  rw [← Finset.smul_sum] at d
  rw [d,p]
  module

/-- A complete solution of the four-component Dirac equation in
a prescribed electromagnetic potential at any real mass. -/
theorem loss_dirac (hq : q ≠ 0) (m : ℝ) (z w : ℂ) :
    DiracMatrixA m 1 q (lossPotential q) (lossWave m z w) := by
  apply dirac_of_spatialAction ((lossWave_smooth m z w).differentiable (by decide))
  intro x
  rw [loss_zero_mode hq, loss_time, sub_self]

end Zitter.SelfField
