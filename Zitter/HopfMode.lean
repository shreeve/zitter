/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfProduct

/-!
# The full Dirac equation for the higher Hopf modes

Use the same polynomial on both sectors with arbitrary constant
coefficients. The two sectors can also be chosen independently by
linearity. All spatial factors are static, leaving the opposite
time phases of the original wave unchanged.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

/-- Spatial zero mode at amplitude 3 + 2 length(L), with the
opposite time phases appropriate to mass m. -/
def hopfMode (L : List (ℂ × ℂ)) (m : ℝ) (z w : ℂ) (x : Spacetime) : Col :=
  hopfProduct L x • lossWave m z w x

theorem hopfMode_nil (m : ℝ) (z w : ℂ) : hopfMode [] m z w = lossWave m z w := by
  funext x
  simp [hopfMode, hopfProduct_nil]

theorem hopfMode_cons (p : ℂ × ℂ) (L : List (ℂ × ℂ)) (m : ℝ) (z w : ℂ) :
    hopfMode (p :: L) m z w = fun x => hopfLinear p.1 p.2 x • hopfMode L m z w x := by
  funext x
  rw [hopfMode, hopfProduct_cons, mul_smul, hopfMode]

theorem hopfMode_smooth (L : List (ℂ × ℂ)) (m : ℝ) (z w : ℂ) :
    ContDiff ℝ 2 (hopfMode L m z w) :=
  (hopfProduct_smooth L).smul (lossWave_smooth m z w)

theorem hopfMode_seed (L : List (ℂ × ℂ)) (m : ℝ) (z w : ℂ) (x : Spacetime) :
    ∃ a b, hopfMode L m z w x = lossSeed a b x := by
  rw [hopfMode, lossWave, ← Complex.coe_smul, smul_lossSeed, smul_lossSeed]
  exact ⟨_,_,rfl⟩

theorem hopfMode_zero (hq : q ≠ 0) (L : List (ℂ × ℂ)) (m : ℝ) (z w : ℂ) (x : Spacetime) :
    spatialAction q (hopfPotential q (3 + 2 * L.length)) (hopfMode L m z w) x = 0 := by
  induction L with
  | nil => simpa [hopfMode_nil, (hopfPotential_examples q).2] using loss_zero_mode hq m z w x
  | cons p L ih =>
    rw [hopfMode_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      show (3 + 2 * (L.length + 1) : ℝ) = 3 + 2 * L.length + 2 by ring]
    exact hopf_raise hq ((hopfMode_smooth L m z w).of_le (by decide)) ih
      (hopfMode_seed L m z w x) p.1 p.2

theorem hopfMode_rate (q g : ℝ) (L : List (ℂ × ℂ)) (m : ℝ) (z w : ℂ) (x : Spacetime) :
    kineticColumn q (hopfPotential q g) (hopfMode L m z w) 0 x =
      m • CorrelationCircle.B.mulVec (hopfMode L m z w x) := by
  have h : lossPotential q x 0 = 0 := by simp [lossPotential, lossAxis]
  have k : hopfPotential q g x 0 = 0 := by simp [hopfPotential, h]
  have e := loss_time m q z w x
  rw [kineticColumn, h, mul_zero, zero_smul, sub_zero] at e
  have d : ContDiff ℝ 1 (hopfProduct L) := (hopfProduct_smooth L).of_le (by decide)
  have a : ContDiff ℝ 1 (lossWave m z w) := (lossWave_smooth m z w).of_le (by decide)
  rw [kineticColumn, k, mul_zero, zero_smul, sub_zero]
  unfold hopfMode
  rw [firstD_times_spinor d a, hopfProduct_time, zero_smul, zero_add, smul_comm Complex.I,
    e, Matrix.mulVec_smul, smul_comm m]

theorem hopfMode_dirac (hq : q ≠ 0) (L : List (ℂ × ℂ)) (m : ℝ) (z w : ℂ) :
    DiracMatrixA m 1 q (hopfPotential q (3 + 2 * L.length)) (hopfMode L m z w) := by
  apply dirac_of_spatialAction ((hopfMode_smooth L m z w).differentiable (by decide))
  intro x
  rw [hopfMode_zero hq, hopfMode_rate, sub_self]

theorem hopfMode_examples :
    hopfMode [] 0 1 0 0 ≠ 0 ∧ hopfMode [(1,0)] 0 1 0 0 = 0 ∧
    hopfMode [(1,0)] 0 1 0 (basis 1) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have e := congrFun h 0
    norm_num [hopfMode_nil, lossWave, lossFactor, lossDen, lossSeed] at e
  · simp [hopfMode_cons, hopfLinear_U, hopf_coordinate_examples.1]
  intro h
  have e := congrFun h 0
  norm_num [hopfMode_cons, hopfLinear_U, hopfMode_nil,
    lossWave, lossFactor, lossDen, lossSeed, basis] at e
  exact hopfU_ne_zero (x := basis 1) (by simp [basis]) e

end Zitter.SelfField
