/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfFactors

/-!
# The polynomial pair as a full Dirac wave

At degree k the two polynomials may be chosen independently.
Their factorization gives smooth finite solutions at any real
mass. The pointwise density includes no cross term between sectors.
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

open Real
variable {k : ℕ} {j : Fin 4} {u v z : ℂ}

open Polynomial
variable {p p' : Polynomial ℂ}

/-- Two homogeneous forms with opposite time phases in the
prescribed field. The meaningful polynomial degrees are at most k. -/
def hopfPair (k : ℕ) (p p' : Polynomial ℂ) (m : ℝ) (x : Spacetime) : Col :=
  lossWave m (hopfForm k p x) (hopfForm k p' x) x

theorem hopfPair_examples (m : ℝ) :
    hopfPair 0 1 1 m = lossWave m 1 1 ∧ hopfPair 0 0 0 m = 0 ∧
    hopfPair 1 1 X m ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · funext x
    rw [hopfPair, (hopfForm_examples x).1]
  · funext x i
    fin_cases i <;> simp [hopfPair, hopfForm, lossWave, lossSeed]
  intro h
  have k := congrFun (congrFun h 0) 2
  norm_num [hopfPair, (hopfForm_examples 0).2.2.2, hopf_coordinate_examples.2.1,
    lossWave, lossSeed, lossFactor, lossDen] at k

theorem hopfPair_modes (hp : p.natDegree ≤ k) (hr : p'.natDegree ≤ k) (m : ℝ) :
    ∃ L M : List (ℂ × ℂ), L.length = k ∧ M.length = k ∧
      hopfPair k p p' m =
        hopfMode L m p.leadingCoeff 0 + hopfMode M m 0 p'.leadingCoeff := by
  obtain ⟨L,hl,e⟩ := hopfForm_factors hp
  obtain ⟨M,hm,f⟩ := hopfForm_factors hr
  refine ⟨L,M,hl,hm,?_⟩
  funext x i
  fin_cases i <;> simp [hopfPair, e, f, hopfMode, lossWave, lossSeed, Complex.real_smul] <;> ring

theorem hopfPair_smooth (hp : p.natDegree ≤ k) (hr : p'.natDegree ≤ k) (m : ℝ) :
    ContDiff ℝ 2 (hopfPair k p p' m) := by
  obtain ⟨_,_,_,_,e⟩ := hopfPair_modes hp hr m
  rw [e]
  exact (hopfMode_smooth _ _ _ _).add (hopfMode_smooth _ _ _ _)

theorem hopfPair_zero (hq : q ≠ 0) (hp : p.natDegree ≤ k) (hr : p'.natDegree ≤ k)
    (m : ℝ) (x : Spacetime) :
    spatialAction q (hopfPotential q (3 + 2 * k)) (hopfPair k p p' m) x = 0 := by
  obtain ⟨L,M,hl,hm,e⟩ := hopfPair_modes hp hr m
  have a := hopfMode_zero hq L m p.leadingCoeff 0 x
  have b := hopfMode_zero hq M m 0 p'.leadingCoeff x
  rw [hl] at a
  rw [hm] at b
  rw [e, spatialAction_add ((hopfMode_smooth _ _ _ _).of_le (by decide))
    ((hopfMode_smooth _ _ _ _).of_le (by decide)), a, b, zero_add]

theorem hopfPair_rate (hp : p.natDegree ≤ k) (hr : p'.natDegree ≤ k)
    (q g m : ℝ) (x : Spacetime) :
    kineticColumn q (hopfPotential q g) (hopfPair k p p' m) 0 x =
      m • CorrelationCircle.B.mulVec (hopfPair k p p' m x) := by
  obtain ⟨_,_,_,_,e⟩ := hopfPair_modes hp hr m
  rw [e, kineticColumn_add ((hopfMode_smooth _ _ _ _).of_le (by decide))
    ((hopfMode_smooth _ _ _ _).of_le (by decide)), hopfMode_rate, hopfMode_rate, Pi.add_apply,
    Matrix.mulVec_add, smul_add]

theorem hopfPair_dirac (hq : q ≠ 0) (hp : p.natDegree ≤ k) (hr : p'.natDegree ≤ k) (m : ℝ) :
    DiracMatrixA m 1 q (hopfPotential q (3 + 2 * k)) (hopfPair k p p' m) := by
  apply dirac_of_spatialAction ((hopfPair_smooth hp hr m).differentiable (by decide))
  intro x
  rw [hopfPair_zero hq hp hr, hopfPair_rate hp hr, sub_self]

theorem hopfPair_density (k : ℕ) (p p' : Polynomial ℂ) (m : ℝ) (x : Spacetime) :
    waveCurrent (hopfPair k p p' m x) 0 =
      (‖hopfForm k p x‖ ^ 2 + ‖hopfForm k p' x‖ ^ 2) * (lossDen x)⁻¹ ^ 2 := loss_density _ _ _ _

theorem hopfPair_integrable (hp : p.natDegree ≤ k) (hr : p'.natDegree ≤ k) (m t : ℝ) :
    Integrable (fun y => waveCurrent (hopfPair k p p' m (slice t y)) 0) := by
  obtain ⟨L,_,a⟩ := hopfForm_factors hp
  obtain ⟨M,_,b⟩ := hopfForm_factors hr
  have f := (hopfMode_integrable L m p.leadingCoeff 0 t).add
    (hopfMode_integrable M m 0 p'.leadingCoeff t)
  simp only [hopfPair_density, a, b, norm_mul, mul_pow, add_mul, mul_assoc]
  simpa [hopfMode_density, mul_assoc, Pi.add_def] using f

end Zitter.SelfField
