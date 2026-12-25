/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityNodes

/-!
# Opposite parity in Cartesian coordinates and a radial label free of phase variables
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


open CorrelationCircle SelfField

theorem winding_reflect (l : ℕ) (x : Position) :
    winding l (-x) = (-1 : ℂ) ^ l * winding l x := by
  have j : azimuth (-x) = -azimuth x := by
    simp [azimuth,PiLp.neg_apply,add_comm]
  rw [winding,winding,j,norm_neg,neg_div,neg_eq_neg_one_mul,mul_pow]

theorem slash_reflect (x : Position) (w : Column) : slash (-x) w = -slash x w := by
  simp [slash,PiLp.neg_apply,Finset.sum_neg_distrib]

theorem spinor_reflect (flip : Bool) (P Q : ℝ → ℝ) (x : Position) :
    CorrelationCircle.B.mulVec (spinor P Q (pole flip) (-x)) =
      (if flip then -spinor P Q (pole flip) x else spinor P Q (pole flip) x) := by
  simp only [spinor,norm_neg,slash_reflect,smul_neg,Matrix.mulVec_add,Matrix.mulVec_neg,
    Matrix.mulVec_smul,pole_upper,pole_lower]
  cases flip <;> simp [signedMass,add_comm]

/-- Spatial reflection is accompanied by Dirac beta. The states are
parity eigenstates, with a sign change between the two K sectors. -/
theorem partial_parity (l : ℕ) (flip : Bool) (P Q : ℝ → ℝ) (x : Position) :
    CorrelationCircle.B.mulVec (partialWave l flip P Q (-x)) =
      ((-1 : ℂ) ^ (if flip then l + 1 else l)) • partialWave l flip P Q x := by
  cases flip <;> simp [partialWave,stretched,winding_reflect,Matrix.mulVec_smul,
    spinor_reflect,pow_succ,mul_smul]

/-- An energy in the open gap supporting an explicit Cartesian wave
with finite probability and Coulomb integrals and n radial zeros of P. -/
def StateAt (l : ℕ) (flip : Bool) (n : ℕ) (V : ℝ → ℝ) (e : ℝ) : Prop :=
  e ∈ Ioo (-1 : ℝ) 1 ∧ ∃ P Q, Eigen 1 e V (partialWave l flip P Q) ∧
    AtomicWave (partialWave l flip P Q) ∧ {r | 0 < r ∧ P r = 0}.encard = n

theorem Ion.label (v : Ion z V Z) (l : ℕ) (flip : Bool) (n : ℕ) (e : ℝ) :
    StateAt l flip n V e ↔ energyAt (-signedMass flip (l + 1)) V n = e := by
  have hk : -signedMass flip (l + 1) ≤ -1 ∨ 1 ≤ -signedMass flip (l + 1) := by
    cases flip <;> simp [signedMass]
  rw [v.node_label hk]
  constructor
  · rintro ⟨a,P,Q,h,b,i⟩
    have j := (partial_eigen _ _).mp h
    exact ⟨a,P,Q,j,j.from_atomic ((partial_atomic _ _).mp b),i⟩
  rintro ⟨a,P,Q,h,b,i⟩
  exact ⟨a,P,Q,(partial_eigen _ _).mpr h,(partial_atomic _ _).mpr
    (h.atomic b v.pos v.subcritical (abs_lt.mpr a) v.box),i⟩

theorem Ion.exists_unique (v : Ion z V Z) (l : ℕ) (flip : Bool) (n : ℕ) :
    ∃! e, StateAt l flip n V e :=
  ⟨_,(v.label l flip n _).mpr rfl,fun _ i => ((v.label _ _ _ _).mp i).symm⟩

theorem absent (l : ℕ) (flip : Bool) (n : ℕ) (V : ℝ → ℝ) : ¬ StateAt l flip n V 1 :=
  fun j => (lt_irrefl 1) j.1.2

end Zitter.BoundElectron.Parity
