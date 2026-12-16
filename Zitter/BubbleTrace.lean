/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CausalTriangle

/-!
# The electron bubble with arbitrary polarization vectors

With V(x) = i Γ·x in Euclidean conventions we have {V(x),V(y)} =
-2⟨x,y⟩. All traces follow from the free dispersion law in any
four-component representation. Both photon polarizations are arbitrary.
-/

noncomputable section
namespace Zitter.Polarization
open Vertex
open scoped RealInnerProductSpace

/-- Two external photon polarizations a,b, propagator momenta x,y and
squared fermion mass d. The minus converts V(a)V(b) to Γ(a)Γ(b). -/
def bubbleTrace (G : Fin 4 → SpinMatrix 4) (d : ℝ) (a b x y : FourSpace) : ℝ :=
  -spinTrace (wickSlash G a * (Real.sqrt d • (1 : SpinMatrix 4) + wickSlash G x) *
    wickSlash G b * (Real.sqrt d • (1 : SpinMatrix 4) + wickSlash G y))

variable {C : Fin 4 → SpinMatrix 4} {m : ℝ} (h : Relativistic C m) (hm : m ≠ 0)
local notation "G" => gammaOf C
local notation "V" => wickSlash (gammaOf C)
include h hm

private theorem axis_clifford (i j : Fin 4) :
    wickAxis G i * wickAxis G j + wickAxis G j * wickAxis G i =
      (if i = j then (-2 : ℝ) else 0) • (1 : SpinMatrix 4) := by
  by_cases e : i = j
  · subst j
    have t := h.clifford hm i i
    by_cases u : i = 0
    · subst i
      simp only [wickAxis, ite_true, smul_mul_assoc, mul_smul_comm, smul_smul,
        Complex.I_mul_I, neg_smul, one_smul, ← neg_add, t, η, Matrix.cons_val_zero, mul_one]
    · have f : η i = -1 := by fin_cases i <;> first | rfl | contradiction
      simpa only [wickAxis, ite_eq_right u, neg_mul, mul_neg, neg_neg, ite_true, f, mul_neg,
        mul_one] using t
  have t := h.clifford hm i j
  simp only [ite_eq_right e, zero_smul] at t ⊢
  by_cases a : i = 0 <;> by_cases b : j = 0
  · exact (e (a.trans b.symm)).elim
  · simp only [wickAxis, ite_eq_left a, ite_eq_right b, smul_mul_assoc, mul_smul_comm, mul_neg,
      neg_mul, smul_neg, ← neg_add, ← smul_add, t, smul_zero, neg_zero]
  · simp only [wickAxis, ite_eq_left b, ite_eq_right a, smul_mul_assoc, mul_smul_comm, mul_neg,
      neg_mul, smul_neg, ← neg_add, ← smul_add, t, smul_zero, neg_zero]
  · simpa only [wickAxis, ite_eq_right a, ite_eq_right b, neg_mul, mul_neg, neg_neg] using t

private theorem anticommute (x y : FourSpace) :
    V x * V y + V y * V x = (-2 * ⟪x,y⟫) • (1 : SpinMatrix 4) := by
  have e (i : Fin 4) : wickAxis G i * V y + V y * wickAxis G i =
      (-2 * y i) • (1 : SpinMatrix 4) := by
    simp only [wickSlash, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← Finset.sum_add_distrib, ← smul_add, axis_clifford h hm, smul_smul, smul_ite,
      ite_smul, zero_smul, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_comm]
  conv_lhs =>
    lhs; lhs; unfold wickSlash
  conv_lhs =>
    rhs; rhs; unfold wickSlash
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← Finset.sum_add_distrib, ← smul_add, e, smul_smul, ← Finset.sum_smul, PiLp.inner_apply,
    Real.inner_apply, Finset.mul_sum, mul_left_comm (-2 : ℝ)]

private theorem move (x : FourSpace) (X : SpinMatrix 4) :
    contract G (V x * X) = (2 : ℝ) • (X * V x) - V x * contract G X := by
  have e (i : Fin 4) : contract G (wickAxis G i * X) =
      (2 : ℝ) • (X * wickAxis G i) - wickAxis G i * contract G X := by
    unfold wickAxis
    split
    · rw [smul_mul_assoc, Causal.contract_complex, contract_move h hm,
        mul_smul_comm, smul_mul_assoc, smul_sub, smul_comm Complex.I]
    · rw [neg_mul, map_neg, contract_move h hm, mul_neg, neg_mul, smul_neg, neg_sub_neg, neg_sub]
  simp only [wickSlash, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, map_smul, e, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

private theorem single (x : FourSpace) : spinTrace (V x) = 0 := by
  have a := move h hm x 1
  rw [mul_one, one_mul, contract_one h hm, mul_smul_comm, mul_one] at a
  have b := spinTrace_contract h hm (V x)
  rw [a, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at b
  linarith

private theorem two (x y : FourSpace) : spinTrace (V x * V y) = -4 * ⟪x,y⟫ := by
  have e := congrArg spinTrace (anticommute h hm x y)
  rw [map_add, map_smul, spinTrace_one, smul_eq_mul, spinTrace_comm (V y)] at e
  push_cast at e
  linarith

private theorem three (x y z : FourSpace) : spinTrace (V x * V y * V z) = 0 := by
  have a := move h hm z 1
  rw [mul_one, one_mul, contract_one h hm, mul_smul_comm, mul_one] at a
  have b : contract G (V y * V z) = (-4 * ⟪y,z⟫) • (1 : SpinMatrix 4) := by
    rw [move h hm, a, mul_sub, mul_smul_comm, mul_smul_comm]
    linear_combination (norm := module) (2 : ℝ) • anticommute h hm y z
  have c := spinTrace_contract h hm (V x * (V y * V z))
  rw [move h hm, b, mul_smul_comm, mul_one, map_sub, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, single h hm, spinTrace_comm (V y * V z), ← mul_assoc] at c
  linarith

private theorem four (a x b y : FourSpace) :
    spinTrace (V a * V x * V b * V y) =
      4 * (⟪a,x⟫ * ⟪b,y⟫ - ⟪a,b⟫ * ⟪x,y⟫ + ⟪a,y⟫ * ⟪x,b⟫) := by
  have e (i j k l : FourSpace) :
      spinTrace (V i * V j * V k * V l) + spinTrace (V j * V i * V k * V l) =
        8 * ⟪i,j⟫ * ⟪k,l⟫ := by
    rw [← map_add, ← add_mul, ← add_mul, anticommute h hm, smul_mul_assoc, one_mul,
      smul_mul_assoc, map_smul, smul_eq_mul, two h hm]
    ring
  have cyc (i j k l : FourSpace) :
      spinTrace (V i * V j * V k * V l) = spinTrace (V j * V k * V l * V i) := by
    rw [spinTrace_comm (V j * V k * V l), mul_assoc, mul_assoc, mul_assoc]
  have u := e a x b y
  have v := e a b y x
  have w := e a y x b
  rw [real_inner_comm x y] at v
  rw [cyc x a b y] at u
  rw [cyc b a y x] at v
  rw [cyc y a x b] at w
  linarith

/-- Full Dirac numerator for two arbitrary polarizations and momenta.
The trace identity holds for any auxiliary squared mass as well. -/
theorem bubble_trace {d : ℝ} (hd : 0 ≤ d) (a b x y : FourSpace) :
    bubbleTrace G d a b x y =
      4 * (⟪a,b⟫ * (d+⟪x,y⟫) - ⟪a,x⟫ * ⟪b,y⟫ - ⟪a,y⟫ * ⟪b,x⟫) := by
  simp only [bubbleTrace, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one,
    map_add, map_smul, smul_eq_mul, three h hm, two h hm, four h hm]
  rw [real_inner_comm b x]
  linear_combination 4 * ⟪a,b⟫ * Real.sq_sqrt hd

end Zitter.Polarization
