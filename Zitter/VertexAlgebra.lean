/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.FreeDirac

/-!
# A photon contraction from the free dispersion relation

All four-vectors have contravariant components. No choice of spin basis or representation
enters the reduction. The contraction with the metric is the Feynman-gauge numerator.
The physical choice to use it in a virtual-photon loop is separate from the algebra here.
-/

noncomputable section
namespace Zitter.Vertex

variable {n : ℕ} {C : Fin 4 → SpinMatrix n} {m : ℝ}

/-- Contraction with a contravariant gamma matrix on each side. -/
def contract (G : Fin 4 → SpinMatrix n) : SpinMatrix n →ₗ[ℝ] SpinMatrix n where
  toFun X := ∑ i, η i • (G i * X * G i)
  map_add' X Y := by simp only [mul_add, add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' a X := by
    simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- Feynman slash, with the index on the momentum lowered. -/
def slash (G : Fin 4 → SpinMatrix n) (p : Spacetime) : SpinMatrix n :=
  ∑ i, (η i * p i) • G i

private lemma eta_sq (i : Fin 4) : η i * η i = 1 := by
  fin_cases i <;> norm_num [η]

/-- A slash plus mass, the fermion propagator numerator. -/
def fermion (G : Fin 4 → SpinMatrix n) (m : ℝ) (p : Spacetime) : SpinMatrix n :=
  slash G p + m • (1 : SpinMatrix n)

/-- The full one-loop vertex numerator before extracting either form factor.
The two internal fermion momenta are ordered from the outgoing leg to the incoming leg. -/
def photonNumerator (G : Fin 4 → SpinMatrix n) (m : ℝ) (l r : Spacetime)
    (i : Fin 4) : SpinMatrix n :=
  contract G (fermion G m l * G i * fermion G m r)

theorem slash_sub (G : Fin 4 → SpinMatrix n) (p q : Spacetime) :
    slash G (p - q) = slash G p - slash G q := by
  simp only [slash, Pi.sub_apply, mul_sub, sub_smul, Finset.sum_sub_distrib]

theorem slash_smul (G : Fin 4 → SpinMatrix n) (a : ℝ) (p : Spacetime) :
    slash G (a • p) = a • slash G p := by
  simp only [slash, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, mul_left_comm]

variable (h : Relativistic C m) (hm : m ≠ 0)

include h hm

private lemma gamma_sq (i : Fin 4) :
    gammaOf C i * gammaOf C i = η i • (1 : SpinMatrix n) := by
  have he := h.clifford hm i i
  rw [ite_eq_left rfl] at he
  linear_combination (norm := module) (1 / 2 : ℝ) • he

local notation "G" => gammaOf C

theorem contract_one : contract G 1 = (4 : ℝ) • (1 : SpinMatrix n) := by
  change (∑ i, η i • (G i * 1 * G i)) = _
  simp only [mul_one, gamma_sq h hm, smul_smul, eta_sq, one_smul, Fin.sum_univ_four]
  module

theorem contract_move (j : Fin 4) (X : SpinMatrix n) :
    contract G (G j * X) = (2 : ℝ) • (X * G j) - G j * contract G X := by
  have term (i : Fin 4) : η i • (G i * (G j * X) * G i) =
      (if i = j then (2 : ℝ) • (X * G j) else 0) - G j * (η i • (G i * X * G i)) := by
    rw [← mul_assoc, eq_sub_iff_add_eq.mpr (h.clifford hm i j)]
    by_cases e : i = j
    · subst i
      simp only [ite_true, sub_mul, smul_mul_assoc, one_mul, smul_sub, smul_smul,
        mul_assoc, mul_smul_comm]
      rw [mul_left_comm (η j) 2, eta_sq]
      module
    · simp only [ite_eq_right e, zero_smul, zero_sub, neg_mul, smul_neg, mul_smul_comm, mul_assoc]
  change (∑ i, η i • (G i * (G j * X) * G i)) =
    _ - G j * ∑ i, η i • (G i * X * G i)
  simp only [term, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.mul_sum]

theorem contract_slash (p : Spacetime) (X : SpinMatrix n) :
    contract G (slash G p * X) = (2 : ℝ) • (X * slash G p) - slash G p * contract G X := by
  simp only [slash, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, map_smul, contract_move h hm, smul_sub, Finset.sum_sub_distrib,
    Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem slash_gamma (p : Spacetime) (i : Fin 4) :
    slash G p * G i + G i * slash G p = (2 * p i) • (1 : SpinMatrix n) := by
  simp only [slash, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← Finset.sum_add_distrib, ← smul_add, h.clifford hm]
  have reduce (j : Fin 4) : (η j * p j) •
      ((if j = i then 2 * η j else 0) • (1 : SpinMatrix n)) =
      if j = i then (2 * p i) • (1 : SpinMatrix n) else 0 := by
    by_cases e : j = i
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl, smul_smul, show η i * p i * (2 * η i) = 2 * p i by
        linear_combination 2 * p i * eta_sq i]
    · rw [ite_eq_right e, ite_eq_right e, zero_smul, smul_zero]
  simp only [reduce, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem slash_sq (p : Spacetime) :
    slash G p * slash G p = Q p • (1 : SpinMatrix n) := by
  have double : slash G p * slash G p + slash G p * slash G p =
      ∑ j, (η j * p j) • ((2 * p j) • (1 : SpinMatrix n)) := by
    simp_rw [← slash_gamma h hm p]
    conv_lhs =>
      lhs; rhs; unfold slash
    conv_lhs =>
      rhs; lhs; unfold slash
    simp only [Finset.mul_sum, Finset.sum_mul, smul_add, Finset.sum_add_distrib, mul_smul_comm,
      smul_mul_assoc, add_comm]
  rw [Q_apply]
  simp only [Fin.sum_univ_four, η, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at double
  linear_combination (norm := module) (1 / 2 : ℝ) • double

theorem contract_gamma (i : Fin 4) : contract G (G i) = (-2 : ℝ) • G i := by
  have e := contract_move h hm i 1
  rw [contract_one h hm, mul_one, one_mul, mul_smul_comm, mul_one] at e
  rw [e]
  module

theorem contract_vector (p : Spacetime) :
    contract G (slash G p) = (-2 : ℝ) • slash G p := by
  have e := contract_slash h hm p 1
  rw [contract_one h hm, mul_one, one_mul, mul_smul_comm, mul_one] at e
  rw [e]
  module

private lemma contract_pair (p : Spacetime) (i : Fin 4) :
    contract G (G i * slash G p) = (4 * p i) • (1 : SpinMatrix n) := by
  rw [contract_move h hm, contract_vector h hm, mul_smul_comm]
  linear_combination (norm := module) (2 : ℝ) • slash_gamma h hm p i

private lemma contract_reverse (p : Spacetime) (i : Fin 4) :
    contract G (slash G p * G i) = (4 * p i) • (1 : SpinMatrix n) := by
  rw [contract_slash h hm, contract_gamma h hm, mul_smul_comm]
  linear_combination (norm := module) (2 : ℝ) • slash_gamma h hm p i

private lemma contract_triple (l r : Spacetime) (i : Fin 4) :
    contract G (slash G l * G i * slash G r) = (-2 : ℝ) • (slash G r * G i * slash G l) := by
  rw [mul_assoc, contract_slash h hm, contract_pair h hm, mul_smul_comm, mul_one]
  have e := congrArg (fun X => X * slash G l) (slash_gamma h hm r i)
  simp only [add_mul, smul_mul_assoc, one_mul] at e
  linear_combination (norm := module) (2 : ℝ) • e

/-- Four-dimensional gamma contraction. Only the free dispersion law is used. -/
theorem photon_reduce (l r : Spacetime) (i : Fin 4) :
    photonNumerator G m l r i =
      (-2 : ℝ) • (slash G r * G i * slash G l) +
      (4 * m * (l i + r i)) • (1 : SpinMatrix n) - (2 * m^2) • G i := by
  simp only [photonNumerator, fermion, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, map_add, map_smul, contract_triple h hm, contract_pair h hm,
    contract_reverse h hm, contract_gamma h hm]
  module

end Zitter.Vertex
