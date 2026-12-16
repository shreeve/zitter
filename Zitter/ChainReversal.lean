/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainTopology
import Zitter.FreeDirac

/-!
# Why the three-photon closed loop drops out

For the project's four-component Dirac matrices, reverse a closed loop
by transposing the spin trace. Arbitrary complex four-vectors allow both
real and Wick-rotated momenta. The two oriented numerators cancel at
matched opposite internal momenta. Equal scalar weights, including the
measure and any regulator, are the explicit physical input.
-/

noncomputable section
namespace Zitter.BubbleChain
open Set Function


namespace ChargeReversal

/-- A phase convention for the constant charge-conjugation matrix. -/
def C : SpinMatrix 4 := !![0, 0, 0, Complex.I; 0, 0, -Complex.I, 0;
  0, Complex.I, 0, 0; -Complex.I, 0, 0, 0]

private theorem square : C * C = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_four]

set_option maxHeartbeats 700000 in
-- Check the 64 complex matrix entries in the standard representation.
private theorem vector_matrix (i : Fin 4) :
    C * (γhat i).transpose = -(γhat i * C) := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [γhat, C, Matrix.mul_apply, Fin.sum_univ_four]

private def turn (X : SpinMatrix 4) := C * X.transpose * C

private theorem turn_mul (X Y : SpinMatrix 4) : turn (X*Y) = turn Y * turn X := by
  simp only [turn, Matrix.transpose_mul]
  simp only [mul_assoc]
  rw [← mul_assoc C C _,square,one_mul]

private theorem turn_trace (X : SpinMatrix 4) : Matrix.trace (turn X) = Matrix.trace X := by
  rw [turn, Matrix.trace_mul_comm, ← mul_assoc, square, one_mul, Matrix.trace_transpose]

abbrev Vector := Fin 4 → ℂ

/-- Arbitrary complex linear combination of the gamma matrices. -/
def current (v : Vector) := ∑ i, v i • γhatUp i

/-- Numerator of the free propagator, with mass m. -/
def numerator (m : ℂ) (p : Vector) := m • (1 : SpinMatrix 4) + current p

private theorem turn_current (v : Vector) : turn (current v) = -current v := by
  simp only [current, turn, γhatUp, Matrix.transpose_sum, Matrix.transpose_smul,
    Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, vector_matrix,
    neg_mul, mul_assoc, square, mul_one, smul_neg, Finset.sum_neg_distrib]

private theorem turn_numerator (m : ℂ) (p : Vector) :
    turn (numerator m p) = numerator m (-p) := by
  have e : current (-p) = -current p := by
    simp [current, Finset.sum_neg_distrib]
  rw [numerator, numerator, e, ← turn_current p, turn, turn, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_one, mul_add, add_mul, mul_smul_comm, mul_one,
    smul_mul_assoc, square]

/-- One orientation, with the momentum on each edge placed immediately
after the corresponding photon insertion in cyclic order. -/
def triangle (m : ℂ) (a b c p q r : Vector) :=
  Matrix.trace (current a * numerator m p * current b * numerator m q *
    current c * numerator m r)

/-- Furry cancellation for the only possible non-bubble closed component
at maximal loop count. The common complex weight w is arbitrary. -/
theorem triangle_cancel (m w : ℂ) (a b c p q r : Vector) :
    w * triangle m a b c p q r + w * triangle m a c b (-r) (-q) (-p) = 0 := by
  unfold triangle
  rw [← turn_trace]
  simp only [turn_mul, turn_current, turn_numerator, mul_neg, neg_mul, neg_neg, Matrix.trace_neg]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    Matrix.trace_mul_comm _ (current a)]
  simp only [mul_assoc, neg_add_cancel]

/-- One orientation is genuinely nonzero for a positive mass. The
cancellation compares different traces. -/
theorem triangle_nonzero :
    ∃ a p : Vector, triangle 2 a a a p 0 0 ≠ 0 := by
  let a : Vector := ![1,0,0,0]
  have e : current a = γhat 0 := by
    simp [a,current,Fin.sum_univ_four,γhatUp,η]
  have z : current 0 = 0 := by simp [current]
  have t : Matrix.trace (γhat 0) = 0 := by
    simp [Matrix.trace, Fin.sum_univ_four, γhat]
  have q : γhat 0 * γhat 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_four,γhat]
  refine ⟨a,a,?_⟩
  simp only [triangle,numerator,e,z,add_zero,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
    q,mul_one,one_mul,Matrix.trace_add,Matrix.trace_smul,t]
  norm_num [Matrix.trace_one]

end ChargeReversal

end Zitter.BubbleChain
