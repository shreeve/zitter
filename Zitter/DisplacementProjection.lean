/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.DiracDisplacement

/-!
# Projection of the time-space commutator

For a fixed spinor, β and the three displacement matrices give
four real-orthogonal columns. Projection onto them extracts both
the density times the field and the vanishing of the corresponding
divergence. There is no division by spin, density or frequency.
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
variable {c d : ℝ}

private theorem displ_beta (i : Fin 3) : K i * β₀ = -(β₀ * K i) := by
  have swap : A i * β₀ = -(β₀ * A i) := standard_relations.anti _ _ (Fin.succ_ne_zero i)
  rw [K, smul_mul_assoc, mul_smul_comm, mul_assoc, swap, mul_neg, smul_neg]

theorem displacement_orthogonal (i : Fin 3) (u : Col) :
    columnPair ((K i).mulVec u) (β₀.mulVec u) = 0 := by
  have h := columnPair_swap ((K i).mulVec u) (β₀.mulVec u)
  unfold columnPair at h ⊢
  rw [displacement_adjoint, beta_adjoint, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    displ_beta, Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re] at h
  rw [displacement_adjoint, Matrix.mulVec_mulVec, displ_beta, Matrix.neg_mulVec,
    dotProduct_neg, Complex.neg_re]
  linarith only [h]

theorem displacement_pair (i j : Fin 3) (u : Col) :
    columnPair ((K i).mulVec u) ((K j).mulVec u) =
      if i = j then waveCurrent u 0 else 0 := by
  split_ifs with e
  · subst j
    rw [columnPair_self, displacement_density]
  have a : A i * A j = -(A j * A i) := standard_relations.anti _ _ (mt Fin.succ_inj.mp e)
  have h := columnPair_swap ((K i).mulVec u) ((K j).mulVec u)
  unfold columnPair at h ⊢
  simp only [displacement_adjoint, Matrix.mulVec_mulVec, kk, a, Matrix.neg_mulVec,
    dotProduct_neg, Complex.neg_re] at h ⊢
  linarith only [h]

private theorem sum_pair (f : Fin 3 → ℝ) (u v : Col) :
    columnPair (∑ i, f i • (K i).mulVec u) v =
      ∑ i, f i * columnPair ((K i).mulVec u) v := by
  simp only [Fin.sum_univ_three, columnPair_add, columnPair_smul]

/-- For a spatial action v in the span of u and βu, its commutator
relation forces two real projections. Both statements include d = 0. -/
theorem commutator_projection {u v : Col} {f : Fin 3 → ℝ}
    (span : v = c • u + (d - m) • β₀.mulVec u)
    (field : ∑ i, f i • (K i).mulVec u = (2 * d) • v) :
    (∀ i, f i * waveCurrent u 0 = 4*d*c * displacementFlux i u) ∧
      2*d * columnPair (β₀.mulVec u) v = 0 := by
  constructor
  · intro i
    have h := congrArg (fun w => columnPair w ((K i).mulVec u)) field
    rw [sum_pair, columnPair_smul, span, columnPair_add, columnPair_smul, columnPair_smul,
      columnPair_swap (β₀.mulVec u), displacement_orthogonal] at h
    simp only [displacement_pair, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h
    unfold displacementFlux
    linarith only [h]
  have h := congrArg (fun w => columnPair w (β₀.mulVec u)) field
  rw [sum_pair, columnPair_smul, columnPair_swap v] at h
  simpa only [displacement_orthogonal, mul_zero, Finset.sum_const_zero] using h.symm

end Zitter.SelfField
