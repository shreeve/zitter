/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.FrameDirection

/-!
# Pointwise square of the spatial Dirac equation

The hypothesis is a spatial zero mode at just one time. In the
square of the spatial equation commutators on the three coordinate
planes give the magnetic field with the sign appropriate to upper
spatial potential components.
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

/-- Kinetic four-momentum components indexed by the three spatial axes. -/
abbrev pauliMomentum (q : ℝ) (a : Pot) (ψ : Spinor) (i : Fin 3) : Spinor :=
  kineticColumn q a ψ i.succ

/-- Both two-spinors in the unnormalized moving frame. -/
abbrev spinComponents (ψ : Spinor) (x : Spacetime) := (spinFrame x).mulVec (ψ x)

private theorem contract_spatial (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q a ψ (slice t y) = 0) (y : Space) (j : Fin 3) :
    ∑ i, (A j * A i).mulVec (pauliMomentum q a (pauliMomentum q a ψ i) j (slice t y)) = 0 := by
  let z := slice t y
  have w (r : ℝ) :
      ∑ i : Fin 3, (A i).mulVec (pauliMomentum q a ψ i (z + r • basis j.succ)) = 0 := by
    have e := zero (fun i => (z + r • basis j.succ) i.succ)
    have b : (z + r • basis j.succ) 0 = t := by simp [z,slice,basis]
    rw [← b, slice_space] at e
    have p (i : Fin 3) : currentMatrix i.succ = A i := by rw [current_entries]; fin_cases i <;> rfl
    simpa only [spatialAction, p, neg_eq_zero] using e
  have d := HasDerivAt.fun_sum (u := Finset.univ) fun i : Fin 3 => fun _ =>
    mulVec_line (A i) (first_line ((smooth_kineticColumn ha hψ q i.succ).differentiable
      one_ne_zero) z j.succ)
  have e := d.unique ((hasDerivAt_const (0:ℝ) (0 : Col)).congr_of_eventuallyEq
    (Eventually.of_forall w))
  have v := w 0
  rw [zero_smul, add_zero] at v
  have b : ∑ i : Fin 3, (A i).mulVec (pauliMomentum q a (pauliMomentum q a ψ i) j z) = 0 := by
    change ∑ i, (A i).mulVec (Complex.I • firstD (kineticColumn q a ψ i.succ) j.succ z -
      (q * η j.succ * a z j.succ) • pauliMomentum q a ψ i z) = 0
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul,
      Finset.sum_sub_distrib, ← Finset.smul_sum]
    rw [e, v, smul_zero, smul_zero, sub_zero]
  simpa only [Matrix.mulVec_sum, Matrix.mulVec_mulVec, Matrix.mulVec_zero] using
    congrArg (A j).mulVec b

/-- A pointwise form of the magnetic term in the Pauli identity. -/
theorem zero_mode_square (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q a ψ (slice t y) = 0) (y : Space) :
    let x := slice t y
    ∑ i, pauliMomentum q a (pauliMomentum q a ψ i) i x =
      (q * strength a 3 2 x) • (blockSpin 0).mulVec (ψ x) +
      (q * strength a 1 3 x) • (blockSpin 1).mulVec (ψ x) +
      (q * strength a 2 1 x) • (blockSpin 2).mulVec (ψ x) := by
  intro x
  let W (i j : Fin 3) := (A i * A j).mulVec (pauliMomentum q a (pauliMomentum q a ψ j) i x)
  have d (i) : W i i = pauliMomentum q a (pauliMomentum q a ψ i) i x := by
    unfold W
    rw [show A i * A i = 1 from standard_relations.square _, Matrix.one_mulVec]
  have c (i j k : Fin 3) (ne : i ≠ j)
      (p : A i * A j = Complex.I • blockSpin k) :
      W i j + W j i =
        -((q * strength a j.succ i.succ x) • (blockSpin k).mulVec (ψ x)) := by
    have h : A j * A i = -(A i * A j) :=
      standard_relations.anti _ _ (mt Fin.succ_inj.mp ne.symm)
    simp only [W, pauliMomentum, h, Matrix.neg_mulVec]
    rw [kinetic_commutator ha hψ q x i.succ j.succ, Matrix.mulVec_add,
      add_right_comm, add_neg_cancel, zero_add, p, Matrix.smul_mulVec, Matrix.mulVec_smul,
      smul_smul, Complex.I_mul_I, neg_one_smul, Matrix.mulVec_smul]
  have a0 := c 1 2 0 (by decide) spin_products.1
  have a1 := c 2 0 1 (by decide) spin_products.2.1
  have a2 := c 0 1 2 (by decide) spin_products.2.2
  have e : ∑ i, ∑ j, W i j = 0 := Finset.sum_eq_zero
    fun i _ => contract_spatial ha hψ zero y i
  simp only [Fin.sum_univ_three, d] at e ⊢
  simp only [Fin.reduceSucc] at a0 a1 a2
  linear_combination (norm := abel) e - a0 - a1 - a2

/-- Explicit magnetic curvature for the scaled Hopf amplitude g. -/
theorem hopf_zero_square (hq : q ≠ 0) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0) (y : Space) :
    let a := hopfPotential q g
    let x := slice t y
    ∑ i, pauliMomentum q a (pauliMomentum q a ψ i) i x = (4*g / lossDen x ^ 3) •
      (∑ i : Fin 3, lossAxis x i.succ • blockSpin i).mulVec (ψ x) := by
  intro a x
  obtain ⟨f1,f2,f3⟩ := loss_magnetic hq x
  have e := zero_mode_square ((hopfPotential_smooth hq g).of_le (by decide)) hψ zero y
  dsimp only at e
  rw [e, hopf_strength hq, hopf_strength hq, hopf_strength hq, strength_swap _ 3 2,
    strength_swap _ 1 3, strength_swap _ 2 1, f1, f2, f3]
  have h (r : ℝ) : q * (g/3 * -(-(12 * r) / (q * lossDen x ^ 3))) =
      4*g / lossDen x ^ 3 * r := by
    have p := lossDen_pos x
    field_simp
    ring
  simp only [Fin.sum_univ_three, Fin.reduceSucc, Matrix.add_mulVec, Matrix.smul_mulVec,
    smul_add, h, mul_smul]
  rfl

end Zitter.SelfField
