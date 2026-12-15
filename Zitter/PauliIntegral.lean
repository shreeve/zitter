/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpinorParts
import Zitter.SpinCurvature

/-!
# Pauli identity on a compact spatial slice

The mixed products of two different spatial momenta integrate to a
commutator. Its sign and the coefficient of the spin term use the
same lower-index field tensor as the energy-exchange law.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {t : ℝ}

private theorem alpha_pair (i j : Fin 3) (u v : Col) :
    columnPair ((A i).mulVec u) ((A j).mulVec v) =
      columnPair u ((A i * A j).mulVec v) := by
  have e : currentMatrix i.succ = A i := by rw [current_entries]; fin_cases i <;> rfl
  rw [columnPair, ← e, alpha_adjoint, Matrix.mulVec_mulVec, columnPair]

private theorem skew (i j : Fin 3) (ne : i ≠ j) (u v : Col) :
    columnPair v ((A i * A j).mulVec u) = - columnPair u ((A i * A j).mulVec v) := by
  rw [← alpha_pair, columnPair_swap, alpha_pair]
  have h : A j * A i = -(A i * A j) := standard_relations.anti _ _ (mt Fin.succ_inj.mp ne.symm)
  rw [h, Matrix.neg_mulVec, columnPair, columnPair, dotProduct_neg, Complex.neg_re]

private theorem pair_second (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ)
    (cp : HasCompactSupport (fun x => ψ (slice t x))) (q : ℝ) (i j : Fin 3) (R : M) :
    Integrable (fun x => columnPair (ψ (slice t x))
      (R.mulVec (kineticColumn q a (kineticColumn q a ψ j.succ) i.succ (slice t x)))) :=
  pair_matrix_integrable (hψ.continuous.comp (smooth_slice t).continuous)
    ((kinetic_continuous ha.continuous (smooth_kineticColumn ha hψ q j.succ) q i.succ).comp
      (smooth_slice t).continuous) cp R

private theorem comm_pair (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ)
    (q : ℝ) (i j : Fin 3) (z : Spacetime) :
    let R := A i * A j
    let p := kineticColumn q a ψ
    columnPair (ψ z) (R.mulVec (kineticColumn q a (p j.succ) i.succ z)) -
    columnPair (ψ z) (R.mulVec (kineticColumn q a (p i.succ) j.succ z)) =
      q * strength a j.succ i.succ z * planeSpin i j (ψ z) := by
  dsimp only
  rw [kinetic_commutator ha hψ q z i.succ j.succ, smul_comm Complex.I,
    Matrix.mulVec_add, Matrix.mulVec_smul, columnPair, dotProduct_add, Complex.add_re,
    dotProduct_smul, Complex.smul_re, smul_eq_mul, columnPair, add_sub_cancel_left]
  rfl

/-- The cross term in the square of the spatial Hamiltonian on
one coordinate plane. This calculation uses no dynamics. -/
theorem plane_integral (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ)
    (cp : HasCompactSupport (fun x => ψ (slice t x))) (q : ℝ) {i j : Fin 3} (ne : i ≠ j) :
    let p := kineticColumn q a ψ
    let b (x) := q * strength a j.succ i.succ (slice t x) * planeSpin i j (ψ (slice t x))
    Integrable b ∧ (∫ x, b x) =
      2 * ∫ x, columnPair (p i.succ (slice t x)) ((A i * A j).mulVec (p j.succ (slice t x))) := by
  let R := A i * A j
  let p := kineticColumn q a ψ
  let g (s l : Fin 3) (x : Space) := columnPair (ψ (slice t x))
    (R.mulVec (kineticColumn q a (p l.succ) s.succ (slice t x)))
  have e (x : Space) : q*strength a j.succ i.succ (slice t x) * planeSpin i j (ψ (slice t x)) =
      g i j x - g j i x := (comm_pair ha hψ q i j _).symm
  have ig (s l) : Integrable (g s l) := pair_second ha hψ cp q s l R
  have h (s l : Fin 3) : (∫ x, g s l x) =
      ∫ x, columnPair (p s.succ (slice t x)) (R.mulVec (p l.succ (slice t x))) :=
    (kinetic_parts ha.continuous (hψ.of_le (by decide)) (smooth_kineticColumn ha hψ q _)
      cp q s R).symm
  dsimp only
  simp_rw [e]
  refine ⟨(ig i j).sub (ig j i), ?_⟩
  rw [integral_sub (ig i j) (ig j i), h i j, h j i]
  have a₀ (x : Space) : columnPair (p j.succ (slice t x)) (R.mulVec (p i.succ (slice t x))) =
      -columnPair (p i.succ (slice t x)) (R.mulVec (p j.succ (slice t x))) := skew i j ne _ _
  simp_rw [a₀]
  rw [integral_neg, sub_neg_eq_add, ← two_mul]


private theorem alpha_norm (i : Fin 3) (u : Col) :
    waveCurrent ((A i).mulVec u) 0 = waveCurrent u 0 := by
  rw [← columnPair_self, alpha_pair, show A i * A i = 1 from standard_relations.square _,
    Matrix.one_mulVec, columnPair_self]

private theorem density_add (u v : Col) :
    waveCurrent (u + v) 0 = waveCurrent u 0 + 2 * columnPair u v + waveCurrent v 0 := by
  simpa using density_shift u v 1

private theorem density_neg (u : Col) : waveCurrent (-u) 0 = waveCurrent u 0 := by
  simpa using congrFun (current_smul (-1) u) 0

private theorem spatial_square (p : Fin 3 → Col) :
    waveCurrent (-∑ i : Fin 3, (currentMatrix i.succ).mulVec (p i)) 0 =
      (∑ i, waveCurrent (p i) 0) +
      2*(columnPair (p 1) ((A 1 * A 2).mulVec (p 2)) +
        columnPair (p 2) ((A 2 * A 0).mulVec (p 0)) +
        columnPair (p 0) ((A 0 * A 1).mulVec (p 1))) := by
  have e (i : Fin 3) : currentMatrix i.succ = A i := by rw [current_entries]; fin_cases i <;> rfl
  simp only [density_neg, e, Fin.sum_univ_three, density_add, columnPair_add,
    columnPair_swap ((A 0).mulVec _) ((A 2).mulVec _), alpha_norm, alpha_pair]
  ring

theorem momentumSquare_continuous (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ) (q : ℝ) :
    Continuous (momentumSquare q a ψ) := by
  unfold momentumSquare
  exact continuous_finsetSum _ (fun i _ =>
    (smooth_current 0).continuous.comp (smooth_kineticColumn ha hψ q i.succ).continuous)

theorem momentumSquare_integrable (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ)
    (cp : HasCompactSupport (fun x => ψ (slice t x))) (q : ℝ) :
    Integrable (fun x => momentumSquare q a ψ (slice t x)) := by
  unfold momentumSquare
  apply integrable_finsetSum
  intro i _
  have s := ((smooth_kineticColumn ha hψ q i.succ).comp (smooth_slice t)).continuous
  apply ((smooth_current 0).continuous.comp s).integrable_of_hasCompactSupport
  exact (kinetic_compact (hψ.differentiable (by decide)) cp q a i).comp_left
    (g := fun u => waveCurrent u 0) (by simp [waveCurrent])

/-- Integrated Pauli identity in the paper's index conventions.
It is an identity on arbitrary C² compact spatial slices, regardless
of whether the wave solves the Dirac equation. -/
theorem pauli_integral (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ)
    (cp : HasCompactSupport (fun x => ψ (slice t x))) (q : ℝ) :
    Integrable (fun x => pauliCorrection q a ψ (slice t x)) ∧
    (∫ x, actionDensity q a ψ (t, x)) =
      (∫ x, momentumSquare q a ψ (slice t x)) + ∫ x, pauliCorrection q a ψ (slice t x) := by
  let p (i : Fin 3) (x) := kineticColumn q a ψ i.succ (slice t x)
  let b (i j) (x) := columnPair (p i x) ((A i * A j).mulVec (p j x))
  have c (i) : Continuous (p i) :=
    (smooth_kineticColumn ha hψ q _).continuous.comp (smooth_slice t).continuous
  have hi (i j) : Integrable (b i j) := pair_matrix_integrable (c i) (c j)
    (kinetic_compact (hψ.differentiable (by decide)) cp q a _) _
  have sum : Integrable (fun x => b 1 2 x + b 2 0 x) := (hi 1 2).add (hi 2 0)
  have diff (x) : actionDensity q a ψ (t, x) = momentumSquare q a ψ (slice t x) +
      2*(b 1 2 x + b 2 0 x + b 0 1 x) := spatial_square (fun i => p i x)
  obtain ⟨ia, ea⟩ := plane_integral ha hψ cp q (by decide : (1 : Fin 3) ≠ 2)
  obtain ⟨ib, eb⟩ := plane_integral ha hψ cp q (by decide : (2 : Fin 3) ≠ 0)
  obtain ⟨ic, ec⟩ := plane_integral ha hψ cp q (by decide : (0 : Fin 3) ≠ 1)
  refine ⟨(ia.add ib).add ic, ?_⟩
  simp_rw [diff]
  have i := momentumSquare_integrable ha hψ cp q
  have j : Integrable (fun x => b 1 2 x + b 2 0 x + b 0 1 x) := sum.add (hi 0 1)
  rw [integral_add i (j.const_mul _), integral_const_mul, integral_add sum (hi 0 1),
    integral_add (hi 1 2) (hi 2 0)]
  congr 1
  rw [mul_add, mul_add]
  exact Eq.symm ((integral_add (ia.add ib) ic).trans (congrArg₂ (· + ·)
    ((integral_add ia ib).trans (congrArg₂ (· + ·) ea eb)) ec))

end Zitter.SelfField
