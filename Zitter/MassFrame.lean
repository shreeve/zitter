/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ClockReadout

/-!
# Four orthogonal columns and the inverse mass problem

Use the real part of the Hermitian pairing. The four Clifford
generators C = (β, α¹, α², α³) send u to mutually orthogonal
columns, each with squared length ρ. The squared length missed by
this frame decides whether a scalar mass term can be absorbed in
a real electromagnetic four-potential. No equation is used here.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
private abbrev β₀ := CorrelationCircle.B
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}

theorem current_succ_matrix (i : Fin 3) : currentMatrix i.succ = standardCoeffs i.succ := by
  rw [current_entries]
  fin_cases i <;> rfl

theorem coeff_adjoint (i : Fin 4) (u v : Col) :
    columnPair ((standardCoeffs i).mulVec u) v =
      columnPair u ((standardCoeffs i).mulVec v) := by
  unfold columnPair
  cases i using Fin.cases with
  | zero => rw [show standardCoeffs 0 = β₀ by rfl, beta_adjoint]
  | succ j => rw [← current_succ_matrix, alpha_adjoint]

/-- The mass column and the three spatial potential columns are
orthogonal over the reals, even when the current is lightlike. -/
theorem mass_frame_gram (i j : Fin 4) (u : Col) :
    columnPair ((standardCoeffs i).mulVec u) ((standardCoeffs j).mulVec u) =
      if i = j then waveCurrent u 0 else 0 := by
  split
  · subst j
    rw [coeff_adjoint, Matrix.mulVec_mulVec, standard_relations.square, Matrix.one_mulVec,
      columnPair_self]
  next h =>
    have e := columnPair_swap ((standardCoeffs i).mulVec u) ((standardCoeffs j).mulVec u)
    rw [coeff_adjoint, coeff_adjoint j, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      standard_relations.anti i j h, Matrix.neg_mulVec, columnPair, columnPair, dotProduct_neg,
      Complex.neg_re] at e
    rw [coeff_adjoint, Matrix.mulVec_mulVec, columnPair, standard_relations.anti i j h,
      Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re]
    linarith

/-- Real expectations of the four generators, in order σ, J¹, J², J³. -/
def massMoments (u : Col) : Spacetime :=
  fun i => columnPair u ((standardCoeffs i).mulVec u)

theorem massMoments_zero (u : Col) : massMoments u 0 = scalarDensity u := rfl

theorem massMoments_succ (u : Col) (i : Fin 3) :
    massMoments u i.succ = waveCurrent u i.succ := by
  rw [massMoments, ← current_succ_matrix, columnPair, current_entry]

theorem massMoments_gap (u : Col) :
    waveCurrent u 0 ^ 2 - ∑ i, massMoments u i * massMoments u i =
      Q (waveCurrent u) - scalarDensity u ^ 2 := by
  rw [Fin.sum_univ_succ, massMoments_zero, Q_apply, Fin.sum_univ_three]
  simp only [massMoments_succ]
  simp only [show (0 : Fin 3).succ = 1 by rfl,
    show (1 : Fin 3).succ = 2 by rfl, show (2 : Fin 3).succ = 3 by rfl]
  ring

/-- A real combination of the mass and spatial columns. -/
def massFrame (c : Spacetime) (u : Col) : Col :=
  ∑ i, c i • (standardCoeffs i).mulVec u

theorem massFrame_pair (c : Spacetime) (u v : Col) :
    columnPair (massFrame c u) v =
      ∑ i, c i * columnPair ((standardCoeffs i).mulVec u) v := by
  simp only [massFrame, columnPair, star_sum, sum_dotProduct, Complex.re_sum,
    StarModule.star_smul, star_trivial, smul_dotProduct, Complex.smul_re, smul_eq_mul]

theorem massFrame_axis (c : Spacetime) (u : Col) (j : Fin 4) :
    columnPair (massFrame c u) ((standardCoeffs j).mulVec u) = c j * waveCurrent u 0 := by
  simp [massFrame_pair, mass_frame_gram]

theorem massFrame_self (c : Spacetime) (u : Col) :
    columnPair (massFrame c u) u = ∑ i, c i * massMoments u i := by
  rw [massFrame_pair]
  simp only [coeff_adjoint, massMoments]

theorem massFrame_expansion (u : Col) (d : ℝ) (c : Spacetime) :
    columnPair (d • u + massFrame c u) u = d * waveCurrent u 0 + ∑ i, c i * massMoments u i ∧
    ∀ i, columnPair (d • u + massFrame c u) ((standardCoeffs i).mulVec u) =
      d * massMoments u i + c i * waveCurrent u 0 := by
  simp only [columnPair_add, columnPair_smul, columnPair_self, massFrame_self, massFrame_axis,
    massMoments, and_self, implies_true]

theorem massFrame_remainder (u : Col) :
    waveCurrent ((waveCurrent u 0) • u - massFrame (massMoments u) u) 0 =
      waveCurrent u 0 * (Q (waveCurrent u) - scalarDensity u ^ 2) := by
  let r := (waveCurrent u 0) • u - massFrame (massMoments u) u
  have sub (v w z : Col) : columnPair (v - w) z = columnPair v z - columnPair w z := by
    rw [columnPair, star_sub, sub_dotProduct, Complex.sub_re]
    rfl
  have orth (i : Fin 4) : columnPair ((standardCoeffs i).mulVec u) r = 0 := by
    rw [columnPair_swap, show columnPair r _ = _ from sub _ _ _, columnPair_smul, massFrame_axis,
      ← show massMoments u i = columnPair u ((standardCoeffs i).mulVec u) from rfl, mul_comm,
      sub_self]
  have e : columnPair (massFrame (massMoments u) u) r = 0 := by
    simp only [massFrame_pair, orth, mul_zero, Finset.sum_const_zero]
  change waveCurrent r 0 = _
  rw [← columnPair_self, show columnPair r r = _ from sub _ _ r, e, sub_zero, columnPair_smul,
    columnPair_swap, show columnPair r u = _ from sub _ _ u, columnPair_smul, columnPair_self,
    massFrame_self, ← sq, massMoments_gap]

/-- Equality in the column projection is equivalent to a vanishing
pseudoscalar. This includes zero columns and null currents, where
division by the scalar density would be invalid. -/
theorem massFrame_exact_iff (u : Col) :
    waveCurrent u 0 • u = massFrame (massMoments u) u ↔
      Q (waveCurrent u) = scalarDensity u ^ 2 := by
  constructor
  · intro e
    by_cases z : waveCurrent u 0 = 0
    · rw [density_zero z]
      simp [scalarDensity, Q_apply, waveCurrent]
    have d := massFrame_remainder u
    rw [e, sub_self, show waveCurrent 0 0 = 0 by simp [waveCurrent]] at d
    exact sub_eq_zero.mp ((mul_eq_zero.mp d.symm).resolve_left z)
  · intro e
    apply sub_eq_zero.mp
    apply density_zero
    rw [massFrame_remainder, e, sub_self, mul_zero]

theorem massFrame_pseudoscalar (u : Col) :
    waveCurrent u 0 • u = massFrame (massMoments u) u ↔
      (star (u 0) * u 2 + star (u 1) * u 3).im = 0 := by
  rw [massFrame_exact_iff, current_square]
  simp

theorem massFrame_examples :
    let u : Col := ![1,0,0,0]
    let v : Col := ![1,0,Complex.I,0]
    massMoments u 0 = 1 ∧ massFrame (massMoments u) u = u ∧
    waveCurrent v 0 • v ≠ massFrame (massMoments v) v := by
  intro u v
  have e : waveCurrent u 0 = 1 := by norm_num [u, waveCurrent, dotProduct, Fin.sum_univ_four]
  refine ⟨?_, ?_, ?_⟩
  · rw [massMoments_zero]
    norm_num [u, scalarDensity, β₀, CorrelationCircle.B, standardCoeffs, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four]
  · have f := (massFrame_pseudoscalar u).mpr (by simp [u])
    rwa [e, one_smul, eq_comm] at f
  · rw [Ne, massFrame_pseudoscalar]
    simp [v]

/-- Eliminate all four frame coefficients by projection. -/
theorem massFrame_residual (u v : Col) (d : ℝ) (c : Spacetime)
    (h : v = d • u + massFrame c u) :
    waveCurrent u 0 * columnPair v u -
      ∑ i, massMoments u i * columnPair v ((standardCoeffs i).mulVec u) =
      d * (Q (waveCurrent u) - scalarDensity u ^ 2) := by
  obtain ⟨e, f⟩ := massFrame_expansion u d c
  rw [h, e, ← massMoments_gap, mul_add, mul_sub, Finset.mul_sum, Finset.mul_sum,
    show waveCurrent u 0 * (d * waveCurrent u 0) = d * waveCurrent u 0 ^ 2 by ring,
    add_sub_assoc, ← Finset.sum_sub_distrib, ← neg_add_eq_sub, ← Finset.sum_neg_distrib,
    add_comm]
  simp_rw [f]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem massFrame_kernel (u : Col) (d : ℝ) (c : Spacetime) :
    d • u + massFrame c u = 0 ↔
      d * (Q (waveCurrent u) - scalarDensity u ^ 2) = 0 ∧
      ∀ i, d * massMoments u i + c i * waveCurrent u 0 = 0 := by
  let v := d • u + massFrame c u
  have g := massFrame_residual u v d c rfl
  have e : ∀ i, columnPair v ((standardCoeffs i).mulVec u) =
      d * massMoments u i + c i * waveCurrent u 0 := (massFrame_expansion u d c).2
  change v = 0 ↔ _
  constructor
  · intro z
    rw [z] at g e
    constructor
    · rw [← g]
      simp [columnPair]
    · intro i
      rw [← e]
      simp [columnPair]
  rintro ⟨a, b⟩
  by_cases p : waveCurrent u 0 = 0
  · simp [v, density_zero p, massFrame]
  have orth (i) : columnPair v ((standardCoeffs i).mulVec u) = 0 := (e i).trans (b i)
  simp only [orth, mul_zero, Finset.sum_const_zero, sub_zero, a] at g
  have f := (mul_eq_zero.mp g).resolve_left p
  apply density_zero
  rw [← columnPair_self, show columnPair v v = _ from columnPair_add _ _ v,
    columnPair_smul, columnPair_swap u, f, massFrame_pair]
  simp only [fun i => columnPair_swap ((standardCoeffs i).mulVec u) v,
    orth, mul_zero, Finset.sum_const_zero, add_zero]

end Zitter.SelfField
