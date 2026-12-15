/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GaussCharge

/-!
# The free displacement matrices in a time-dependent field

Write Hₛψ = −∑ αⁱ pᵢψ for the spatial part of the minimally coupled
Hamiltonian. The real pairing of βψ with Hₛψ is a divergence. Its flux
is half the local expectation of K = −iβα, the same matrices as in
the free rest-frame displacement. No solution assumption is needed.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

/-- Real part of the Hermitian pairing of columns. -/
def columnPair (u v : Col) : ℝ := (star u ⬝ᵥ v).re

theorem columnPair_self (u : Col) : columnPair u u = waveCurrent u 0 := rfl

theorem columnPair_swap (u v : Col) : columnPair u v = columnPair v u := by
  unfold columnPair
  rw [Matrix.star_dotProduct u v]
  rfl

theorem columnPair_add (u v w : Col) :
    columnPair (u + v) w = columnPair u w + columnPair v w := by
  rw [columnPair, star_add, add_dotProduct, Complex.add_re]
  rfl

theorem columnPair_smul (u v : Col) (r : ℝ) : columnPair (r • u) v = r * columnPair u v := by
  simp [columnPair, StarModule.star_smul, smul_dotProduct]

theorem density_shift (u v : Col) (r : ℝ) :
    waveCurrent (u + r • v) 0 = waveCurrent u 0 + 2*r*columnPair u v + r^2*waveCurrent v 0 := by
  rw [← columnPair_self, columnPair_add, columnPair_smul, columnPair_swap u,
    columnPair_swap v, columnPair_add, columnPair_add, columnPair_smul, columnPair_smul,
    columnPair_self, columnPair_self, columnPair_swap v u]
  ring

theorem columnPair_bound (u v : Col) :
    2 * |columnPair u v| ≤ waveCurrent u 0 + waveCurrent v 0 := by
  have a := density_nonneg (u + (1 : ℝ) • v)
  have b := density_nonneg (u + (-1 : ℝ) • v)
  rw [density_shift] at a b
  rcases le_total 0 (columnPair u v) with p | p
  · rw [abs_of_nonneg p]
    linarith
  · rw [abs_of_nonpos p]
    linarith

theorem beta_density (u : Col) :
    waveCurrent (CorrelationCircle.B.mulVec u) 0 = waveCurrent u 0 := by
  rw [← columnPair_self, columnPair, beta_adjoint, Matrix.mulVec_mulVec,
    show CorrelationCircle.B * CorrelationCircle.B = 1 from standard_relations.square 0,
    Matrix.one_mulVec]
  rfl

private theorem spatial_matrix (i : Fin 3) : currentMatrix i.succ = A i := by
  rw [current_entries]
  fin_cases i <;> rfl

theorem displacement_adjoint (i : Fin 3) (u v : Col) :
    star ((K i).mulVec u) ⬝ᵥ v = star u ⬝ᵥ (K i).mulVec v := by
  have h := alpha_adjoint i.succ u (CorrelationCircle.B.mulVec v)
  rw [spatial_matrix] at h
  rw [K, Matrix.smul_mulVec, Matrix.smul_mulVec, StarModule.star_smul, smul_dotProduct,
    dotProduct_smul, ← Matrix.mulVec_mulVec, beta_adjoint, h,
    Matrix.mulVec_mulVec, show A i * CorrelationCircle.B =
       -(CorrelationCircle.B * A i) from
      standard_relations.anti _ _ (Fin.succ_ne_zero i), Matrix.neg_mulVec, dotProduct_neg]
  simp

theorem displacement_density (i : Fin 3) (u : Col) :
    waveCurrent ((K i).mulVec u) 0 = waveCurrent u 0 := by
  rw [← columnPair_self, columnPair, displacement_adjoint, Matrix.mulVec_mulVec,
    kk, show A i * A i = 1 from standard_relations.square _, Matrix.one_mulVec]
  rfl

/-- The expectation density of the rest displacement in units of 1/m. -/
def displacementFlux (i : Fin 3) (u : Col) : ℝ := columnPair u ((K i).mulVec u) / 2

theorem displacementFlux_bound (i : Fin 3) (u : Col) :
    2 * |displacementFlux i u| ≤ waveCurrent u 0 := by
  have e := columnPair_bound u ((K i).mulVec u)
  rw [displacement_density] at e
  rw [displacementFlux, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

private theorem cross_imaginary (i : Fin 3) (u : Col) :
    (star (CorrelationCircle.B.mulVec u) ⬝ᵥ (currentMatrix i.succ).mulVec u).re = 0 := by
  have h := columnPair_swap (CorrelationCircle.B.mulVec u) ((currentMatrix i.succ).mulVec u)
  unfold columnPair at h
  rw [beta_adjoint, alpha_adjoint, spatial_matrix, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, show A i * CorrelationCircle.B = -(CorrelationCircle.B * A i) from
      standard_relations.anti _ _ (Fin.succ_ne_zero i), Matrix.neg_mulVec, dotProduct_neg,
      Complex.neg_re] at h
  rw [beta_adjoint, spatial_matrix, Matrix.mulVec_mulVec]
  linarith

private theorem kinetic_cross (i : Fin 3) (u v : Col) (b : ℝ) :
    -(star (CorrelationCircle.B.mulVec u) ⬝ᵥ
      (currentMatrix i.succ).mulVec (Complex.I • v - b • u)).re =
    columnPair u ((K i).mulVec v) := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, Complex.sub_re, Complex.smul_re, cross_imaginary,
    smul_zero, sub_zero, beta_adjoint, spatial_matrix, Matrix.mulVec_mulVec,
    columnPair, K, Matrix.smul_mulVec, dotProduct_smul, neg_smul, Complex.neg_re]

theorem displacementFlux_smooth (i : Fin 3) : ContDiff ℝ 1 (displacementFlux i) := by
  apply ContDiff.div_const
  apply Complex.reCLM.contDiff.comp (f := fun u : Col => star u ⬝ᵥ (K i).mulVec u)
  unfold Matrix.mulVec dotProduct
  have hs (k : Fin 4) : ContDiff ℝ 1 (fun u : Col => star u k) :=
    Complex.conjCLE.contDiff.comp (contDiff_apply ℝ (fun _ => ℂ) k)
  fun_prop

private theorem displacement_line {u : ℝ → Col} {d : Col} (i : Fin 3)
    (h : HasDerivAt u d 0) :
    HasDerivAt (fun s => displacementFlux i (u s)) (columnPair (u 0) ((K i).mulVec d)) 0 := by
  have w := (inner_line h (mulVec_line (K i) h)).div_const 2
  have e := columnPair_swap d ((K i).mulVec (u 0))
  unfold columnPair at e
  rw [displacement_adjoint] at e
  rw [Complex.add_re, e, ← two_mul, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at w
  exact w

/-- The spatial covariant Dirac operator applied to the wave. -/
def spatialAction (q : ℝ) (a : Pot) (ψ : Spinor) (x : Spacetime) : Col :=
  -∑ i : Fin 3, (currentMatrix i.succ).mulVec (kineticColumn q a ψ i.succ x)

/-- The displacement divergence is the real pairing with βψ. The
potential contribution cancels pointwise for arbitrary real a. -/
theorem displacement_divergence (hψ : ContDiff ℝ 1 ψ) (q : ℝ) (a : Pot) (t : ℝ) (x : Space) :
    ∑ i, pd (fun y => displacementFlux i (ψ (slice t y))) i x =
    columnPair (CorrelationCircle.B.mulVec (ψ (slice t x)))
      (spatialAction q a ψ (slice t x)) := by
  have step (i : Fin 3) : pd (fun y => displacementFlux i (ψ (slice t y))) i x =
      columnPair (ψ (slice t x)) ((K i).mulVec (firstD ψ i.succ (slice t x))) := by
    have h : Differentiable ℝ (fun y => displacementFlux i (ψ y)) :=
      ((displacementFlux_smooth i).comp hψ).differentiable one_ne_zero
    rw [pd_slice h]
    have d := displacement_line i
      (first_line (hψ.differentiable one_ne_zero) (slice t x) i.succ)
    simp only [zero_smul, add_zero] at d
    exact (first_line h (slice t x) i.succ).unique d
  rw [columnPair, spatialAction, dotProduct_neg, dotProduct_sum, Complex.neg_re,
    Complex.re_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (step i).trans (kinetic_cross i _ _ _).symm

/-- On shell the spatial action is the time momentum less the bare
mass term, pointwise. -/
theorem spatialAction_time (eq : DiracMatrixA m 1 q a ψ)
    (hψ : Differentiable ℝ ψ) (x : Spacetime) :
    spatialAction q a ψ x = kineticColumn q a ψ 0 x - m • CorrelationCircle.B.mulVec (ψ x) := by
  have e := contracted_equation eq hψ x
  rw [Fin.sum_univ_succ, current_entries 0, Matrix.cons_val_zero, Matrix.one_mulVec] at e
  rw [e.symm, sub_add_cancel_left, spatialAction]

/-- Energy measured by the matter tensor, split into mass and
spatial kinetic terms. -/
theorem matter_energy_split (eq : DiracMatrixA m 1 q a ψ)
    (hψ : Differentiable ℝ ψ) (x : Spacetime) :
    matterStress q a ψ 0 0 x = m * scalarDensity (ψ x) +
      columnPair (ψ x) (spatialAction q a ψ x) := by
  rw [spatialAction_time eq hψ, matterStress, current_entries, Matrix.cons_val_zero,
    Matrix.one_mulVec, show η 0 = 1 by rfl, one_mul, columnPair, dotProduct_sub,
    dotProduct_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul, scalarDensity]
  ring

end Zitter.SelfField
