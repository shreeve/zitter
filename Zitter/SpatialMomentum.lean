/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SliceSobolev
import Zitter.DiracContinuity

/-!
# Magnetic spatial derivatives of a Dirac column

The real part of the density derivative is unchanged by a real
connection. Its three partial derivatives can all be estimated by
the covariant momentum, before any field equation is imposed.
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

/-- Sum of the three squared covariant momenta at a space-time point.
This differs from the squared norm after summing with the α matrices. -/
def momentumSquare (q : ℝ) (a : Pot) (ψ : Spinor) (x : Spacetime) : ℝ :=
  ∑ i : Fin 3, waveCurrent (kineticColumn q a ψ i.succ x) 0

theorem momentumSquare_nonneg (q : ℝ) (a : Pot) (ψ : Spinor) (x : Spacetime) :
    0 ≤ momentumSquare q a ψ x :=
  Finset.sum_nonneg fun _ _ => density_nonneg _

theorem momentumSquare_examples (x : Spacetime) :
    momentumSquare 0 (fun _ => 1) (fun _ => spinUp) x = 0 ∧
    momentumSquare 1 (fun _ => 1) (fun _ => spinUp) x = 3 := by
  norm_num [momentumSquare, kineticColumn, firstD, Fin.sum_univ_three, spinUp, η,
    waveCurrent, dotProduct, Fin.sum_univ_four]

theorem columnPair_sq (u v : Col) :
    columnPair u v ^ 2 ≤ waveCurrent u 0 * waveCurrent v 0 := by
  have pos (r : ℝ) : 0 ≤ waveCurrent v 0 * (r*r) + 2 * columnPair u v * r +
      waveCurrent u 0 := by
    have h := density_nonneg (u + r • v)
    rw [density_shift] at h
    linarith only [h]
  have d := discrim_le_zero pos
  unfold discrim at d
  linarith only [d]

theorem density_imag (u : Col) : waveCurrent (Complex.I • u) 0 = waveCurrent u 0 := by
  change (star (Complex.I • u) ⬝ᵥ (Complex.I • u)).re = (star u ⬝ᵥ u).re
  rw [star_smul, smul_dotProduct, dotProduct_smul, Complex.star_def, Complex.conj_I,
    smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

private theorem pair_kinetic (u v : Col) (b : ℝ) :
    columnPair (Complex.I • u) (Complex.I • v - b • u) = columnPair u v := by
  have e : (star u ⬝ᵥ u).im = 0 := by
    have h := congrArg Complex.im (Matrix.star_dotProduct u u)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  rw [columnPair, star_smul, smul_dotProduct, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    Complex.star_def, Complex.conj_I, columnPair]
  simp [e]

theorem density_gradient (hψ : ContDiff ℝ 1 ψ) (q : ℝ) (a : Pot) (t : ℝ) (x : Space) :
    ∑ i, pd (fun y => waveCurrent (ψ (slice t y)) 0) i x ^ 2 ≤
      4 * waveCurrent (ψ (slice t x)) 0 * momentumSquare q a ψ (slice t x) := by
  let z := slice t x
  have diff := hψ.differentiable one_ne_zero
  have s := ((smooth_current 0).comp hψ).differentiable one_ne_zero
  have e (i : Fin 3) : pd (fun y => waveCurrent (ψ (slice t y)) 0) i x =
      2 * columnPair (Complex.I • ψ z) (kineticColumn q a ψ i.succ z) := by
    have h := first_line diff z i.succ
    have w := inner_line h h
    simp only [zero_smul, add_zero, Complex.add_re] at w
    rw [pd_slice (χ := fun y => waveCurrent (ψ y) 0) s, kineticColumn, pair_kinetic]
    have v := columnPair_swap (firstD ψ i.succ z) (ψ z)
    unfold columnPair at v
    rw [v, ← two_mul] at w
    exact (first_line s z i.succ).unique w
  unfold momentumSquare
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [e, mul_pow]
  have cs := columnPair_sq (Complex.I • ψ z) (kineticColumn q a ψ i.succ z)
  rw [density_imag] at cs
  unfold z at *
  linarith only [cs]

end Zitter.SelfField
