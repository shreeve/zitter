/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LinearPairing

/-!
# Independent linear modes in the two sectors

The two columns have the same magnetic amplitude 5. Allow an
arbitrary pair of linear forms, one in each sector. Neither a
relation between their zeros nor a shared spatial phase is imposed.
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

open Real
private abbrev β₀ := CorrelationCircle.B

theorem kineticColumn_add {χ : Spinor} (hψ : ContDiff ℝ 1 ψ) (hχ : ContDiff ℝ 1 χ)
    (q : ℝ) (a : Pot) (i : Fin 4) (x : Spacetime) :
    kineticColumn q a (ψ + χ) i x = kineticColumn q a ψ i x + kineticColumn q a χ i x := by
  have h := (first_line ((hψ.add hχ).differentiable one_ne_zero) x i).unique
    ((first_line (hψ.differentiable one_ne_zero) x i).add
      (first_line (hχ.differentiable one_ne_zero) x i))
  change firstD (ψ + χ) i x = _ at h
  simp only [kineticColumn, Pi.add_apply, smul_add, h]
  abel

theorem spatialAction_add {χ : Spinor} (hψ : ContDiff ℝ 1 ψ) (hχ : ContDiff ℝ 1 χ)
    (q : ℝ) (a : Pot) (x : Spacetime) :
    spatialAction q a (ψ + χ) x = spatialAction q a ψ x + spatialAction q a χ x := by
  simp only [spatialAction, kineticColumn_add hψ hχ, Matrix.mulVec_add,
    Finset.sum_add_distrib, neg_add]

/-- The factor 1/π gives unit charge for a unitary coefficient
matrix. The arguments a,b,c,d are the rows (a,b) and (c,d). -/
def hopfMix (m : ℝ) (a b c d : ℂ) : Spinor :=
  hopfMode [(a,b)] m (π:ℂ)⁻¹ 0 + hopfMode [(c,d)] m 0 (π:ℂ)⁻¹

theorem hopfMix_apply (m : ℝ) (a b c d : ℂ) (x : Spacetime) :
    hopfMix m a b c d x =
      lossWave m (hopfLinear a b x / π) (hopfLinear c d x / π) x := by
  funext i
  fin_cases i <;>
    simp [hopfMix, hopfMode_cons, hopfMode_nil, lossWave, lossSeed, Complex.real_smul,
      div_eq_mul_inv] <;> ring

theorem hopfMix_smooth (m : ℝ) (a b c d : ℂ) :
    ContDiff ℝ 2 (hopfMix m a b c d) :=
  (hopfMode_smooth _ _ _ _).add (hopfMode_smooth _ _ _ _)

theorem hopfMix_zero (hq : q ≠ 0) (m : ℝ) (a b c d : ℂ) (x : Spacetime) :
    spatialAction q (hopfPotential q 5) (hopfMix m a b c d) x = 0 := by
  have h (p : ℂ × ℂ) (z w : ℂ) :
      spatialAction q (hopfPotential q 5) (hopfMode [p] m z w) x = 0 := by
    have k := hopfMode_zero hq [p] m z w x
    rw [show (3 + 2 * [p].length:ℝ) = 5 by norm_num] at k
    exact k
  unfold hopfMix
  rw [spatialAction_add ((hopfMode_smooth _ _ _ _).of_le (by decide))
    ((hopfMode_smooth _ _ _ _).of_le (by decide)), h, h, zero_add]

theorem hopfMix_rate (q m : ℝ) (a b c d : ℂ) (x : Spacetime) :
    kineticColumn q (hopfPotential q 5) (hopfMix m a b c d) 0 x =
      m • β₀.mulVec (hopfMix m a b c d x) := by
  unfold hopfMix
  rw [kineticColumn_add ((hopfMode_smooth _ _ _ _).of_le (by decide))
    ((hopfMode_smooth _ _ _ _).of_le (by decide)), hopfMode_rate, hopfMode_rate,
    Pi.add_apply, Matrix.mulVec_add, smul_add]

theorem hopfMix_dirac (hq : q ≠ 0) (m : ℝ) (a b c d : ℂ) :
    DiracMatrixA m 1 q (hopfPotential q 5) (hopfMix m a b c d) := by
  apply dirac_of_spatialAction ((hopfMix_smooth m a b c d).differentiable (by decide))
  intro x
  rw [hopfMix_zero hq, hopfMix_rate, sub_self]

theorem hopfMix_density (m : ℝ) (a b c d : ℂ) (x : Spacetime) :
    waveCurrent (hopfMix m a b c d x) 0 =
      (‖hopfLinear a b x‖ ^ 2 + ‖hopfLinear c d x‖ ^ 2) * waveCurrent (lossClock m x) 0 := by
  rw [hopfMix_apply, loss_density, lossClock_density, norm_div, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos pi_pos]
  simp only [div_eq_mul_inv, mul_pow, inv_pow]
  ring

theorem hopfMix_overlap (m : ℝ) (a b c d : ℂ) (x : Spacetime) :
    sectorOverlap (hopfMix m a b c d x) =
      (Complex.exp (↑(2*m*x 0) * Complex.I) / (π : ℂ)^2) *
        (star (hopfLinear a b x) * hopfLinear c d x * ((lossDen x)⁻¹ ^ 2 : ℝ)) := by
  rw [hopfMix_apply, loss_overlap, Complex.real_smul, star_div₀, Complex.star_def,
    Complex.conj_ofReal]
  ring

theorem hopfMix_integrated (m : ℝ) (a b c d : ℂ) (t : ℝ) :
    integratedOverlap (hopfMix m a b c d) t =
      Complex.exp (↑(2*m*t) * Complex.I) *
        (2/3 * (star a * c + 2 * star b * d)) := by
  have e (y : Space) :
      sectorOverlap (hopfMix m a b c d (slice t y)) =
        (Complex.exp (↑(2*m*t) * Complex.I) / (π:ℂ)^2) *
        (star (hopfLinear a b (slice t y)) * hopfLinear c d (slice t y) *
          (radialWeight 1 y ^ 2 : ℝ)) := by
    rw [hopfMix_overlap, lossDen_slice]
    rfl
  simp only [integratedOverlap, e, integral_const_mul, hopf_linear_pairing]
  have p := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  field_simp

end Zitter.SelfField
