/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LinearModes

/-!
# Fixed density at a fixed magnetic field

At g = 5 put the two independent linear forms into the two
rest sectors and rotate the pair. This leaves density unchanged
pointwise while changing the integrated dipole amplitude.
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

/-- The real rotation of the two linear forms is spatially constant.
It acts before the opposite time phases are applied. -/
def rotatedPair (m θ : ℝ) : Spinor :=
  hopfMix m (cos θ) (sin θ) (-(sin θ : ℂ)) (cos θ)

theorem rotatedPair_smooth (m θ : ℝ) : ContDiff ℝ 2 (rotatedPair m θ) := hopfMix_smooth _ _ _ _ _

theorem rotatedPair_dirac (hq : q ≠ 0) (m θ : ℝ) :
    DiracMatrixA m 1 q (hopfPotential q 5) (rotatedPair m θ) := hopfMix_dirac hq _ _ _ _ _

theorem rotatedPair_zero (hq : q ≠ 0) (m θ : ℝ) (x : Spacetime) :
    spatialAction q (hopfPotential q 5) (rotatedPair m θ) x = 0 := hopfMix_zero hq _ _ _ _ _ _

private theorem rotate_norms (u v : ℂ) (θ : ℝ) :
    ‖(cos θ : ℂ)*u + (sin θ : ℂ)*v‖ ^ 2 + ‖-(sin θ : ℂ)*u + (cos θ : ℂ)*v‖ ^ 2 =
      ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re,
    Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_im, Complex.add_im,
    Complex.neg_im, Complex.ofReal_im]
  linear_combination (u.re^2 + u.im^2 + v.re^2 + v.im^2) * sin_sq_add_cos_sq θ

/-- Equality with the original round profile holds at every event
despite the different magnetic amplitude, sector shapes and nodes. -/
theorem rotatedPair_density (m θ : ℝ) (x : Spacetime) :
    waveCurrent (rotatedPair m θ x) 0 = waveCurrent (lossClock m x) 0 := by
  rw [rotatedPair, hopfMix_density, hopfLinear, hopfLinear, rotate_norms, hopf_coordinates, one_mul]

theorem rotatedPair_charge (m θ t : ℝ) :
    chargeAt (rotatedPair m θ) t = 1 := by
  simpa only [chargeAt, rotatedPair_density] using lossClock_charge m t

theorem rotatedPair_overlap (m θ t : ℝ) :
    integratedOverlap (rotatedPair m θ) t =
      Complex.exp (↑(2*m*t) * Complex.I) * ↑(sin (2*θ)/3) := by
  rw [rotatedPair, hopfMix_integrated, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_ofReal, sin_two_mul]
  push_cast
  ring

theorem rotatedPair_dipole (m θ t : ℝ) :
    (∫ y, dipoleDensity (rotatedPair m θ) t y) = -(sin (2*θ)/3) * cos (2*m*t) := by
  have e := rotatedPair_charge m θ t
  have hi := Integrable.of_integral_ne_zero (((profile_charge _ _).trans e).trans_ne one_ne_zero)
  rw [(hopf_dipole_overlap one_ne_zero (by norm_num : (5:ℝ) ≠ 0)
      (rotatedPair_dirac one_ne_zero m θ) (rotatedPair_smooth m θ)
      (fun _ => rotatedPair_zero one_ne_zero m θ _) hi).2, rotatedPair_overlap,
    Real.sign_of_pos (by norm_num : (0:ℝ) < 5), Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
  ring

end Zitter.SelfField
