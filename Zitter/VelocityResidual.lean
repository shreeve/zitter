/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RotatingTorus

/-!
# Measuring a small speed deficit without subtracting nearly equal numbers

The current velocity is the unique least-squares fit of the
identity by a real linear combination of the alpha matrices
acting on this column. The minimum relative squared residual
is one minus the squared speed. No Dirac equation is required.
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
variable {k : ℕ} {j : Fin 4} {u v z : ℂ}

open Polynomial
variable {p p' : Polynomial ℂ}

variable {ω s b : ℝ} {n : ℕ}

variable {γ : ℝ → Spacetime}

open scoped RealInnerProductSpace

theorem velocity_least_squares {v : Col} (h : 0 < waveCurrent v 0) (b : EuclideanSpace ℝ (Fin 3)) :
    let a := (waveCurrent v 0)⁻¹ • current3 v
    waveCurrent (staticAction 1 b v) 0 / waveCurrent v 0 = 1 - ‖a‖^2 + ‖b - a‖^2 := by
  intro a
  have d : current3 v = waveCurrent v 0 • a :=
    (smul_inv_smul₀ h.ne' (current3 v)).symm
  rw [static_square, norm_sub_sq_real, d, real_inner_smul_right]
  field_simp
  ring

theorem velocity_residual {v : Col} (h : 0 < waveCurrent v 0) :
    waveCurrent (staticAction 1 ((waveCurrent v 0)⁻¹ • current3 v) v) 0 / waveCurrent v 0 =
      Q (currentRate v) := by
  rw [velocity_least_squares h, sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,
    currentRate_deficit h,EuclideanSpace.real_norm_sq_eq]
  rfl

theorem velocity_residual_unique {v : Col} (h : 0 < waveCurrent v 0)
    (b : EuclideanSpace ℝ (Fin 3)) :
    waveCurrent (staticAction 1 b v) 0 / waveCurrent v 0 = Q (currentRate v) ↔
      b = (waveCurrent v 0)⁻¹ • current3 v := by
  rw [velocity_least_squares h,← velocity_residual h,velocity_least_squares h,
    sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,add_eq_left,
    sq_eq_zero_iff,norm_eq_zero,sub_eq_zero]

theorem null_velocity_fit {v : Col} (h : 0 < waveCurrent v 0) :
    staticAction 1 ((waveCurrent v 0)⁻¹ • current3 v) v = 0 ↔ Q (waveCurrent v) = 0 := by
  have b := velocity_residual h
  rw [currentRate, QuadraticMap.map_smul,smul_eq_mul] at b
  have a : (waveCurrent v 0)⁻¹ ≠ 0 := inv_ne_zero h.ne'
  constructor
  · intro k
    rw [k,show waveCurrent 0 0 = 0 by simp [waveCurrent],zero_div] at b
    exact (mul_eq_zero.mp b.symm).resolve_left (mul_ne_zero a a)
  intro k
  rw [k,mul_zero] at b
  exact density_zero ((div_eq_zero_iff.mp b).resolve_right h.ne')

end Zitter.SelfField
