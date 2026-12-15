/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RingDiagonal

/-!
# Exactly two moving fibres in the diagonal family

The phase and the sign affect the direction of the current.
Both disappear from the union of its two lightlike loci.
At a point on the axis the chart ratio defaults to zero in
Lean. Neither target is zero, and the current there is timelike.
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

theorem ringPoint_norm (z : ℂ) (ω t : ℝ) : ‖ringPoint z ω t‖ = ‖z‖ := by
  rw [ringPoint,norm_mul,helixPhase_norm,mul_one]

theorem ringPoint_ne (nz : z ≠ 0) (ω t : ℝ) : ringPoint z ω t ≠ 0 :=
  mul_ne_zero nz (helixPhase_ne _ _)

private theorem diagonal_equivalence {U V A d ε : ℂ}
    (hu : u ≠ 0) (hz : z ≠ 0) (hd : d ≠ 0) (hA : A ≠ 0)
    (he : ε = 1 ∨ ε = -1) :
    (u*U/d ≠ 0 ∧ ((ε / z * u * V / d) * A = u*U/d ∨
    (ε / z * u * V / d) * A = -(u*U/d))) ↔
    V / U = z * A⁻¹ ∨ V / U = -(z * A⁻¹) := by
  by_cases h : U = 0
  · simp [h,hz,hA]
  rw [and_iff_right (div_ne_zero (mul_ne_zero hu h) hd)]
  rcases he with rfl|rfl
  · field_simp
  field_simp
  rw [neg_inj,neg_eq_iff_eq_neg,or_comm]

theorem diagonal_NullAt_iff (hu : u ≠ 0) (hz : z ≠ 0)
    {ε : ℂ} (he : ε = 1 ∨ ε = -1) (m : ℝ) (w : Spacetime) :
    NullAt (hopfMix m u 0 0 (ε / z * u)) w ↔
      hopfRatio w = ringPoint z (2*m) (w 0) ∨ hopfRatio w = -ringPoint z (2*m) (w 0) := by
  have p := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have e := lossWave_NullAt m (hopfLinear u 0 w / π) (hopfLinear 0 (ε / z * u) w / π) w
  unfold NullAt at e ⊢
  rw [hopfMix_apply,e]
  simp only [hopfLinear, zero_mul, add_zero, zero_add]
  rw [ringPoint,helixPhase_neg,hopfRatio]
  exact diagonal_equivalence hu hz p (helixPhase_ne (2*m) (w 0)) he

end Zitter.SelfField
