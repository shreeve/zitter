/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.EquatorStops

/-!
# A lightlike value of the current versus an integral curve

The current may be lightlike at points of a prescribed test
curve even when it is nowhere tangent to the curve. Positivity
excludes nodes. The algebraic factorization below also covers
the nodes, so that it can be continued analytically.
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

/-- A point of nonzero lightlike Dirac current. This says nothing
about the motion of that point as a pattern. -/
def NullAt (ψ : Spinor) (x : Spacetime) : Prop :=
  0 < waveCurrent (ψ x) 0 ∧ Q (waveCurrent (ψ x)) = 0

/-- A lightlike current at every point of the reference helix.
Use the positive sense of rotation. Tangency is a separate test. -/
def NullHelix (ψ : Spinor) (ω : ℝ) : Prop :=
  0 < ω ∧ ∀ s, NullAt ψ (zitterPos ω s)

theorem NullAt_flip : NullAt (fun w => sectorFlip (ψ w)) x ↔ NullAt ψ x := by
  have p (v : Col) : Q (waveCurrent (sectorFlip v)) = Q (waveCurrent v) := by
    have a := flip_flow v 0
    have b := flip_flow v 1
    have c := flip_flow v 2
    simp only [Fin.reduceSucc] at a b c
    rw [Q_apply, Q_apply, flip_density, a, b, c, neg_sq, neg_sq, neg_sq]
  rw [NullAt, NullAt, flip_density, p]

theorem NullHelix_flip : NullHelix (fun w => sectorFlip (ψ w)) ω ↔ NullHelix ψ ω := by
  simp only [NullHelix, NullAt_flip]

theorem NullHelix_examples :
    (∀ ω : ℝ, 0 < ω → NullHelix (lossClock 0) ω) ∧
    (∀ ω, ¬NullHelix 0 ω) ∧ ¬NullHelix (lossClock 1) 1 ∧ ¬NullHelix (lossClock 0) 0 := by
  refine ⟨fun w h => ⟨h,fun s => ⟨lossClock_density_pos _ _, ?_⟩⟩,
    fun w u => ?_,fun u => ?_,fun u => (lt_irrefl 0) u.1⟩
  · rw [hopf_rate_null_iff (lossClock_density_pos _ _).ne' (lossClock_rate 0 _)]
    norm_num
  · simpa [waveCurrent] using (u.2 0).1
  have e := (hopf_rate_null_iff (u.2 (π/4)).1.ne' (lossClock_rate 1 _)).mp (u.2 (π/4)).2
  rw [show zitterPos 1 (π/4) 0 = π/4 from rfl, mul_one, show 2*(π/4) = π/2 by ring,
    cos_pi_div_two] at e
  norm_num at e

private theorem two_norms (u v : ℂ) :
    (‖u‖^2 + ‖v‖^2)^2 - (-2*(star u * v).re)^2 =
      ‖u - v‖ ^ 2 * ‖u + v‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

theorem lossWave_null_square (m : ℝ) (u v : ℂ) (x : Spacetime) :
    Q (waveCurrent (lossWave m u v x)) =
      (‖u - massTurn v m (x 0)‖ ^ 2 * ‖u + massTurn v m (x 0)‖ ^ 2) / lossDen x ^ 4 := by
  have b := lossDen_pos x
  have a := lossAxis_length x
  rw [Fin.sum_univ_three] at a
  simp only [Fin.reduceSucc] at a
  have e (i : Fin 3) : waveCurrent (lossWave m u v x) i.succ =
      -2 * (star u * massTurn v m (x 0)).re * lossAxis x i.succ * (lossDen x)⁻¹ ^ 3 := by
    rw [loss_current, massTurn, mul_assoc (star u) v]
  have p := e 0
  have q := e 1
  have r := e 2
  simp only [Fin.reduceSucc] at p q r
  rw [Q_apply, p, q, r, loss_density, ← two_norms, massTurn_norm]
  field_simp
  linear_combination -4 * (star u * massTurn v m (x 0)).re^2 * a

theorem lossWave_null_iff (m : ℝ) (u v : ℂ) (x : Spacetime) :
    Q (waveCurrent (lossWave m u v x)) = 0 ↔
      massTurn v m (x 0) = u ∨ massTurn v m (x 0) = -u := by
  rw [lossWave_null_square, div_eq_zero_iff, or_iff_left (pow_ne_zero _ (lossDen_pos _).ne'),
    mul_eq_zero, sq_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero,
    add_eq_zero_iff_neg_eq]
  exact or_congr eq_comm eq_comm

theorem lossWave_NullAt (m : ℝ) (u v : ℂ) (x : Spacetime) :
    NullAt (lossWave m u v) x ↔ u ≠ 0 ∧
      (massTurn v m (x 0) = u ∨ massTurn v m (x 0) = -u) := by
  rw [NullAt, lossWave_null_iff, loss_density]
  constructor
  · rintro ⟨a,h⟩
    have e := massTurn_norm v m (x 0)
    have b : ‖u‖ = ‖v‖ := by
      rcases h with w|w
      · rwa [w] at e
      rwa [w, norm_neg] at e
    refine ⟨fun d => ?_,h⟩
    rw [← b,d,norm_zero] at a
    norm_num at a
  rintro ⟨a,h⟩
  have b := norm_pos_iff.mpr a
  have c := lossDen_pos x
  exact ⟨by positivity,h⟩

end Zitter.SelfField
