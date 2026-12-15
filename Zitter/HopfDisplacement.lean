/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfChord

/-!
# Displacement from the midpoint velocity

The exact chord formula uses just the elapsed time, the curvature
at the starting point, the mass and the signed speed halfway
through the interval. Nonzero mass gives a uniform diameter bound.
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

variable {σ γ : ℝ → Spacetime} {s : ℝ}

theorem massArc_midpoint (hm : m ≠ 0) (z : ℂ) (s r : ℝ) :
    massArc z m (s+r) - massArc z m s =
      (massTurn z m (s+r/2)).re * sin (m*r) / m := by
  have a := massTurn_add z m (s+r/2) (r/2)
  have b := massTurn_add z m (s+r/2) (-(r/2))
  rw [show s+r/2+r/2 = s+r by ring, show 2*m*(r/2) = m*r by ring] at a
  rw [add_neg_cancel_right, show 2*m*(-(r/2)) = -(m*r) by ring] at b
  rw [massArc, massArc, ite_eq_right hm, ite_eq_right hm, a, b,
    Complex.mul_im, Complex.mul_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, cos_neg, sin_neg]
  field_simp
  ring

theorem massArc_distance (hm : 0 < m) (hz : ‖z‖ ≤ 1) (s r : ℝ) :
    |massArc z m (s+r) - massArc z m s| ≤ |sin (m*r)| / m := by
  rw [massArc_midpoint hm.ne', abs_div, abs_of_pos hm, abs_mul]
  have h := (Complex.abs_re_le_norm (massTurn z m (s+r/2))).trans
    ((massTurn_norm _ _ _).le.trans hz)
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) h) hm.le

theorem hopf_current_chord (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (path : ∀ r, CurrentStep ψ γ r)
    (s r : ℝ) :
    let w := γ (s + r/2)
    spatialSeparation (γ s) (γ (s+r)) = hopfChord (γ s) (hopfSpeed (ψ w) w * sin (m*r) / m) := by
  obtain ⟨σ,z,e,d,_,_,b,h⟩ := hopf_current_at eq hψ zero charge path s
  dsimp only
  rw [hopf_rate_reading (path _).2.1.ne' (h _)]
  have a : γ (s+r) = σ (massArc z m (s+r) - massArc z m s) + (s+r-s) • basis 0 := by
    rw [b, hopfRun]
  rw [a, spatialSeparation_time, ← e, hopfArc_chord d, massArc_midpoint hm]

theorem hopf_current_displacement (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (path : ∀ r, CurrentStep ψ γ r)
    (s r : ℝ) :
    spatialSeparation (γ s) (γ (s+r)) ≤ |sin (m*r)| / m ∧
    |sin (m*r)| / m ≤ 1/m := by
  obtain ⟨σ,z,e,d,_,hz,b,_⟩ := hopf_current_at eq hψ zero charge path s
  refine ⟨?_,div_le_div_of_nonneg_right (abs_sin_le_one _) hm.le⟩
  have a : γ (s+r) = σ (massArc z m (s+r) - massArc z m s) + (s+r-s) • basis 0 := by
    rw [b, hopfRun]
  rw [a, spatialSeparation_time, ← e, hopfArc_chord d]
  exact (hopfChord_le _ _).trans (massArc_distance hm hz s r)

theorem hopf_displacement_strict (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (path : ∀ r, CurrentStep ψ γ r)
    (s r : ℝ) (off : hopfU (γ s) ≠ 0) :
    spatialSeparation (γ s) (γ (s+r)) < 1/m := by
  obtain ⟨σ,z,e,d,_,hz,b,_⟩ := hopf_current_at eq hψ zero charge path s
  have a : γ (s+r) = σ (massArc z m (s+r) - massArc z m s) + (s+r-s) • basis 0 := by
    rw [b, hopfRun]
  rw [a, spatialSeparation_time, ← e, hopfArc_chord d, e]
  by_cases h : massArc z m (s+r) - massArc z m s = 0
  · simp only [h, hopfChord, ite_eq_right off, mul_zero, zero_div, sin_zero, abs_zero]
    positivity
  exact (hopfChord_strict off h).trans_le
    ((massArc_distance hm hz s r).trans (div_le_div_of_nonneg_right (abs_sin_le_one _) hm.le))

end Zitter.SelfField
