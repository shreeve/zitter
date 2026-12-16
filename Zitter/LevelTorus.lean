/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LevelProjection

/-!
# The torus swept out by a unit chart circle

Round density fixes a unit circle in the Hopf base. The
preimage is a torus of major radius √2 and minor radius 1.
It is a union over phases. At one instant a given diagonal
wave picks out only two fibres on the torus.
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

variable {ρ h φ : ℝ}

theorem levelRatio_square (hr : 0 < ρ) (h φ : ℝ) :
    ‖levelRatio ρ h φ‖^2 + 1 = ((1 + ρ^2 + h^2)/(2*ρ))^2 := by
  rw [levelRatio,norm_mul,helixPhase_norm,mul_one,← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply]
  field_simp
  ring

theorem levelRatio_zero (hr : 0 < ρ) (h φ : ℝ) :
    levelRatio ρ h φ = 0 ↔ ρ = 1 ∧ h = 0 := by
  rw [levelRatio,mul_eq_zero,or_iff_left (helixPhase_ne _ _),Complex.ext_iff]
  simp only [Complex.zero_re,Complex.zero_im,div_eq_zero_iff,or_iff_left hr.ne',
    or_iff_left (by positivity : 2*ρ ≠ 0)]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨by nlinarith,rfl⟩
  rintro ⟨rfl,rfl⟩
  norm_num

theorem levelRatio_unit (hr : 0 < ρ) (h φ : ℝ) :
    ‖levelRatio ρ h φ‖ = 1 ↔ 1 + ρ^2 + h^2 = √2 * (2*ρ) := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,one_pow,← add_left_inj (1:ℝ),
    levelRatio_square hr,show (1:ℝ)+1 = (√2)^2 by norm_num [sq_sqrt]]
  have a : 0 ≤ (1+ρ^2+h^2)/(2*ρ) := by positivity
  rw [sq_eq_sq₀ a (sqrt_nonneg 2),
    div_eq_iff (by positivity)]

theorem levelRatio_torus (hr : 0 < ρ) (h φ : ℝ) :
    ‖levelRatio ρ h φ‖ = 1 ↔ (ρ - √2)^2 + h^2 = 1 := by
  rw [levelRatio_unit hr]
  constructor <;> intro e <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end Zitter.SelfField
