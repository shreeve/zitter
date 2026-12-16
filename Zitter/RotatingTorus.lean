/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LightSpeedMass

/-!
# A single normalized wave displays all levels of the torus

Fix the mass. At every admissible radius and height an
appropriate initial azimuth selects a rotating null path of
the same wave. Its linear speed depends on the radius. Only
the test for a light-speed label involves a mass interval.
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

theorem rotated_zero_locus (m : ℝ) (w : Spacetime) :
    NullAt (rotatedPair m 0) w ↔
      hopfRatio w = ringPoint 1 (2*m) (w 0) ∨ hopfRatio w = -ringPoint 1 (2*m) (w 0) := by
  have e := diagonal_NullAt_iff (u := 1) (ε := 1) (z := 1)
    one_ne_zero one_ne_zero (.inl rfl) m w
  simpa [rotatedPair] using e

theorem levelRatio_phase (ρ h φ : ℝ) :
    levelRatio ρ h φ = levelRatio ρ h 0 * (helixPhase φ 1)⁻¹ := by
  rw [levelRatio,levelRatio,helixPhase_neg]
  simp [helixPhase]

theorem rotated_zero_torus (hr : 0 < ρ) (m h : ℝ) :
    (∃ φ : ℝ, ∀ r, NullAt (rotatedPair m 0) (levelRing ρ h (2*m) φ r)) ↔
    (ρ-√2)^2 + h^2 = 1 := by
  constructor
  · rintro ⟨φ,p⟩
    have e := (rotated_zero_locus m _).mp (p 0)
    obtain ⟨b,_,k⟩ := levelRing_projection hr h (2*m) φ 0
    rw [k,b,ringPoint_zero,ringPoint_zero] at e
    rw [← levelRatio_torus hr h φ]
    rcases e with a|a <;> simp [a]
  intro e
  let z := levelRatio ρ h 0
  have a : ‖z‖ = 1 := (levelRatio_torus hr h 0).mpr e
  have p : helixPhase z.arg 1 = z := by
    have q := Complex.norm_mul_exp_arg_mul_I z
    rw [a,Complex.ofReal_one,one_mul] at q
    rwa [helixPhase,mul_one]
  have u : levelRatio ρ h z.arg = 1 := by
    rw [levelRatio_phase,p]
    exact mul_inv_cancel₀ (norm_ne_zero_iff.mp (a.trans_ne one_ne_zero))
  refine ⟨z.arg,fun r => (rotated_zero_locus _ _).mpr (.inl ?_)⟩
  obtain ⟨b,_,k⟩ := levelRing_projection hr h (2*m) z.arg r
  rw [b,k,u]

theorem rotated_zero_interval (hm : 0 < m) :
    (∃ h φ : ℝ, ∀ r, NullAt (rotatedPair m 0) (levelRing (1/(2*m)) h (2*m) φ r)) ↔
      (√2-1)/2 ≤ m ∧ m ≤ (√2+1)/2 := by
  have a : 0 < 2*m := by positivity
  have b : 0 < 1/(2*m) := by positivity
  simp only [rotated_zero_torus b,torus_heights,torus_reciprocal a]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm m 2]

end Zitter.SelfField
