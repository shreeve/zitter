/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LabelClock

/-!
# A common trajectory for every admissible cycle count

A horizontal circle above the equatorial plane has a
nonzero rotating label and a prescribed first return.
Its radius fixes its speed independently. Dilation yields
one and the same path for every admissible mass.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

variable {r m V ω T ρ s q g : ℝ} {k n : ℕ} {γ : ℝ → Spacetime}
variable {z : ℂ}

theorem ringPoint_first (hz : z ≠ 0) (hω : 0 < ω) (s : ℝ) :
    IsLeast {u : ℝ | 0 < u ∧ ringPoint z ω (s + u) = ringPoint z ω s} (2*π/ω) := by
  refine ⟨⟨by positivity,ringPoint_period z hω.ne' s⟩,fun t h => ?_⟩
  have p := h.1
  have e := h.2
  rw [ringPoint,ringPoint,helixPhase_add,← mul_assoc] at e
  have y := (mul_eq_left₀ (mul_ne_zero hz (helixPhase_ne _ _))).mp e
  rw [helixPhase_neg,inv_eq_one] at y
  have w : helixPhase ω (2*π/(2*π/t)) = 1 := by
    rw [div_div_cancel₀ (by positivity : 2*π ≠ 0)]
    exact y
  obtain ⟨i,hi,b⟩ := phase_integer (m := ω/2) (ω := 2*π/t) (by positivity)
    (by positivity) (by rw [mul_div_cancel₀ _ two_ne_zero];exact w)
  rw [mul_div_cancel₀ _ two_ne_zero] at b
  have f : 2*π/t ≤ ω := b.symm ▸
    le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ i by exact_mod_cast hi)
  rwa [div_le_iff₀ hω,mul_comm t,← div_le_iff₀ p]

theorem scaled_circle_label (hr : 0 < r) (hρ : 0 < ρ) (ω s : ℝ) :
    let γ := fun t => r⁻¹ • levelRing ρ 1 (ω / r) 0 (r * t)
    hopfLabel (r • γ s) = some (ringPoint (levelRatio ρ 1 0) ω s) := by
  intro γ
  obtain ⟨_,u,b⟩ := levelRing_projection hρ 1 (ω/r) 0 (r*s)
  unfold γ
  rw [smul_inv_smul₀ hr.ne',hopfLabel,ite_eq_right u,b]
  simp only [ringPoint,helixPhase]
  rw [show -(ω/r) * (r*s) = -ω*s by field_simp]

theorem scaled_circle_first (hr : 0 < r) (hρ : 0 < ρ) (hω : 0 < ω) (s : ℝ) :
    let γ := fun t => r⁻¹ • levelRing ρ 1 (ω / r) 0 (r * t)
    IsLeast {u : ℝ | 0 < u ∧ hopfLabel (r • γ (s + u)) = hopfLabel (r • γ s)} (2*π/ω) := by
  intro γ
  have n : levelRatio ρ 1 0 ≠ 0 := by simp [levelRatio_zero hρ]
  have e (t) : hopfLabel (r • γ t) = some (ringPoint (levelRatio ρ 1 0) ω t) :=
    scaled_circle_label hr hρ ω t
  simp only [e,Option.some.injEq]
  exact ringPoint_first n hω s

end Zitter.SelfField
