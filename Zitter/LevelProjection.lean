/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LevelRing

/-!
# The projection of a horizontal circle

The polar angle advances in space and recedes in the chart.
The complex factor carries both the height and the starting
angle. Only its norm enters the roundness test.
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

/-- Initial chart coordinate for a positive radius. -/
def levelRatio (ρ h φ : ℝ) : ℂ :=
  (⟨(1-ρ^2-h^2)/(2*ρ),h/ρ⟩ : ℂ) * helixPhase (-φ) 1

theorem levelRatio_examples :
    levelRatio 1 0 0 = 0 ∧ levelRatio 1 1 0 = ⟨-1/2,1⟩ := by
  constructor <;> apply Complex.ext <;> norm_num [levelRatio,helixPhase]

theorem levelRing_U (ρ h ω φ t : ℝ) :
    hopfU (levelRing ρ h ω φ t) =
      ↑(2*ρ/(1+ρ^2+h^2) : ℝ) * (helixPhase ω t * helixPhase φ 1) := by
  rw [hopfU,levelRing_den,helixPhase,helixPhase,mul_one,← Complex.exp_add,
    ← add_mul,← Complex.ofReal_add]
  apply Complex.ext <;>
    simp only [Complex.re_ofReal_mul,Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im] <;>
    simp [levelRing] <;> ring

theorem levelRing_V (hr : 0 < ρ) (h ω φ t : ℝ) :
    hopfV (levelRing ρ h ω φ t) =
      ↑(2*ρ/(1+ρ^2+h^2) : ℝ) * (⟨(1-ρ^2-h^2)/(2*ρ),h/ρ⟩ : ℂ) := by
  have a : 0 < 1+ρ^2+h^2 := by positivity
  rw [hopfV,levelRing_den,show levelRing ρ h ω φ t 3 = h from rfl]
  apply Complex.ext <;> simp only [Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  · field_simp
    ring
  field_simp

theorem levelRing_projection (hr : 0 < ρ) (h ω φ t : ℝ) :
    levelRing ρ h ω φ t 0 = t ∧ hopfU (levelRing ρ h ω φ t) ≠ 0 ∧
    hopfRatio (levelRing ρ h ω φ t) = ringPoint (levelRatio ρ h φ) ω t := by
  have b : ((2*ρ/(1+ρ^2+h^2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  refine ⟨rfl,?_,?_⟩
  · rw [levelRing_U]
    exact mul_ne_zero b (mul_ne_zero (helixPhase_ne _ _) (helixPhase_ne _ _))
  rw [hopfRatio,levelRing_U,levelRing_V hr,mul_div_mul_left _ _ b,div_eq_mul_inv,
    mul_inv_rev,ringPoint,levelRatio,helixPhase_neg,helixPhase_neg,mul_assoc]

theorem levelRatio_zitter (hω : 0 < ω) : levelRatio (1/ω) 0 0 = ↑(ringRatio ω) := by
  have d := (levelRing_projection (by positivity : 0 < 1/ω) 0 ω 0 0).2.2
  rw [levelRing_zitter,(zitter_projection hω.ne' _).2.2, ringPoint_zero,ringPoint_zero] at d
  exact d.symm

end Zitter.SelfField
