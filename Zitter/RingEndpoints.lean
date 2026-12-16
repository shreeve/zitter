/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LevelSpectrum

/-!
# Endpoint radii and their reciprocal speeds

The torus includes every intermediate radius, with zero
height exactly at the two endpoints. The endpoint product
is one, so taking reciprocals exchanges their roles.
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

theorem ring_endpoints :
    0 < √2-1 ∧ (√2-1)*(√2+1) = 1 := by
  have h := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  exact ⟨by nlinarith [sqrt_nonneg 2],by nlinarith⟩

theorem torus_equator (ρ : ℝ) :
    (ρ-√2)^2 + (0:ℝ)^2 = 1 ↔ ρ = √2-1 ∨ ρ = √2+1 := by
  rw [zero_pow (by decide : 2 ≠ 0),add_zero,sq_eq_one_iff]
  constructor <;> rintro (a|a)
  · right;linarith
  · left;linarith
  · right;linarith
  · left;linarith

theorem torus_heights (ρ : ℝ) :
    (∃ h : ℝ, (ρ-√2)^2 + h^2 = 1) ↔ √2-1 ≤ ρ ∧ ρ ≤ √2+1 := by
  constructor
  · rintro ⟨h,e⟩
    have a : (ρ-√2)^2 ≤ 1 := by nlinarith [sq_nonneg h]
    constructor
    · nlinarith [sq_nonneg (ρ-√2+1)]
    nlinarith [sq_nonneg (ρ-√2-1)]
  rintro ⟨a,b⟩
  have d : 0 ≤ 1-(ρ-√2)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  exact ⟨√(1-(ρ-√2)^2),by rw [sq_sqrt d];ring⟩

theorem torus_reciprocal (hω : 0 < ω) :
    (√2-1 ≤ 1/ω ∧ 1/ω ≤ √2+1) ↔ √2-1 ≤ ω ∧ ω ≤ √2+1 := by
  obtain ⟨a,e⟩ := ring_endpoints
  have b : 0 < √2+1 := by positivity
  rw [le_div_iff₀ hω,div_le_iff₀ hω]
  calc
    _ ↔ (√2-1)*ω ≤ (√2-1)*(√2+1) ∧ (√2+1)*(√2-1) ≤ (√2+1)*ω := by
      rw [e,mul_comm (√2+1) (√2-1),e]
    _ ↔ _ := by rw [mul_le_mul_iff_right₀ a,mul_le_mul_iff_right₀ b,and_comm]

theorem ringRatio_unit_iff (hω : 0 < ω) :
    ‖(ringRatio ω : ℂ)‖ = 1 ↔ ω = √2-1 ∨ ω = √2+1 := by
  rw [← levelRatio_zitter hω,levelRatio_torus (by positivity),torus_equator,
    div_eq_iff hω.ne',div_eq_iff hω.ne']
  obtain ⟨a,e⟩ := ring_endpoints
  have b : 0 < √2+1 := by positivity
  constructor
  · rintro (d|d)
    · exact .inr (mul_left_cancel₀ a.ne' (d.symm.trans e.symm))
    exact .inl (mul_left_cancel₀ b.ne' (d.symm.trans (e.symm.trans (mul_comm _ _))))
  rintro (rfl|rfl)
  · exact .inr (e.symm.trans (mul_comm _ _))
  exact .inl e.symm

end Zitter.SelfField
