/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.STA

/-!
# The spin-plane rotor

The bivector `B = γ₂γ₁` is Hestenes' `iσ₃` (since `Iγ₃γ₀ = γ₂γ₁`). It squares to `−1`, and
`R(θ) = exp(−Bθ/2) = cos(θ/2) − B sin(θ/2)` rotates the frame through angle `θ` in the
`γ₁γ₂` plane, leaving `γ₀` and `γ₃` fixed.
-/

noncomputable section

namespace Zitter

open CliffordAlgebra Real

/-- The unit spin-plane bivector `B = γ₂γ₁ = iσ₃`. -/
def B : STA := γ 2 * γ 1

theorem B_eq_Iσ3 : B = I * (γ 3 * γ 0) := by
  simp only [B, I]; sta_norm

theorem B_mul_B : B * B = -1 := by
  simp only [B]; sta_norm

/-- The rotor `R(θ) = cos(θ/2) − B sin(θ/2)`. -/
def rotor (θ : ℝ) : STA := cos (θ / 2) • 1 - sin (θ / 2) • B

theorem reverse_B : reverse B = -B := by
  simp only [B, reverse.map_mul, reverse_γ]; sta_norm

theorem reverse_rotor (θ : ℝ) : reverse (rotor θ) = cos (θ / 2) • 1 + sin (θ / 2) • B := by
  simp [rotor, reverse_B, sub_eq_add_neg]

/-- Rotors are normalised: `R R̃ = 1`. -/
theorem rotor_mul_reverse (θ : ℝ) : rotor θ * reverse (rotor θ) = 1 := by
  rw [reverse_rotor]
  simp only [rotor, B]
  sta_norm
  match_scalars <;> nlinarith [sin_sq_add_cos_sq (θ / 2)]

theorem reverse_mul_rotor (θ : ℝ) : reverse (rotor θ) * rotor θ = 1 := by
  rw [reverse_rotor]
  simp only [rotor, B]
  sta_norm
  match_scalars <;> nlinarith [sin_sq_add_cos_sq (θ / 2)]

/-- Double-angle bookkeeping used by the frame-rotation theorems. -/
private theorem half_angle (θ : ℝ) :
    cos θ = cos (θ / 2) * cos (θ / 2) - sin (θ / 2) * sin (θ / 2) ∧
      sin θ = 2 * (sin (θ / 2) * cos (θ / 2)) := by
  have h : θ = 2 * (θ / 2) := by ring
  constructor
  · conv_lhs => rw [h, cos_two_mul]
    nlinarith [sin_sq_add_cos_sq (θ / 2)]
  · conv_lhs => rw [h, sin_two_mul]
    ring

/-! ## The rotor rotates the frame in the spin plane -/

theorem rotor_γ0 (θ : ℝ) : rotor θ * γ 0 * reverse (rotor θ) = γ 0 := by
  rw [reverse_rotor]; simp only [rotor, B]; sta_norm
  match_scalars <;> nlinarith [sin_sq_add_cos_sq (θ / 2)]

theorem rotor_γ1 (θ : ℝ) :
    rotor θ * γ 1 * reverse (rotor θ) = cos θ • γ 1 + sin θ • γ 2 := by
  obtain ⟨hc, hs⟩ := half_angle θ
  rw [reverse_rotor, hc, hs]; simp only [rotor, B]; sta_norm
  match_scalars <;> ring

theorem rotor_γ2 (θ : ℝ) :
    rotor θ * γ 2 * reverse (rotor θ) = cos θ • γ 2 - sin θ • γ 1 := by
  obtain ⟨hc, hs⟩ := half_angle θ
  rw [reverse_rotor, hc, hs]; simp only [rotor, B]; sta_norm
  match_scalars <;> ring

theorem rotor_γ3 (θ : ℝ) : rotor θ * γ 3 * reverse (rotor θ) = γ 3 := by
  rw [reverse_rotor]; simp only [rotor, B]; sta_norm
  match_scalars <;> nlinarith [sin_sq_add_cos_sq (θ / 2)]

/-- The spin plane itself is invariant under its own rotation. -/
theorem rotor_B (θ : ℝ) : rotor θ * B * reverse (rotor θ) = B := by
  rw [reverse_rotor]; simp only [rotor, B]; sta_norm
  match_scalars <;> nlinarith [sin_sq_add_cos_sq (θ / 2)]

end Zitter
