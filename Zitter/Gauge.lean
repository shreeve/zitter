/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Field

/-!
# Gauge: the helix is fixed, the charge's phase is not

The free Dirac–Hestenes equation is invariant under a constant gauge rotation
`ψ ↦ ψ R(φ)` (`diracHestenes_gauge`). The observables Dirac's theory reads from `ψ` — the current
direction `ψγ₀ψ̃`, the spin axis `ψγ₃ψ̃` and the spin bivector `ψ iσ₃ ψ̃` — do not change
(`gauge_γ0`, `gauge_γ3`, `gauge_B`). But `ψγ₁ψ̃` and `ψγ₂ψ̃` turn through `φ` (`gauge_γ1`,
`gauge_γ2`), so P1's charge velocity `e₀ + e₂` is not gauge invariant: for `φ = π` it becomes
`e₀ − e₂` (`gauge_pi_velocity`).

This does not make the trajectory arbitrary. On the zitter rotor a gauge rotation is a shift of
proper time, `R(ωτ)R(φ) = R(ω(τ + φ/ω))` (`gauge_is_phase_shift`): the charge sits on the same
circle around the same centre, `φ` further round (`gauge_radial`). The helix's axis, radius,
plane and frequency are gauge invariant; only the charge's phase on it is not. Reading a definite
instantaneous position off Dirac's observables therefore needs a gauge choice — part of what P1
adds.

This answers finding 2 of the first external review.
-/

noncomputable section

namespace Zitter

open CliffordAlgebra Real

/-! ## Rotor algebra -/

theorem rotor_add (a b : ℝ) : rotor a * rotor b = rotor (a + b) := by
  simp only [rotor, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, B_mul_B,
    smul_neg]
  rw [add_div, cos_add, sin_add]
  match_scalars <;> ring

theorem rotor_comm_γ3 (θ : ℝ) : rotor θ * γ 3 = γ 3 * rotor θ := by
  simp only [rotor, B]; sta_norm

/-! ## The equation is gauge invariant -/

theorem diracHestenes_gauge_imp {m ħ : ℝ} {ψ : Spacetime → STA} (φ : ℝ)
    (h : DiracHestenes m ħ ψ) : DiracHestenes m ħ (fun x => ψ x * rotor φ) := by
  refine ⟨fun x => mul_mem (h.1 x) (rotor_mem_even φ), fun x => ?_⟩
  obtain ⟨D, hD, heq⟩ := h.2 x
  refine ⟨fun μ => D μ * rotor φ, fun μ f => ?_, ?_⟩
  · simpa using hD μ (f ∘ₗ LinearMap.mulRight ℝ (rotor φ))
  · have hsum : ∑ μ, γup μ * (D μ * rotor φ) = (∑ μ, γup μ * D μ) * rotor φ := by
      rw [Finset.sum_mul]; simp only [mul_assoc]
    rw [hsum, mul_assoc, ← rotor_comm_B, ← mul_assoc, ← smul_mul_assoc, heq, smul_mul_assoc,
      mul_assoc, ← rotor_comm_γ0, ← mul_assoc]

/-- **Gauge invariance.** `ψ R(φ)` solves the free Dirac–Hestenes equation exactly when `ψ`
does. -/
theorem diracHestenes_gauge {m ħ : ℝ} (ψ : Spacetime → STA) (φ : ℝ) :
    DiracHestenes m ħ (fun x => ψ x * rotor φ) ↔ DiracHestenes m ħ ψ := by
  refine ⟨fun h => ?_, diracHestenes_gauge_imp φ⟩
  have := diracHestenes_gauge_imp (-φ) h
  simpa [mul_assoc, rotor_add, rotor_zero] using this

/-! ## What changes and what does not -/

theorem gauge_conj (w : STA) (φ : ℝ) {a : STA} (ha : rotor φ * a = a * rotor φ) :
    w * rotor φ * a * reverse (w * rotor φ) = w * a * reverse w := by
  rw [reverse.map_mul, mul_assoc w, ha]
  simp only [mul_assoc]
  rw [← mul_assoc (rotor φ) (reverse (rotor φ)), rotor_mul_reverse, one_mul]

/-- The Dirac current direction `ψγ₀ψ̃` is gauge invariant. -/
theorem gauge_γ0 (w : STA) (φ : ℝ) :
    w * rotor φ * γ 0 * reverse (w * rotor φ) = w * γ 0 * reverse w :=
  gauge_conj w φ (rotor_comm_γ0 φ)

/-- The spin axis `ψγ₃ψ̃` is gauge invariant. -/
theorem gauge_γ3 (w : STA) (φ : ℝ) :
    w * rotor φ * γ 3 * reverse (w * rotor φ) = w * γ 3 * reverse w :=
  gauge_conj w φ (rotor_comm_γ3 φ)

/-- The spin bivector `ψ iσ₃ ψ̃` is gauge invariant. -/
theorem gauge_B (w : STA) (φ : ℝ) :
    w * rotor φ * B * reverse (w * rotor φ) = w * B * reverse w :=
  gauge_conj w φ (rotor_comm_B φ).symm

theorem gauge_turn (w : STA) (φ : ℝ) (a : STA) :
    w * rotor φ * a * reverse (w * rotor φ) =
      w * (rotor φ * a * reverse (rotor φ)) * reverse w := by
  rw [reverse.map_mul]; simp only [mul_assoc]

/-- `ψγ₁ψ̃` turns through `φ`… -/
theorem gauge_γ1 (w : STA) (φ : ℝ) :
    w * rotor φ * γ 1 * reverse (w * rotor φ) = w * (cos φ • γ 1 + sin φ • γ 2) * reverse w := by
  rw [gauge_turn, rotor_γ1]

/-- …and so does `ψγ₂ψ̃`. -/
theorem gauge_γ2 (w : STA) (φ : ℝ) :
    w * rotor φ * γ 2 * reverse (w * rotor φ) = w * (cos φ • γ 2 - sin φ • γ 1) * reverse w := by
  rw [gauge_turn, rotor_γ2]

/-- With `φ = π`, P1's velocity `e₀ + e₂` becomes `e₀ − e₂`, while the current and spin stay. -/
theorem gauge_pi_velocity (w : STA) :
    w * rotor π * (γ 0 + γ 2) * reverse (w * rotor π) = w * (γ 0 - γ 2) * reverse w := by
  rw [gauge_turn, mul_add, add_mul, rotor_γ0, rotor_γ2, cos_pi, sin_pi]
  simp [sub_eq_add_neg]

/-! ## A gauge rotation is a phase shift on the helix -/

/-- On the zitter rotor, gauge rotation by `φ` is a shift of proper time by `φ/ω`. -/
theorem gauge_is_phase_shift (S : STA) {ω : ℝ} (hω : ω ≠ 0) (φ τ : ℝ) (μ : Fin 4) :
    S * rotor (ω * τ) * rotor φ * γ μ * reverse (S * rotor (ω * τ) * rotor φ) =
      S * frame ω (τ + φ / ω) μ * reverse S := by
  have : rotor (ω * τ) * rotor φ = rotor (ω * (τ + φ / ω)) := by
    rw [rotor_add]; congr 1; field_simp
  rw [mul_assoc S, this, ← movingFrame]

/-- In the rest frame the gauged charge sits at `radial ω (τ + φ/ω)`: on the same circle of
radius `1/ω` about the same centre (`Q_radial`, `radial_time`), `φ` further round. -/
theorem gauge_radial {ω : ℝ} (hω : ω ≠ 0) (φ τ : ℝ) :
    ω⁻¹ • (rotor (ω * τ) * rotor φ * γ 1 * reverse (rotor (ω * τ) * rotor φ)) =
      vec (radial ω (τ + φ / ω)) := by
  have h := gauge_is_phase_shift 1 hω φ τ 1
  simp only [one_mul, reverse.map_one, mul_one] at h
  rw [h, vec_radial]

end Zitter
