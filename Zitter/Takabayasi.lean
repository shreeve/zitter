import Zitter.SpinGroup

/-!
# The Takabayasi angle beyond plane waves

For a massive plane wave the Takabayasi angle is `β = 0` (positive energy) or `β = π` (negative
energy), and nothing else (`planeWave_takabayasi_angle`). This file shows that the restriction is
a property of plane waves, not of the Dirac equation.

The free equation is linear (`DiracHestenes.add`, `DiracHestenes.smul`), so

  `ψ = R(2m x⁰/ħ) + s I R(−2m x⁰/ħ)`,

a positive-energy plus a negative-energy rest wave, is a solution (`mixedSign_solves`). Its
bilinear is `ψψ̃ = (1 − s²) + 2s cos(2m x⁰/ħ) I` (`mixedSign_mulRev`):

* **Every angle occurs** (`takabayasi_any`). At the origin `ψψ̃ = (1 + s I)²`, so with
  `s = tan(β/2)` the solution has Takabayasi angle `β` there, for any `β ∈ (−π, π)`.
* **The angle oscillates.** It changes with `x⁰` at the zitter frequency: the interference of the
  two energy signs.
* **Solutions pass through singular points** (`mixedSign_singular`). With `s = 1`,
  `ψψ̃ = 2 cos(2m x⁰/ħ) I`, which vanishes at `x⁰ = πħ/4m` while `ψ ≠ 0`. There the canonical form
  does not exist (`singular_no_canonical`), so it cannot hold globally for every solution.
-/

noncomputable section

namespace Zitter

open CliffordAlgebra Real

/-! ## Linearity -/

theorem HasPartial.add {ψ₁ ψ₂ : Spacetime → STA} {μ : Fin 4} {x : Spacetime} {D₁ D₂ : STA}
    (h₁ : HasPartial ψ₁ μ x D₁) (h₂ : HasPartial ψ₂ μ x D₂) :
    HasPartial (fun y => ψ₁ y + ψ₂ y) μ x (D₁ + D₂) := fun φ => by
  simp only [map_add]; exact (h₁ φ).add (h₂ φ)

theorem HasPartial.const_smul {ψ : Spacetime → STA} {μ : Fin 4} {x : Spacetime} {D : STA}
    (h : HasPartial ψ μ x D) (c : ℝ) : HasPartial (fun y => c • ψ y) μ x (c • D) := fun φ => by
  simpa only [map_smul, smul_eq_mul] using (h φ).const_mul c

/-- The free equation is linear: sums of solutions are solutions. -/
theorem DiracHestenes.add {m ħ : ℝ} {ψ₁ ψ₂ : Spacetime → STA} (h₁ : DiracHestenes m ħ ψ₁)
    (h₂ : DiracHestenes m ħ ψ₂) : DiracHestenes m ħ (fun x => ψ₁ x + ψ₂ x) := by
  refine ⟨fun x => add_mem (h₁.1 x) (h₂.1 x), fun x => ?_⟩
  obtain ⟨D₁, hD₁, e₁⟩ := h₁.2 x
  obtain ⟨D₂, hD₂, e₂⟩ := h₂.2 x
  refine ⟨fun μ => D₁ μ + D₂ μ, fun μ => (hD₁ μ).add (hD₂ μ), ?_⟩
  simp only [mul_add, Finset.sum_add_distrib, add_mul, smul_add, e₁, e₂]

/-- Real multiples of solutions are solutions. -/
theorem DiracHestenes.smul {m ħ : ℝ} {ψ : Spacetime → STA} (h : DiracHestenes m ħ ψ) (c : ℝ) :
    DiracHestenes m ħ (fun x => c • ψ x) := by
  refine ⟨fun x => Subalgebra.smul_mem _ (h.1 x) c, fun x => ?_⟩
  obtain ⟨D, hD, e⟩ := h.2 x
  refine ⟨fun μ => c • D μ, fun μ => (hD μ).const_smul c, ?_⟩
  simp only [mul_smul_comm, ← Finset.smul_sum, smul_mul_assoc, smul_comm ħ c, e]
  rw [smul_comm]

/-! ## A positive- plus negative-energy solution -/

/-- `ψ = R(2m x⁰/ħ) + s I R(−2m x⁰/ħ)`. -/
def mixedSign (m ħ s : ℝ) (x : Spacetime) : STA :=
  planeWave 1 (m • basis 0) ħ x + s • planeWave I ((-m) • basis 0) ħ x

theorem mixedSign_solves {m ħ : ℝ} (hħ : ħ ≠ 0) (s : ℝ) : DiracHestenes m ħ (mixedSign m ħ s) :=
  (restFrame_solution hħ).add
    ((planeWave_solves hħ I_mem_even (negativeEnergy_amplitude m).1).smul s)

theorem mixedSign_eq (m ħ s : ℝ) (x : Spacetime) :
    mixedSign m ħ s x = rotor (2 * m * x 0 / ħ) + s • (I * rotor (-(2 * m * x 0 / ħ))) := by
  have h1 : mdot (m • basis 0) x = m * x 0 := by simp [mdot, basis]
  have h2 : mdot ((-m) • basis 0) x = -m * x 0 := by simp [mdot, basis]
  simp only [mixedSign, planeWave, one_mul, h1, h2]
  rw [show 2 * (m * x 0) / ħ = 2 * m * x 0 / ħ by ring,
    show 2 * (-m * x 0) / ħ = -(2 * m * x 0 / ħ) by ring]

/-- `(R + s I R̃)(R + s I R̃)~ = (1 − s²) + 2s cos θ I`. -/
theorem mix_mulRev (θ s : ℝ) :
    (rotor θ + s • (I * rotor (-θ))) * reverse (rotor θ + s • (I * rotor (-θ))) =
      (1 - s ^ 2) • (1 : STA) + (2 * s * cos θ) • I := by
  have hc : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    have := cos_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at this
  have hp := sin_sq_add_cos_sq (θ / 2)
  rw [hc]
  simp only [rotor, I, B, map_add, map_smul, map_sub, reverse.map_mul, reverse_γ, reverse.map_one,
    neg_div, cos_neg, sin_neg, neg_smul, sub_neg_eq_add]
  sta_norm
  match_scalars <;>
    first | ring1 | linear_combination (1 - s ^ 2) * hp | linear_combination (-2 * s) * hp

/-- The bilinear of the mixed solution: `ψψ̃ = (1 − s²) + 2s cos(2m x⁰/ħ) I`. -/
theorem mixedSign_mulRev (m ħ s : ℝ) (x : Spacetime) :
    mixedSign m ħ s x * reverse (mixedSign m ħ s x) =
      (1 - s ^ 2) • (1 : STA) + (2 * s * cos (2 * m * x 0 / ħ)) • I := by
  rw [mixedSign_eq, mix_mulRev]

/-- **Every Takabayasi angle occurs.** For each `β ∈ (−π, π)` a free solution has
`ψψ̃ = ρ e^{Iβ}` at the origin, with `ρ = 1 + tan²(β/2) > 0`. -/
theorem takabayasi_any {m ħ : ℝ} (hħ : ħ ≠ 0) {β : ℝ} (hβ : -π < β ∧ β < π) :
    ∃ s : ℝ, DiracHestenes m ħ (mixedSign m ħ s) ∧
      mixedSign m ħ s 0 * reverse (mixedSign m ħ s 0) = (1 + s ^ 2) • expI β := by
  refine ⟨tan (β / 2), mixedSign_solves hħ _, ?_⟩
  have hc : 0 < cos (β / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hp := sin_sq_add_cos_sq (β / 2)
  have hcos : cos β = 2 * cos (β / 2) ^ 2 - 1 := by
    have := cos_two_mul (β / 2); rwa [show 2 * (β / 2) = β by ring] at this
  have hsin : sin β = 2 * sin (β / 2) * cos (β / 2) := by
    have := sin_two_mul (β / 2); rwa [show 2 * (β / 2) = β by ring] at this
  rw [mixedSign_mulRev, Pi.zero_apply, mul_zero, zero_div, cos_zero, mul_one, expI, smul_add,
    smul_smul, smul_smul, hcos, hsin, tan_eq_sin_div_cos]
  match_scalars
  · field_simp
    linear_combination (-(2 * cos (β / 2) ^ 2)) * hp
  · field_simp
    linear_combination (-sin (β / 2)) * hp

theorem mix_add_rev (θ : ℝ) :
    (rotor θ + (1 : ℝ) • (I * rotor (-θ))) + reverse (rotor θ + (1 : ℝ) • (I * rotor (-θ))) =
      (2 * cos (θ / 2)) • (1 : STA) + (2 * cos (θ / 2)) • I := by
  simp only [rotor, I, B, map_add, map_smul, map_sub, reverse.map_mul, reverse_γ, reverse.map_one,
    neg_div, cos_neg, sin_neg, neg_smul, sub_neg_eq_add]
  sta_norm
  module

/-- **A solution passes through a singular point.** With `s = 1`, the solution has `ψψ̃ = 2I`
at the origin (`ρ = 2`, `β = π/2`), and `ψψ̃ = 0` with `ψ ≠ 0` at `x⁰ = πħ/4m`: there it has no
canonical form. -/
theorem mixedSign_singular {m ħ : ℝ} (hm : m ≠ 0) (hħ : ħ ≠ 0) :
    mixedSign m ħ 1 0 * reverse (mixedSign m ħ 1 0) = (2 : ℝ) • expI (π / 2) ∧
      mixedSign m ħ 1 ((π * ħ / (4 * m)) • basis 0) *
          reverse (mixedSign m ħ 1 ((π * ħ / (4 * m)) • basis 0)) = 0 ∧
      mixedSign m ħ 1 ((π * ħ / (4 * m)) • basis 0) ≠ 0 := by
  have hθ : 2 * m * ((π * ħ / (4 * m)) • basis 0) 0 / ħ = π / 2 := by
    simp [basis]; field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [mixedSign_mulRev, expI, cos_pi_div_two, sin_pi_div_two]
    simp
  · rw [mixedSign_mulRev, hθ, cos_pi_div_two]
    simp
  · intro h0
    have := mix_add_rev (π / 2)
    rw [← hθ, ← mixedSign_eq, h0, map_zero, add_zero, hθ] at this
    have h2 := (scalar_pseudo_inj (a := 0) (b := 0) (a' := 2 * cos (π / 2 / 2))
      (b' := 2 * cos (π / 2 / 2)) (by rw [← this]; simp)).1
    rw [show π / 2 / 2 = π / 4 by ring, cos_pi_div_four] at h2
    have : 0 < Real.sqrt 2 := by positivity
    linarith

end Zitter
