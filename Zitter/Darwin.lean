/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Resonance

/-!
# The point-charge dilemma: `g = 1` and a third of the Darwin term

P1 puts a point charge on a circle of radius `ħ/2m` (`moving_zitter_radius`). Where do external
fields act on it?

**At the charge.** Then the charge's own position enters every coupling, and two numbers come out
wrong:

* **The moment.** A point charge whose orbit carries the spin as `m r ∧ ṙ` has the classical
  moment `(e/2m)` times its angular momentum, whatever the orbit (`orbital_moment`): `g = 1`, not
  Dirac's `g = 2` (`no_orbit_gives_g2`, `comoving_charge_g1`).
* **The Darwin term.** A potential `V` felt at a point that runs round a circle of radius `r` is,
  averaged over a turn, `V + (r²/4)(∂ᵤ² + ∂ᵥ²)V` to second order, `u, v` spanning the circle's
  plane. The Taylor expansion to second order is standard and not formalized: the theorems
  compute the exact average of its quadratic term `½ ρᵀHρ`, the linear term averaging to zero
  (`ring_smear`). Where the curvature of `V` is the same in every direction, as the
  S-state expectation of `∂ᵢ∂ⱼV` is in a central potential, that is `V + (r²/6)∇²V`
  (`ring_smear_isotropic`). At `r = ħ/2m` the coefficient is `ħ²/24m²`, one third of Dirac's
  Darwin coefficient `ħ²/8m²` (`ring_darwin_third`).

Dirac's coefficient is an input here, not derived: it is the standard term of the
Foldy–Wouthuysen expansion of the Dirac Hamiltonian. So is its size in hydrogen: for S states the
Darwin shift is `mα⁴/2n³`, about `21.9 GHz` upward for `2S`. A third of it would leave `2S`
about `14.6 GHz` lower, some fourteen times the measured Lamb shift (`1.06 GHz`); and `g = 1`
would also remove the spin–orbit fine structure, which scales as `g − 1`. These numbers are
standard values quoted for scale, not theorems.

**At the centroid.** P4 drives the rotor with the field along the mean flow, not at the charge
(`semiclassical_P4`, from the Dirac equation along the current). Then the zitter phase drops out
of the dynamics (`zitter_phase_decouples`): the charge's position on the circle does not
enter the dynamics, and P1 adds nothing that the field can test. The Darwin term, of order
`ħ²`, lies beyond P4, so on neither horn does the ring account for it.

`point_charge_dilemma` states the first horn and `zitter_phase_decouples` the second.
-/

noncomputable section

namespace Zitter

open Real intervalIntegral

/-- The average of `sin θ cos θ` over a turn is zero. -/
theorem integral_sin_mul_cos_turn : ∫ θ in (0 : ℝ)..2 * π, sin θ * cos θ = 0 := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun x => sin x ^ 2 / 2) (sin x * cos x) x := by
    intro x _
    have := (hasDerivAt_sin x).pow 2
    convert this.div_const 2 using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt h (by apply Continuous.intervalIntegrable; fun_prop)]
  simp

/-- **The average of a quadratic form over a turn.** The mean of
`a cos²θ + 2b sin θ cos θ + c sin²θ` over `θ ∈ [0, 2π]` is `(a + c)/2`. -/
theorem turn_average (a b c : ℝ) :
    (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π,
      (a * cos θ ^ 2 + 2 * b * (sin θ * cos θ) + c * sin θ ^ 2) = (a + c) / 2 := by
  have i1 : IntervalIntegrable (fun θ => a * cos θ ^ 2) MeasureTheory.volume 0 (2 * π) := by
    apply Continuous.intervalIntegrable; fun_prop
  have i2 : IntervalIntegrable (fun θ => 2 * b * (sin θ * cos θ)) MeasureTheory.volume 0
      (2 * π) := by
    apply Continuous.intervalIntegrable; fun_prop
  have i3 : IntervalIntegrable (fun θ => c * sin θ ^ 2) MeasureTheory.volume 0 (2 * π) := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [integral_add (i1.add i2) i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_cos_sq, integral_sin_sq, integral_sin_mul_cos_turn]
  have hπ : π ≠ 0 := pi_ne_zero
  simp
  field_simp

/-- The point at angle `θ` on the circle of radius `r` spanned by `u` and `v`. -/
def ringPoint (r : ℝ) (u v : Space) (θ : ℝ) : Space := (r * cos θ) • u + (r * sin θ) • v

/-- **Smearing a potential over the ring.** To second order, a potential with Hessian `H` felt at
the moving point `x + ρ(θ)` exceeds `V(x)`, on average over a turn, by the mean of `½ ρᵀ H ρ`
(the first-order term averages to zero). For symmetric `H` that is `(r²/4)(uᵀHu + vᵀHv)`; it
holds for any `u, v`, and for orthonormal ones `ρ` runs round a circle of radius `r`. -/
theorem ring_smear (r : ℝ) (u v : Space) (H : Matrix (Fin 3) (Fin 3) ℝ) (hH : H.IsSymm) :
    (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π,
      (1 / 2) * (ringPoint r u v θ ⬝ᵥ H.mulVec (ringPoint r u v θ)) =
        r ^ 2 / 4 * (u ⬝ᵥ H.mulVec u + v ⬝ᵥ H.mulVec v) := by
  have hsym : v ⬝ᵥ H.mulVec u = u ⬝ᵥ H.mulVec v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH.eq, dotProduct_comm]
  have hpt : ∀ θ, (1 / 2) * (ringPoint r u v θ ⬝ᵥ H.mulVec (ringPoint r u v θ)) =
      (r ^ 2 / 2 * (u ⬝ᵥ H.mulVec u)) * cos θ ^ 2 +
        2 * (r ^ 2 / 2 * (u ⬝ᵥ H.mulVec v)) * (sin θ * cos θ) +
        (r ^ 2 / 2 * (v ⬝ᵥ H.mulVec v)) * sin θ ^ 2 := by
    intro θ
    simp only [ringPoint, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym]
    ring
  simp only [hpt]
  rw [turn_average]
  ring

/-- **In an isotropic curvature the ring smears `V` by `(r²/6)∇²V`.** If `H = λ I` (as the
S-state expectation of `∂ᵢ∂ⱼV` is, by spherical symmetry) and `u, v` are unit vectors, the mean of
`½ ρᵀHρ` over a turn is `(r²/6) tr H = (r²/6)∇²V`. Orthogonality of `u, v` is not needed. -/
theorem ring_smear_isotropic (r l : ℝ) (u v : Space) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π,
      (1 / 2) * (ringPoint r u v θ ⬝ᵥ (l • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec
        (ringPoint r u v θ)) =
        r ^ 2 / 6 * Matrix.trace (l • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  rw [ring_smear r u v _ (by simp [Matrix.IsSymm, Matrix.transpose_smul])]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hu, hv,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  ring

/-- Dirac's Darwin coefficient `ħ²/8m²` (units `c = 1`): the Foldy–Wouthuysen expansion of the
Dirac Hamiltonian contains `(ħ²/8m²)∇²V`. An input from standard theory, not derived here. -/
def diracDarwin (ħ m : ℝ) : ℝ := ħ ^ 2 / (8 * m ^ 2)

/-- **A ring of radius `ħ/2m` gives a third of Dirac's Darwin term.** The smearing coefficient
`r²/6` at the zitter radius is `ħ²/24m²`, one third of `ħ²/8m²`, and differs from it whenever
`ħ ≠ 0` and `m ≠ 0`. -/
theorem ring_darwin_third {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) :
    (ħ / (2 * m)) ^ 2 / 6 = diracDarwin ħ m / 3 ∧ (ħ / (2 * m)) ^ 2 / 6 ≠ diracDarwin ħ m := by
  have hpos : 0 < diracDarwin ħ m := by unfold diracDarwin; positivity
  have h : (ħ / (2 * m)) ^ 2 / 6 = diracDarwin ħ m / 3 := by
    unfold diracDarwin; field_simp; ring
  exact ⟨h, by rw [h]; intro h'; linarith⟩

/-- **Under P4 the zitter phase drops out.** `R = R₀ · rotor(ωτ)` solves P4 exactly when `R₀`
obeys `Ṙ₀ = (e/2m) F R₀`, an equation with no `ω` in it. So the zitter rotation never couples to
the field under P4: P4 predicts no resonance at a zitter frequency, and the charge's place on the
circle does not enter the dynamics. -/
theorem zitter_phase_decouples {e m ω : ℝ} {F R₀ : ℝ → STA} :
    ZitterInField e m ω F (fun t => R₀ t * rotor (ω * t)) ↔
      ∀ τ, HasDerivAt R₀ ((e / (2 * m)) • (F τ * R₀ τ)) τ := by
  constructor
  · intro h τ
    have hR₀ : R₀ = fun t => (R₀ t * rotor (ω * t)) * rotor (-ω * t) := by
      funext t; rw [mul_assoc, rotor_add, show ω * t + -ω * t = 0 by ring, rotor_zero, mul_one]
    have hd := HasDerivAt.sta_mul (h τ) (hasDerivAt_rotor_lin (-ω) τ)
    rw [← hR₀] at hd
    convert hd using 1
    have key : ∀ X : STA, rotor (ω * τ) * (rotor (-ω * τ) * X) = X := by
      intro X
      rw [← mul_assoc, rotor_add, show ω * τ + -ω * τ = 0 by ring, rotor_zero, one_mul]
    have key2 : rotor (ω * τ) * rotor (-ω * τ) = 1 := by
      rw [rotor_add, show ω * τ + -ω * τ = 0 by ring, rotor_zero]
    simp only [sub_mul, smul_mul_assoc, mul_smul_comm, neg_div, neg_neg, mul_assoc, rotor_comm_B,
      key, key2, mul_one]
    abel
  · intro h τ
    have hd := HasDerivAt.sta_mul (h τ) (hasDerivAt_rotor_lin ω τ)
    convert hd using 1
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
    module

/-- **The point-charge dilemma, first horn.** If fields act at P1's charge, on a circle of radius
`ħ/2m` (`moving_zitter_radius`), then (1) every orbit has the classical moment `(e/2m)` times its
angular momentum `m r ∧ ṙ` (`g = 1`), so (2) no orbit carrying a spin `S ≠ 0` has Dirac's moment
`(e/m) S`; and (3) in an isotropic curvature the ring smears the potential by `ħ²/24m²` times
`∇²V`, a third of Dirac's Darwin coefficient, (4) never equal to it. Dirac's equation gives
`g = 2` and the full Darwin term, which hydrogen confirms up to the Lamb shift. -/
theorem point_charge_dilemma {ħ m e : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) :
    (∀ r v : STA, (e / 2) • wedge r v = (e / (2 * m)) • (m • wedge r v)) ∧
      (e ≠ 0 → ∀ S : STA, S ≠ 0 →
        ¬ ∃ r v : STA, m • wedge r v = S ∧ (e / 2) • wedge r v = (e / m) • S) ∧
      (∀ (l : ℝ) (u v : Space), u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 →
        (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π,
          (1 / 2) * (ringPoint (ħ / (2 * m)) u v θ ⬝ᵥ
            (l • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec (ringPoint (ħ / (2 * m)) u v θ)) =
          diracDarwin ħ m / 3 * Matrix.trace (l • (1 : Matrix (Fin 3) (Fin 3) ℝ))) ∧
      (ħ / (2 * m)) ^ 2 / 6 ≠ diracDarwin ħ m := by
  refine ⟨fun r v => orbital_moment hm e r v, fun he S hS => no_orbit_gives_g2 hm he hS,
    fun l u v hu hv => ?_, (ring_darwin_third hħ hm).2⟩
  rw [ring_smear_isotropic _ l u v hu hv, (ring_darwin_third hħ hm).1]

end Zitter
