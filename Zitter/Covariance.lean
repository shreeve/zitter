/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Lorentz

/-!
# The zitter electron in any inertial frame

Fix a Lorentz rotor `S` (any element of the spin group). The moving electron is the rest-frame
one transported by `S`: its frame rotor is `S R(ωτ)`, its worldline is `L_S z(τ)`, where `L_S`
is the Lorentz transformation `v ↦ S v S̃`.

## Kinematics

Every rest-frame result of `Kinematics` holds in the moving frame. The charge velocity is
`e₀' + e₂'` for the moving frame `e_μ' = (S R) γ_μ (S R)~` and is lightlike; the helix centre
moves with unit timelike velocity `v = S γ₀ S̃`; the radius vector is orthogonal to `v` with
length `ħ/2m`; and `m r ∧ ṙ` (the angular momentum, by P5) is `(ħ/2) S γ₁γ₂ S̃`, of magnitude `ħ/2`.

## Dirac

* `movingWave_iff` — the plane wave `ψ = S exp(−iσ₃ p·x/ħ)` solves the Dirac–Hestenes equation
  exactly when `p = m S γ₀ S̃`: the momentum is `m` times the Dirac-current velocity.
* `movingWave_zitter`, `movingWave_frame` — along its mean worldline `x = τ v` (with `τ` proper
  time) that wave is `S R(2mτ/ħ)`, and its comoving frame is exactly the moving zitter frame with
  `ω = 2m/ħ`. So P2 and P3 hold in every inertial frame.
* `boost_lorentz_basis0` — for a boost of rapidity `α`, `v = (cosh α, sinh α, 0, 0)`, so the
  momentum is `(m cosh α, m sinh α, 0, 0)`.
-/

noncomputable section

namespace Zitter

open CliffordAlgebra Real

variable {S : STA}

/-! ## Conjugation respects the algebra -/

theorem reverse_conj (S a : STA) : reverse (S * a) = reverse a * reverse S := reverse.map_mul _ _

/-- The frame of the moving electron: `e_μ' = (S R) γ_μ (S R)~ = S e_μ S̃`. -/
theorem movingFrame (S : STA) (ω τ : ℝ) (μ : Fin 4) :
    S * rotor (ω * τ) * γ μ * reverse (S * rotor (ω * τ)) = S * frame ω τ μ * reverse S := by
  rw [reverse.map_mul, frame]
  simp only [mul_assoc]

theorem conj_wedge (hS : S ∈ spinGroup Q) (a b : STA) :
    wedge (S * a * reverse S) (S * b * reverse S) = S * wedge a b * reverse S := by
  simp only [wedge, conj_mul hS, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]

/-! ## Kinematics in the moving frame -/

/-- The moving charge velocity is `e₀' + e₂'`. -/
theorem vec_movingVel (hS : S ∈ spinGroup Q) (ω τ : ℝ) :
    vec (lorentz hS (zitterVel ω τ)) =
      S * rotor (ω * τ) * γ 0 * reverse (S * rotor (ω * τ)) +
        S * rotor (ω * τ) * γ 2 * reverse (S * rotor (ω * τ)) := by
  rw [vec_lorentz, vec_zitterVel, movingFrame, movingFrame, mul_add, add_mul]

/-- The moving charge velocity is lightlike. -/
theorem Q_movingVel (hS : S ∈ spinGroup Q) (ω τ : ℝ) : Q (lorentz hS (zitterVel ω τ)) = 0 := by
  rw [Q_lorentz, Q_zitterVel]

theorem hasDerivAt_movingPos (hS : S ∈ spinGroup Q) {ω : ℝ} (hω : ω ≠ 0) (τ : ℝ) :
    HasDerivAt (fun t => lorentz hS (zitterPos ω t)) (lorentz hS (zitterVel ω τ)) τ :=
  hasDerivAt_lorentz hS (hasDerivAt_zitterPos hω τ)

/-- The helix centre moves with velocity `v = S γ₀ S̃`. -/
theorem hasDerivAt_movingCenter (hS : S ∈ spinGroup Q) (τ : ℝ) :
    HasDerivAt (fun t => lorentz hS (center t)) (lorentz hS (basis 0)) τ :=
  hasDerivAt_lorentz hS (hasDerivAt_center τ)

/-- `v` is a unit timelike vector, so the curve parameter `τ` is the centre's proper time. -/
theorem Q_movingCenterVel (hS : S ∈ spinGroup Q) : Q (lorentz hS (basis 0)) = 1 := by
  rw [Q_lorentz, Q_centerVel]

/-- The radius vector is orthogonal to the centre's velocity. -/
theorem movingRadial_orthogonal (hS : S ∈ spinGroup Q) (ω τ : ℝ) :
    mdot (lorentz hS (radial ω τ)) (lorentz hS (basis 0)) = 0 := by
  rw [mdot_lorentz]
  simp [mdot, radial, zitterPos, center, basis]

/-- Under P3 the radius is `ħ/2m` in every frame. -/
theorem moving_zitter_radius (hS : S ∈ spinGroup Q) {m ħ ω : ℝ} (hm : m ≠ 0) (hħ : ħ ≠ 0)
    (hP3 : ω = 2 * m / ħ) (τ : ℝ) : Q (lorentz hS (radial ω τ)) = -(ħ / (2 * m)) ^ 2 := by
  rw [Q_lorentz, zitter_radius hm hħ hP3]

theorem γ12_sq : γ 1 * γ 2 * (γ 1 * γ 2) = -1 := by sta_norm

/-- Under P3, `m r ∧ ṙ` in the moving frame is `(ħ/2) S γ₁γ₂ S̃` — the angular momentum under
P5. -/
theorem moving_spin (hS : S ∈ spinGroup Q) {m ħ ω : ℝ} (hm : m ≠ 0) (hħ : ħ ≠ 0)
    (hP3 : ω = 2 * m / ħ) (τ : ℝ) :
    m • wedge (vec (lorentz hS (radial ω τ))) (vec (lorentz hS (zitterVel ω τ - basis 0))) =
      (ħ / 2) • (S * (γ 1 * γ 2) * reverse S) := by
  rw [vec_lorentz, vec_lorentz, conj_wedge hS, ← smul_mul_assoc, ← mul_smul_comm,
    angularMomentum, hP3, mul_smul_comm, smul_mul_assoc]
  congr 1
  field_simp

/-- The moving spin bivector still squares to `−(ħ/2)²`: its magnitude `ħ/2` is invariant. -/
theorem moving_spin_sq (hS : S ∈ spinGroup Q) (ħ : ℝ) :
    ((ħ / 2) • (S * (γ 1 * γ 2) * reverse S)) * ((ħ / 2) • (S * (γ 1 * γ 2) * reverse S)) =
      -(ħ / 2) ^ 2 • (1 : STA) := by
  rw [smul_mul_smul_comm, conj_mul hS, γ12_sq, mul_neg_one, neg_mul, spin_mul_reverse hS,
    smul_neg, neg_smul, sq]

/-! ## Moving plane waves -/

theorem mdot_smul_left (p x : Spacetime) (t : ℝ) : mdot (t • p) x = t * mdot p x := by
  simp [mdot]; ring

/-- A plane wave with Lorentz-rotor amplitude `S` solves the Dirac–Hestenes equation exactly
when its momentum is `m S γ₀ S̃`. -/
theorem movingWave_iff (hS : S ∈ spinGroup Q) {m ħ : ℝ} (hħ : ħ ≠ 0) (p : Spacetime) :
    DiracHestenes m ħ (planeWave S p ħ) ↔ p = m • lorentz hS (basis 0) := by
  rw [planeWave_solves_iff hħ, and_iff_right (spinGroup.mem_even hS)]
  constructor
  · intro h
    apply vec_injective
    have h2 : vec p * S * reverse S = m • (S * γ 0) * reverse S := by rw [h]
    rw [mul_assoc, spin_mul_reverse hS, mul_one] at h2
    rw [h2, map_smul, vec_lorentz, smul_mul_assoc]
    rfl
  · rintro rfl
    rw [map_smul, vec_lorentz, smul_mul_assoc, mul_assoc, spin_reverse_mul hS, mul_one]
    rfl

/-- Along its mean worldline `x = τ v`, `v = S γ₀ S̃`, the solution is `S R(2mτ/ħ)`. -/
theorem movingWave_zitter (hS : S ∈ spinGroup Q) (m ħ τ : ℝ) :
    planeWave S (m • lorentz hS (basis 0)) ħ (τ • lorentz hS (basis 0)) =
      S * rotor (2 * m / ħ * τ) := by
  rw [planeWave, mdot_smul_left, mdot_smul_right, mdot_self, Q_movingCenterVel]
  congr 2
  ring

/-- The comoving frame of the moving solution is exactly the moving zitter frame with
`ω = 2m/ħ`: P2 and P3 in every inertial frame. -/
theorem movingWave_frame (hS : S ∈ spinGroup Q) (m ħ τ : ℝ) (μ : Fin 4) :
    planeWave S (m • lorentz hS (basis 0)) ħ (τ • lorentz hS (basis 0)) * γ μ *
        reverse (planeWave S (m • lorentz hS (basis 0)) ħ (τ • lorentz hS (basis 0))) =
      S * frame (2 * m / ħ) τ μ * reverse S := by
  rw [movingWave_zitter, movingFrame]

/-! ## A concrete boost -/

/-- A boost of rapidity `α` gives the centre velocity `(cosh α, sinh α, 0, 0)`. -/
theorem boost_lorentz_basis0 (α : ℝ) :
    lorentz (boost_mem_spin α) (basis 0) = ![cosh α, sinh α, 0, 0] := by
  apply vec_injective
  rw [vec_lorentz, show vec (basis 0) = γ 0 from rfl, boost_γ0, vec_eq]
  simp

/-- The boosted electron: momentum `(m cosh α, m sinh α, 0, 0)` and, along its worldline,
the rotor `Λ(α) R(2mτ/ħ)`. -/
theorem boosted_electron {m ħ : ℝ} (hħ : ħ ≠ 0) (α : ℝ) :
    DiracHestenes m ħ (planeWave (boost α) (m • ![cosh α, sinh α, 0, 0]) ħ) ∧
      ∀ τ, planeWave (boost α) (m • ![cosh α, sinh α, 0, 0]) ħ (τ • ![cosh α, sinh α, 0, 0]) =
        boost α * rotor (2 * m / ħ * τ) := by
  rw [← boost_lorentz_basis0]
  exact ⟨(movingWave_iff (boost_mem_spin α) hħ _).mpr rfl,
    movingWave_zitter (boost_mem_spin α) m ħ⟩

end Zitter
