/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Rotor

/-!
# Kinematics of the zitter particle (rest frame of the mean motion)

## Physical postulates

These are the assumptions of Hestenes' zitter model. They are **not** proved here; they enter
as definitions or explicit hypotheses, and are marked where used.

* **(P1) Lightlike charge motion.** The charge moves on a worldline `z(τ)` whose velocity is
  `u = e₀ + e₂`, where `e_μ = R γ_μ R̃` is a comoving frame carried by a rotor `R`.
* **(P2) Uniform rotation in the spin plane.** In the rest frame of the mean motion,
  `R(τ) = exp(−B ωτ/2)` with `B = γ₂γ₁ = iσ₃`.
* **(P3) Zitter frequency.** `ω = 2m/ħ` (with `c = 1`).
* **(P5) Internal momentum.** The electron's angular momentum is that of its rest mass `m`
  carried by the circulating charge: `L = m r ∧ ṙ`. The identities below about `m r ∧ ṙ` are pure
  algebra; reading them as the electron's spin is this postulate, since the charge moves at the
  speed of light and `m ṙ` is not a derived momentum. (P4, the field coupling, is in `Field`.)

(P2) gives a rotor phase of frequency `ω/2`; with (P3) this is `m/ħ`, the rest-energy phase
frequency of a Dirac plane wave. (P2) and (P3) are derived from the Dirac–Hestenes equation in
`Dirac` and `Covariance`.

## What is proved

From (P1)+(P2): the charge velocity is lightlike, the worldline is a helix of radius `1/ω`
around a centre moving with timelike velocity `γ₀`, and the radius vector is the rotating frame
vector `e₁/ω`. Adding (P3): the radius is `ħ/2m`, and `m r ∧ ṙ` is exactly Hestenes' spin
`S = (ħ/2) iσ₃` — which, by (P5), is the electron's angular momentum.
-/

noncomputable section

namespace Zitter

open CliffordAlgebra Real

/-- (P2) The comoving frame `e_μ(τ) = R(τ) γ_μ R̃(τ)`, with `R(τ) = rotor (ωτ)`. -/
def frame (ω τ : ℝ) (μ : Fin 4) : STA := rotor (ω * τ) * γ μ * reverse (rotor (ω * τ))

/-- (P1, P2) The charge velocity `e₀ + e₂` of the frame of `rotor (ωτ)`, in coordinates. -/
def zitterVel (ω τ : ℝ) : Spacetime := ![1, -sin (ω * τ), cos (ω * τ), 0]

/-- (P1, P2) The charge worldline, in coordinates (centred at the origin at `τ = 0`). -/
def zitterPos (ω τ : ℝ) : Spacetime := ![τ, cos (ω * τ) / ω, sin (ω * τ) / ω, 0]

/-- The centre of the helix: the mean (Dirac-current) worldline. -/
def center (τ : ℝ) : Spacetime := ![τ, 0, 0, 0]

/-- The radius vector from the centre to the charge. -/
def radial (ω τ : ℝ) : Spacetime := zitterPos ω τ - center τ

/-! ## (P1): the coordinate velocity is `e₀ + e₂` -/

/-- The coordinate velocity is exactly (P1)'s `u = e₀ + e₂` for the frame of (P2). -/
theorem vec_zitterVel (ω τ : ℝ) : vec (zitterVel ω τ) = frame ω τ 0 + frame ω τ 2 := by
  simp only [frame, rotor_γ0, rotor_γ2, vec_eq, zitterVel]
  simp
  module

/-! ## The velocity is lightlike -/

theorem Q_zitterVel (ω τ : ℝ) : Q (zitterVel ω τ) = 0 := by
  simp [Q_apply, zitterVel]
  nlinarith [sin_sq_add_cos_sq (ω * τ)]

/-- In the algebra, nullness reads `u² = 0`. -/
theorem zitterVel_sq (ω τ : ℝ) : vec (zitterVel ω τ) * vec (zitterVel ω τ) = 0 := by
  rw [ι_sq_scalar, Q_zitterVel, map_zero]

/-! ## The worldline -/

theorem hasDerivAt_zitterPos {ω : ℝ} (hω : ω ≠ 0) (τ : ℝ) :
    HasDerivAt (zitterPos ω) (zitterVel ω τ) τ := by
  rw [hasDerivAt_pi]
  intro i
  have hlin : HasDerivAt (fun t => ω * t) ω τ := by
    simpa using (hasDerivAt_id τ).const_mul ω
  fin_cases i
  · exact hasDerivAt_id' τ
  · have h := hlin.cos.div_const ω
    simp only [zitterPos, zitterVel]
    convert h using 1
    · rfl
    · field_simp; rfl
  · have h := hlin.sin.div_const ω
    simp only [zitterPos, zitterVel]
    convert h using 1
    · rfl
    · field_simp; rfl
  · simpa [zitterPos, zitterVel] using hasDerivAt_const τ (0 : ℝ)

/-- The centre moves with velocity `γ₀`. -/
theorem hasDerivAt_center (τ : ℝ) : HasDerivAt center (basis 0) τ := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hasDerivAt_id' τ
  all_goals simpa [center, basis] using hasDerivAt_const τ (0 : ℝ)

/-- The centre's velocity is a unit timelike vector. -/
theorem Q_centerVel : Q (basis 0) = 1 := by simp [Q_basis, η]

/-! ## Helix: constant radius `1/ω`, orthogonal to the mean motion -/

/-- The radius vector is the rotating frame vector `e₁` scaled by `1/ω`. -/
theorem vec_radial (ω τ : ℝ) : vec (radial ω τ) = ω⁻¹ • frame ω τ 1 := by
  simp only [frame, rotor_γ1, vec_eq, radial, zitterPos, center]
  simp
  module

/-- The radius vector is simultaneous with the centre: it has no time component. -/
theorem radial_time (ω τ : ℝ) : radial ω τ 0 = 0 := by simp [radial, zitterPos, center]

/-- The radius vector is spacelike of constant length `1/ω`. -/
theorem Q_radial {ω : ℝ} (hω : ω ≠ 0) (τ : ℝ) : Q (radial ω τ) = -(1 / ω) ^ 2 := by
  simp [Q_apply, radial, zitterPos, center]
  field_simp
  nlinarith [sin_sq_add_cos_sq (ω * τ)]

/-- The charge circulates: `ṙ = u − γ₀ = e₂`. -/
theorem hasDerivAt_radial {ω : ℝ} (hω : ω ≠ 0) (τ : ℝ) :
    HasDerivAt (radial ω) (zitterVel ω τ - basis 0) τ :=
  (hasDerivAt_zitterPos hω τ).sub (hasDerivAt_center τ)

theorem vec_circVel (ω τ : ℝ) : vec (zitterVel ω τ - basis 0) = frame ω τ 2 := by
  rw [map_sub, vec_zitterVel, show vec (basis 0) = γ 0 from rfl, frame, rotor_γ0]
  abel

/-! ## Spin from geometry -/

/-- The outer product of two algebra elements, `a ∧ b = (ab − ba)/2` (for vectors). -/
def wedge (a b : STA) : STA := (1 / 2 : ℝ) • (a * b - b * a)

/-- The bivector `m r ∧ ṙ` of mass `m` circulating on the helix — its angular momentum under
(P5). It is constant: the circulation sweeps a fixed plane at a fixed rate. -/
theorem angularMomentum (m ω τ : ℝ) :
    m • wedge (vec (radial ω τ)) (vec (zitterVel ω τ - basis 0)) = (m / ω) • (γ 1 * γ 2) := by
  simp only [wedge, vec_eq]
  simp only [one_div, radial, zitterPos, center, Fin.isValue, Pi.sub_apply, Matrix.cons_val_zero,
      sub_self, zero_smul, Matrix.cons_val_one, sub_zero, zero_add, Matrix.cons_val, add_zero,
      zitterVel, basis, Pi.single_eq_same, ne_eq, one_ne_zero, not_false_eq_true,
      Pi.single_eq_of_ne, neg_smul, Fin.reduceEq]
  sta_norm
  match_scalars <;> first
    | ring1
    | linear_combination (m / ω) * sin_sq_add_cos_sq (ω * τ)

/-- The same angular momentum in relative-space (Pauli) form, using `σₖ = γₖγ₀`:
`m r_rel ∧ ṙ_rel = (m/ω) σ₁σ₂ = (m/ω) iσ₃`. -/
theorem angularMomentum_relative (m ω τ : ℝ) :
    m • wedge (vec (radial ω τ) * γ 0) (vec (zitterVel ω τ - basis 0) * γ 0) = (m / ω) • B := by
  simp only [wedge, vec_eq, B]
  simp only [one_div, radial, zitterPos, center, Fin.isValue, Pi.sub_apply, Matrix.cons_val_zero,
      sub_self, zero_smul, Matrix.cons_val_one, sub_zero, zero_add, Matrix.cons_val, add_zero,
      zitterVel, basis, Pi.single_eq_same, ne_eq, one_ne_zero, not_false_eq_true,
      Pi.single_eq_of_ne, neg_smul, Fin.reduceEq]
  sta_norm
  match_scalars <;> first
    | ring1
    | linear_combination (-(m / ω)) * sin_sq_add_cos_sq (ω * τ)

/-- **Zitter radius.** Under (P3), the helix radius is `ħ/2m` (half the reduced Compton
wavelength, `c = 1`). -/
theorem zitter_radius {m ħ ω : ℝ} (hm : m ≠ 0) (hħ : ħ ≠ 0) (hP3 : ω = 2 * m / ħ) (τ : ℝ) :
    Q (radial ω τ) = -(ħ / (2 * m)) ^ 2 := by
  have hω : ω ≠ 0 := by rw [hP3]; positivity
  rw [Q_radial hω, hP3]
  field_simp

/-- **Spin from geometry.** Under (P3), `m r ∧ ṙ` is exactly Hestenes' spin `S = (ħ/2) iσ₃`, a
bivector of magnitude `ħ/2`. Calling it the electron's angular momentum is (P5). -/
theorem zitter_spin {m ħ ω : ℝ} (hm : m ≠ 0) (hħ : ħ ≠ 0) (hP3 : ω = 2 * m / ħ) (τ : ℝ) :
    m • wedge (vec (radial ω τ) * γ 0) (vec (zitterVel ω τ - basis 0) * γ 0)
      = (ħ / 2) • (I * (γ 3 * γ 0)) := by
  have hω : ω ≠ 0 := by rw [hP3]; positivity
  rw [angularMomentum_relative, ← B_eq_Iσ3, hP3]
  congr 1
  field_simp

/-- `iσ₃` is a unit bivector, so `S² = −(ħ/2)²`: the spin has magnitude `ħ/2`. -/
theorem spin_sq (ħ : ℝ) : ((ħ / 2) • B) * ((ħ / 2) • B) = -(ħ / 2) ^ 2 • (1 : STA) := by
  rw [smul_mul_smul_comm, B_mul_B, smul_neg, neg_smul, sq]

/-- The spin is the same in the comoving frame: `R S R̃ = S`. -/
theorem spin_comoving (ħ ω τ : ℝ) :
    rotor (ω * τ) * ((ħ / 2) • B) * reverse (rotor (ω * τ)) = (ħ / 2) • B := by
  rw [mul_smul_comm, smul_mul_assoc, rotor_B]

end Zitter
