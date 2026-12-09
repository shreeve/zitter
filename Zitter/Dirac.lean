/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Kinematics

/-!
# From the Dirac–Hestenes equation to the zitter rotor

The free Dirac–Hestenes equation (with `c = 1`) is

  `∇ψ iσ₃ ħ = m ψ γ₀`,   `∇ = γ^μ ∂_μ`,

for a field `ψ : ℝ^{1,3} → STA⁺` with values in the even subalgebra (8 real dimensions, the
spinors). Here `iσ₃ = B = γ₂γ₁` (`B_eq_Iσ3`). Without the evenness condition an odd amplitude
such as `γ₀` would pass the algebraic test (`oddAmplitude_algebraic`); with it, it is rejected
(`oddAmplitude_not_solution`).

## Derivatives

Mathlib's `HasDerivAt` needs a norm on the codomain, and the Clifford algebra carries none. We
use the weak (componentwise) partial derivative instead: `D` is the `μ`-th partial of `ψ` at `x`
when every real linear functional `φ` of `ψ` has derivative `φ D` along `γ_μ`. Because linear
functionals separate the points of a real vector space, this derivative is unique
(`HasPartial.unique`), so the weak equation below is the Dirac–Hestenes equation itself, not a
weaker condition. In finite dimensions it agrees with the usual derivative.

## Results

* `planeWave_solves` — a plane wave `ψ = ψ₀ exp(−iσ₃ p·x/ħ)` solves the equation whenever
  `p ψ₀ = m ψ₀ γ₀`.
* `planeWave_solves_iff` — a plane wave solves it exactly when `ψ₀` is even and
  `p ψ₀ = m ψ₀ γ₀`.
* `massShell` — any nonzero solution of that kind has `p² = m²`.
* `restFrame_zitter` — a positive-energy plane wave at rest must have energy `m`, and along its
  worldline it is `ψ₀ R(ωτ)` with `ω = 2m/ħ`: **postulates P2 and P3 of `Kinematics` are
  theorems of the Dirac–Hestenes equation.**
* `restFrame_frame` — for `ψ₀ = 1` its comoving frame `ψ γ_μ ψ̃` is exactly the zitter frame.

Postulate P1 (the charge moves with lightlike velocity `e₀ + e₂`) is not derived. It is the
physical content Hestenes adds to Dirac's theory.
-/

noncomputable section

namespace Zitter

open CliffordAlgebra Real

/-! ## Weak partial derivatives -/

/-- `D` is the partial derivative of `ψ` along `γ_μ` at `x`, tested against every linear
functional. -/
def HasPartial (ψ : Spacetime → STA) (μ : Fin 4) (x : Spacetime) (D : STA) : Prop :=
  ∀ φ : Module.Dual ℝ STA, HasDerivAt (fun t : ℝ => φ (ψ (x + t • basis μ))) (φ D) 0

/-- Weak partial derivatives are unique. -/
theorem HasPartial.unique {ψ : Spacetime → STA} {μ : Fin 4} {x : Spacetime} {D D' : STA}
    (h : HasPartial ψ μ x D) (h' : HasPartial ψ μ x D') : D = D' := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℝ (D - D')).mp fun φ => ?_
  rw [map_sub, sub_eq_zero]
  exact (h φ).unique (h' φ)

/-- The reciprocal frame `γ^μ = η_μμ γ_μ`, so that `γ^μ · γ_ν = δ^μ_ν`. -/
def γup (μ : Fin 4) : STA := η μ • γ μ

/-- The free Dirac–Hestenes equation `∇ψ iσ₃ ħ = m ψ γ₀`, with `∇ψ = Σ γ^μ ∂_μψ`, for a spinor
field `ψ`: one with values in the even subalgebra. -/
def DiracHestenes (m ħ : ℝ) (ψ : Spacetime → STA) : Prop :=
  (∀ x, ψ x ∈ even Q) ∧
    ∀ x, ∃ D : Fin 4 → STA, (∀ μ, HasPartial ψ μ x (D μ)) ∧
      ħ • ((∑ μ, γup μ * D μ) * B) = m • (ψ x * γ 0)

/-! ## Even and odd -/

theorem vec_mul_vec_mem_even (a b : Spacetime) : vec a * vec b ∈ even Q := by
  exact ι_mul_ι_mem_evenOdd_zero Q a b

theorem rotor_mem_even (θ : ℝ) : rotor θ ∈ even Q := by
  unfold rotor B γ
  exact sub_mem (Subalgebra.smul_mem _ (one_mem _) _)
    (Subalgebra.smul_mem _ (vec_mul_vec_mem_even _ _) _)

/-- A nonzero vector is not even. -/
theorem vec_not_mem_even {v : Spacetime} (hv : v ≠ 0) : vec v ∉ even Q := by
  intro h
  have h0 : vec v ∈ evenOdd Q 0 := h
  have h1 : vec v ∈ evenOdd Q 1 := ι_mem_evenOdd_one Q v
  exact hv (vec_injective (by
    rw [map_zero]; exact Submodule.disjoint_def.mp (evenOdd_isCompl Q).disjoint _ h0 h1))

/-! ## Plane waves -/

/-- The Minkowski inner product `p · x = p₀x₀ − p₁x₁ − p₂x₂ − p₃x₃`. -/
def mdot (p x : Spacetime) : ℝ := p 0 * x 0 - p 1 * x 1 - p 2 * x 2 - p 3 * x 3

theorem mdot_self (p : Spacetime) : mdot p p = Q p := by simp [mdot, Q_apply]; ring

theorem mdot_smul_right (p x : Spacetime) (t : ℝ) : mdot p (t • x) = t * mdot p x := by
  simp [mdot]; ring

theorem mdot_smul_left (p x : Spacetime) (t : ℝ) : mdot (t • p) x = t * mdot p x := by
  simp [mdot]; ring

theorem mdot_add_smul_basis (p x : Spacetime) (t : ℝ) (μ : Fin 4) :
    mdot p (x + t • basis μ) = mdot p x + t * (η μ * p μ) := by
  fin_cases μ <;> simp [mdot, basis, η] <;> ring

/-- The plane wave `ψ(x) = ψ₀ exp(−iσ₃ p·x/ħ)`. Since `rotor θ = exp(−Bθ/2)`, this is
`ψ₀ R(2 p·x/ħ)`. -/
def planeWave (ψ₀ : STA) (p : Spacetime) (ħ : ℝ) (x : Spacetime) : STA :=
  ψ₀ * rotor (2 * mdot p x / ħ)

theorem rotor_zero : rotor 0 = 1 := by simp [rotor]

theorem rotor_comm_γ0 (θ : ℝ) : rotor θ * γ 0 = γ 0 * rotor θ := by
  simp only [rotor, B]; sta_norm

private theorem dual_mul_rotor (φ : Module.Dual ℝ STA) (ψ₀ : STA) (θ : ℝ) :
    φ (ψ₀ * rotor θ) = cos (θ / 2) * φ ψ₀ - sin (θ / 2) * φ (ψ₀ * B) := by
  simp [rotor, mul_sub]

/-- The partial derivative of a plane wave: `∂_μψ = −(p_μ/ħ) ψ iσ₃`. -/
theorem hasPartial_planeWave (ψ₀ : STA) (p : Spacetime) {ħ : ℝ} (hħ : ħ ≠ 0)
    (x : Spacetime) (μ : Fin 4) :
    HasPartial (planeWave ψ₀ p ħ) μ x (-(η μ * p μ / ħ) • (planeWave ψ₀ p ħ x * B)) := by
  intro φ
  have hθ : HasDerivAt (fun t : ℝ => (mdot p x + t * (η μ * p μ)) / ħ) (1 * (η μ * p μ) / ħ) 0 :=
    (((hasDerivAt_id' 0).mul_const _).const_add _).div_const ħ
  have h := (hθ.cos.mul_const (φ ψ₀)).sub (hθ.sin.mul_const (φ (ψ₀ * B)))
  convert h using 1
  · funext t
    simp only [planeWave, dual_mul_rotor, mdot_add_smul_basis]
    congr 3 <;> field_simp
  · have hBB : ψ₀ * rotor (2 * mdot p x / ħ) * B =
        cos (mdot p x / ħ) • (ψ₀ * B) + sin (mdot p x / ħ) • ψ₀ := by
      simp only [rotor, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc,
        B_mul_B, mul_neg, smul_neg, sub_neg_eq_add]
      rw [show 2 * mdot p x / ħ / 2 = mdot p x / ħ by field_simp]
    rw [map_smul, planeWave, hBB]
    simp only [map_add, map_smul, smul_eq_mul, zero_mul, add_zero]
    ring

/-- The vector derivative of a plane wave: `∇ψ iσ₃ ħ = p ψ`. -/
theorem nabla_planeWave (p : Spacetime) {ħ : ℝ} (hħ : ħ ≠ 0) (w : STA) :
    ħ • ((∑ μ, γup μ * (-(η μ * p μ / ħ) • (w * B))) * B) = vec p * w := by
  have hwBB : w * B * B = -w := by rw [mul_assoc, B_mul_B, mul_neg, mul_one]
  simp only [Fin.sum_univ_four, γup, add_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc]
  simp only [mul_assoc, hwBB] at *
  rw [vec_eq]
  simp only [η, mul_neg, smul_neg, add_mul, smul_mul_assoc, smul_add, smul_smul]
  match_scalars <;> simp <;> field_simp

/-- **Sufficiency.** A plane wave with even `ψ₀` and `p ψ₀ = m ψ₀ γ₀` solves the Dirac–Hestenes
equation. -/
theorem planeWave_solves {m ħ : ℝ} (hħ : ħ ≠ 0) {ψ₀ : STA} {p : Spacetime} (hψ : ψ₀ ∈ even Q)
    (h : vec p * ψ₀ = m • (ψ₀ * γ 0)) : DiracHestenes m ħ (planeWave ψ₀ p ħ) := by
  refine ⟨fun x => mul_mem hψ (rotor_mem_even _), fun x => ?_⟩
  refine ⟨_, fun μ => hasPartial_planeWave ψ₀ p hħ x μ, ?_⟩
  rw [nabla_planeWave p hħ, planeWave, ← mul_assoc, h, smul_mul_assoc, mul_assoc,
    ← rotor_comm_γ0, mul_assoc]

theorem planeWave_zero (ψ₀ : STA) (p : Spacetime) (ħ : ℝ) : planeWave ψ₀ p ħ 0 = ψ₀ := by
  simp [planeWave, mdot, rotor_zero]

/-- **Necessity.** A plane wave solves the Dirac–Hestenes equation exactly when `ψ₀` is even
and `p ψ₀ = m ψ₀ γ₀`. -/
theorem planeWave_solves_iff {m ħ : ℝ} (hħ : ħ ≠ 0) (ψ₀ : STA) (p : Spacetime) :
    DiracHestenes m ħ (planeWave ψ₀ p ħ) ↔ ψ₀ ∈ even Q ∧ vec p * ψ₀ = m • (ψ₀ * γ 0) := by
  refine ⟨fun hD => ⟨planeWave_zero ψ₀ p ħ ▸ hD.1 0, ?_⟩, fun h => planeWave_solves hħ h.1 h.2⟩
  obtain ⟨D, hpart, heq⟩ := hD.2 0
  have hD : D = fun μ => -(η μ * p μ / ħ) • (planeWave ψ₀ p ħ 0 * B) :=
    funext fun μ => (hpart μ).unique (hasPartial_planeWave ψ₀ p hħ 0 μ)
  rw [hD, nabla_planeWave p hħ] at heq
  simpa [planeWave, mdot, rotor_zero] using heq

/-- **Mass shell.** If `p ψ₀ = m ψ₀ γ₀` with `ψ₀ ≠ 0`, then `p² = m²`. -/
theorem massShell {m : ℝ} {ψ₀ : STA} {p : Spacetime} (hψ : ψ₀ ≠ 0)
    (h : vec p * ψ₀ = m • (ψ₀ * γ 0)) : Q p = m ^ 2 := by
  have h2 : vec p * (vec p * ψ₀) = vec p * (m • (ψ₀ * γ 0)) := by rw [h]
  rw [← mul_assoc, ι_sq_scalar, ← Algebra.smul_def, mul_smul_comm, ← mul_assoc, h,
    smul_mul_assoc, mul_assoc, γ0_mul_γ0, mul_one, smul_smul, ← sub_eq_zero, ← sub_smul] at h2
  have := (smul_eq_zero.mp h2).resolve_right hψ
  linear_combination this

/-! ## The rest frame: P2 and P3 are theorems -/

/-- **Dirac ⇒ zitter rotor.** Take a plane wave at rest with positive energy `E`
(`p = E γ₀`) and nonzero amplitude. If it solves the Dirac–Hestenes equation then `E = m`, and
along the rest worldline `x = τγ₀` it is `ψ₀ R(ωτ)` with `ω = 2m/ħ` — postulates P2 and P3. -/
theorem restFrame_zitter {m ħ E : ℝ} (hm : 0 < m) (hħ : ħ ≠ 0) (hE : 0 < E) {ψ₀ : STA}
    (hψ : ψ₀ ≠ 0) (hD : DiracHestenes m ħ (planeWave ψ₀ (E • basis 0) ħ)) :
    E = m ∧ ∀ τ, planeWave ψ₀ (E • basis 0) ħ (τ • basis 0) = ψ₀ * rotor (2 * m / ħ * τ) := by
  have hQ := massShell hψ ((planeWave_solves_iff hħ _ _).mp hD).2
  have hEm : E = m := by
    have : E ^ 2 = m ^ 2 := by simpa [Q_apply, basis] using hQ
    nlinarith
  refine ⟨hEm, fun τ => ?_⟩
  simp only [planeWave, mdot, hEm]
  congr 2
  simp [basis]
  ring

/-- The rest-frame solution exists: `ψ₀ = 1`, `p = m γ₀` solves the equation. -/
theorem restFrame_solution {m ħ : ℝ} (hħ : ħ ≠ 0) :
    DiracHestenes m ħ (planeWave 1 (m • basis 0) ħ) :=
  planeWave_solves hħ (one_mem _) (by simp [γ])

/-- The equation is not vacuous: a rest-frame plane wave with the wrong energy `2m` fails it. -/
theorem wrongEnergy_not_solution {m ħ : ℝ} (hm : 0 < m) (hħ : ħ ≠ 0) :
    ¬ DiracHestenes m ħ (planeWave 1 ((2 * m) • basis 0) ħ) := fun hD => by
  have := (restFrame_zitter hm hħ (by positivity) one_ne_zero hD).1
  linarith

/-- An odd amplitude passes the algebraic condition `p ψ₀ = m ψ₀ γ₀`… -/
theorem oddAmplitude_algebraic (m : ℝ) : vec (m • basis 0) * γ 0 = m • (γ 0 * γ 0) := by
  rw [map_smul, smul_mul_assoc]; rfl

/-- …but is not a spinor, so it does not solve the Dirac–Hestenes equation. -/
theorem oddAmplitude_not_solution (m ħ : ℝ) :
    ¬ DiracHestenes m ħ (planeWave (γ 0) (m • basis 0) ħ) := fun hD => by
  have h := hD.1 0
  rw [planeWave_zero] at h
  exact vec_not_mem_even (v := basis 0) (by simp [basis]) h

/-- For that solution the comoving frame `e_μ = ψ γ_μ ψ̃` along the rest worldline is exactly
the zitter frame with `ω = 2m/ħ`. In particular `e₀ = γ₀` is the Dirac current direction,
the velocity of the helix centre. -/
theorem restFrame_frame (m ħ τ : ℝ) (μ : Fin 4) :
    planeWave 1 (m • basis 0) ħ (τ • basis 0) * γ μ *
        reverse (planeWave 1 (m • basis 0) ħ (τ • basis 0)) = frame (2 * m / ħ) τ μ := by
  have : planeWave 1 (m • basis 0) ħ (τ • basis 0) = rotor (2 * m / ħ * τ) := by
    simp only [planeWave, mdot, one_mul]
    congr 1
    simp [basis]
    ring
  rw [this, frame]

end Zitter
