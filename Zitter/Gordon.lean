/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Bilinear

/-!
# The Gordon decomposition and the magnetic moment

**Gordon decomposition** (`gordon`). For a solution of `∇ψ iσ₃ ħ − e A ψ = m ψ γ₀`, the Dirac
current `J = ψγ₀ψ̃` splits as

  `m J = J_conv + ∇·S`,  `S = (ħ/2) ψ iσ₃ ψ̃`,

a convective part built from `∂_μψ iσ₃ ψ̃ + (∂_μψ iσ₃ ψ̃)~` and the divergence of the spin
density `S`. When `Y_μ` is a scalar plus a pseudoscalar (even and self-reverse),
`γ^μ Y_μ + Y_μ γ^μ` is a multiple of `γ^μ` (`convective_vec`); that `Y_μ` has this form and the
`A`-term `AΩ + ΩA` are not analysed here. The
electric current `eJ` therefore carries the magnetization `M = (e/m) S` (`gordon_charge`): a
gyromagnetic ratio `e/m`, that is **`g = 2`**. For plane waves in a constant
potential `m J = α (p − eA₀)` (`gordon_planeWave`).

**The circulating charge** (`loop_moment`). The classical loop moment `μ = (e/2) r ∧ ṙ` of a
point charge is an input from classical electrodynamics, not one of P1–P5; every result below that
mentions a moment is conditional on it. For a charge `e` on P1's helix it gives (relative vectors)
`μ = (e/2) r ∧ ṙ`. With P3 this is `(eħ/4m) iσ₃ = (e/2m) S`: a
gyromagnetic ratio `e/2m`, **`g = 1`**, half the moment the Gordon magnetization assigns to the
same spin (`loop_moment_half`). So the classical moment of P1's charge does not reproduce Dirac's
magnetic moment; P4, which encodes `g = 2` (`bmt_iff_g_eq_two`, `zeeman_shift`), is not the
magnetic moment of a circulating point charge.

**Every orbit** (`orbital_moment`, `no_orbit_gives_g2`). The ratio `e/2m` holds for any radius
and speed, so no circulation of a charge that carries the spin as `m r ∧ ṙ` gives `g = 2`. The
Gordon magnetization `(e/m) S` it is compared with comes from Dirac theory (`gordon_charge`), not
from P4.
Hestenes (*Gyromagnetics of the electron clock*, 2025, §VI.F, after eq. 231) identifies the
Gordon term `∇·(ρS)` with the flow of the circulating charge; by `no_orbit_gives_g2`, that
identification needs P5 or the classical moment of the charge to be given up.
-/

noncomputable section

namespace Zitter

open CliffordAlgebra Real

/-! ## Definitions -/

/-- `X_μ = ∂_μψ iσ₃ ψ̃`. -/
def gordonX (D ψx : STA) : STA := D * B * reverse ψx

/-- The spin density `S = (ħ/2) ψ iσ₃ ψ̃`. -/
def spinDensity (ħ : ℝ) (ψx : STA) : STA := (ħ / 2) • (ψx * B * reverse ψx)

/-- The convective current `(ħ/4) Σ (γ^μ Y_μ + Y_μ γ^μ) − (e/2)(AΩ + ΩA)`, with
`Y_μ = X_μ + X̃_μ` and `Ω = ψψ̃`. -/
def convective (ħ e : ℝ) (a : Spacetime) (ψx : STA) (D : Fin 4 → STA) : STA :=
  (ħ / 4) • ∑ μ, (γup μ * (gordonX (D μ) ψx + reverse (gordonX (D μ) ψx)) +
      (gordonX (D μ) ψx + reverse (gordonX (D μ) ψx)) * γup μ) -
    (e / 2) • (vec a * (ψx * reverse ψx) + ψx * reverse ψx * vec a)

/-- The divergence `∇·M = Σ γ^μ · ∂_μM = ½ Σ (γ^μ ∂_μM − ∂_μM γ^μ)` of a bivector field with
partial derivatives `dM`. -/
def divergence (dM : Fin 4 → STA) : STA := (1 / 2 : ℝ) • ∑ μ, (γup μ * dM μ - dM μ * γup μ)

theorem reverse_γup (μ : Fin 4) : reverse (γup μ) = γup μ := by simp [γup]

/-! ## The decomposition -/

/-- The partial derivatives of the spin density. -/
theorem hasPartial_spinDensity {ψ : Spacetime → STA} {μ : Fin 4} {x : Spacetime} {D : STA}
    (hD : HasPartial ψ μ x D) (ħ : ℝ) :
    HasPartial (fun y => spinDensity ħ (ψ y)) μ x
      ((ħ / 2) • (gordonX D (ψ x) - reverse (gordonX D (ψ x)))) := by
  rw [hasPartial_iff] at hD ⊢
  have hψB := HasDerivAt.sta_mul hD (hasDerivAt_const (0 : ℝ) B)
  have h := ((HasDerivAt.sta_mul hψB (HasDerivAt.sta_reverse hD)).const_smul (ħ / 2))
  convert h using 1
  · funext t; simp [spinDensity]
  · simp only [zero_smul, add_zero, mul_zero, zero_add, gordonX, reverse.map_mul, reverse_reverse,
      reverse_B, neg_mul, mul_neg, sub_neg_eq_add, mul_assoc]
    module

/-- **The Gordon decomposition.** For a solution of the coupled Dirac–Hestenes equation,
`m J = J_conv + ∇·S`, with `S = (ħ/2) ψ iσ₃ ψ̃` the spin density. -/
theorem gordon {m ħ e : ℝ} {A : Spacetime → Spacetime} {ψ : Spacetime → STA}
    (h : DiracHestenesA m ħ e A ψ) (x : Spacetime) :
    ∃ D : Fin 4 → STA, (∀ μ, HasPartial ψ μ x (D μ)) ∧
      ∃ dS : Fin 4 → STA, (∀ μ, HasPartial (fun y => spinDensity ħ (ψ y)) μ x (dS μ)) ∧
        m • (ψ x * γ 0 * reverse (ψ x)) = convective ħ e (A x) (ψ x) D + divergence dS := by
  obtain ⟨D, hD, heq⟩ := h.2 x
  refine ⟨D, hD, _, fun μ => hasPartial_spinDensity (hD μ) ħ, ?_⟩
  set P := ħ • ((∑ μ, γup μ * D μ) * B) - e • (vec (A x) * ψ x) with hP
  have hJ1 : m • (ψ x * γ 0 * reverse (ψ x)) = P * reverse (ψ x) := by
    rw [heq, smul_mul_assoc]
  have hJrev : reverse (ψ x * γ 0 * reverse (ψ x)) = ψ x * γ 0 * reverse (ψ x) := by
    rw [reverse.map_mul, reverse.map_mul, reverse_reverse, reverse_γ, mul_assoc]
  have hJ2 : m • (ψ x * γ 0 * reverse (ψ x)) = reverse (P * reverse (ψ x)) := by
    rw [← hJ1, map_smul, hJrev]
  have hPψ : P * reverse (ψ x) =
      ħ • ∑ μ, γup μ * gordonX (D μ) (ψ x) - e • (vec (A x) * (ψ x * reverse (ψ x))) := by
    rw [hP, sub_mul, smul_mul_assoc, smul_mul_assoc, Finset.sum_mul, Finset.sum_mul, mul_assoc]
    simp only [gordonX, mul_assoc]
  have hrevP : reverse (P * reverse (ψ x)) =
      ħ • ∑ μ, reverse (gordonX (D μ) (ψ x)) * γup μ -
        e • (ψ x * reverse (ψ x) * vec (A x)) := by
    rw [hPψ, map_sub, map_smul, map_smul, map_sum, reverse.map_mul, reverse.map_mul,
      reverse_reverse, reverse_ι]
    simp only [reverse.map_mul, reverse_γup, mul_assoc]
  have hsplit : m • (ψ x * γ 0 * reverse (ψ x)) =
      (1 / 2 : ℝ) • (P * reverse (ψ x) + reverse (P * reverse (ψ x))) := by
    have : (1 / 2 : ℝ) • (P * reverse (ψ x) + reverse (P * reverse (ψ x))) =
        (1 / 2 : ℝ) • (m • (ψ x * γ 0 * reverse (ψ x)) + m • (ψ x * γ 0 * reverse (ψ x))) := by
      rw [← hJ2, ← hJ1]
    rw [this]; module
  rw [hsplit, hrevP, hPψ, convective, divergence]
  simp only [Fin.sum_univ_four, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_sub]
  module

/-- The convective current is a vector combination of the `γ^μ`: each `Y_μ` is a scalar plus a
pseudoscalar, and `γ(a + bI) + (a + bI)γ = 2aγ`. -/
theorem convective_vec (μ : Fin 4) {Y : STA} (hY : Y ∈ even Q) (hr : reverse Y = Y) :
    ∃ a : ℝ, γup μ * Y + Y * γup μ = (2 * a) • γup μ := by
  obtain ⟨a, b, rfl⟩ := even_selfReverse hY hr
  refine ⟨a, ?_⟩
  have hI : γup μ * I = -(I * γup μ) := by
    simp only [γup, smul_mul_assoc, mul_smul_comm, γ_mul_I, smul_neg]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hI, smul_neg]
  module

/-- The magnetization carried by the electric current: `eJ = (e/m) J_conv + ∇·M` with
`M = (e/m) S`, a gyromagnetic ratio `e/m` (`g = 2`). -/
theorem gordon_charge {m ħ e : ℝ} (hm : m ≠ 0) {A : Spacetime → Spacetime} {ψ : Spacetime → STA}
    (h : DiracHestenesA m ħ e A ψ) (x : Spacetime) :
    ∃ D : Fin 4 → STA, (∀ μ, HasPartial ψ μ x (D μ)) ∧
      ∃ dM : Fin 4 → STA,
        (∀ μ, HasPartial (fun y => (e / m) • spinDensity ħ (ψ y)) μ x (dM μ)) ∧
        e • (ψ x * γ 0 * reverse (ψ x)) =
          (e / m) • convective ħ e (A x) (ψ x) D + divergence dM := by
  obtain ⟨D, hD, dS, hdS, hJ⟩ := gordon h x
  refine ⟨D, hD, fun μ => (e / m) • dS μ, fun μ φ => ?_, ?_⟩
  · simpa using (hdS μ φ).const_mul (e / m)
  · have : e • (ψ x * γ 0 * reverse (ψ x)) = (e / m) • (m • (ψ x * γ 0 * reverse (ψ x))) := by
      rw [smul_smul, div_mul_cancel₀ e hm]
    rw [this, hJ, smul_add, divergence, divergence]
    simp only [Fin.sum_univ_four, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add, smul_smul]
    module

/-- For a plane wave in a constant potential, `m J = α (p − eA₀)` with `α` the scalar part of
`ψ₀ψ̃₀`. (The statement concerns `m J` only; it does not compute `∇·S`.) -/
theorem gordon_planeWave {m ħ e : ℝ} (hħ : ħ ≠ 0) {ψ₀ : STA} {p A₀ : Spacetime} {α : ℝ}
    (h : DiracHestenesA m ħ e (fun _ => A₀) (planeWave ψ₀ p ħ))
    (hα : ψ₀ * reverse ψ₀ = α • (1 : STA)) :
    m • (ψ₀ * γ 0 * reverse ψ₀) = α • vec (p - e • A₀) := by
  have hev := (coupledWave_iff hħ ψ₀ p A₀).mp h
  rw [show m • (ψ₀ * γ 0 * reverse ψ₀) = (m • (ψ₀ * γ 0)) * reverse ψ₀ by rw [smul_mul_assoc],
    ← hev.2, mul_assoc, hα, mul_smul_comm, mul_one]

/-! ## The circulating charge -/

/-- **The loop moment of P1's charge.** Taking the classical loop moment `(e/2) r ∧ ṙ` (an input
from classical electrodynamics) of a charge `e` on the helix, it is
`(eħ/4m) iσ₃ = (e/2m) S`: a gyromagnetic ratio `e/2m`, `g = 1`. -/
theorem loop_moment {m ħ ω e : ℝ} (hm : m ≠ 0) (hħ : ħ ≠ 0) (hP3 : ω = 2 * m / ħ) (τ : ℝ) :
    (e / 2) • wedge (vec (radial ω τ) * γ 0) (vec (zitterVel ω τ - basis 0) * γ 0) =
      (e / (2 * m)) • ((ħ / 2) • (I * (γ 3 * γ 0))) := by
  rw [← zitter_spin hm hħ hP3 τ, smul_smul]
  congr 1
  field_simp

/-- **Half the Dirac moment.** For the same spin `S = (ħ/2) iσ₃`, the loop moment `(e/2m) S` is
half the Gordon magnetization `(e/m) S`; in magnitude `eħ/4m` against the Bohr magneton `eħ/2m`. -/
theorem loop_moment_half {m ħ ω e : ℝ} (hm : m ≠ 0) (hħ : ħ ≠ 0) (hP3 : ω = 2 * m / ħ) (τ : ℝ) :
    (e / 2) • wedge (vec (radial ω τ) * γ 0) (vec (zitterVel ω τ - basis 0) * γ 0) =
      (1 / 2 : ℝ) • ((e / m) • ((ħ / 2) • (I * (γ 3 * γ 0)))) ∧
    (e / 2) • wedge (vec (radial ω τ) * γ 0) (vec (zitterVel ω τ - basis 0) * γ 0) =
      (e * ħ / (4 * m)) • (I * (γ 3 * γ 0)) := by
  rw [loop_moment hm hħ hP3 τ]
  simp only [smul_smul]
  constructor
  · congr 1; field_simp
  · congr 1; field_simp; ring

/-- The two moments differ whenever there is a charge and a spin: the loop moment is not the
Gordon magnetization. -/
theorem loop_ne_gordon {m ħ e : ℝ} (hm : m ≠ 0) (hħ : ħ ≠ 0) (he : e ≠ 0) :
    (e / (2 * m)) • ((ħ / 2) • (I * (γ 3 * γ 0))) ≠ (e / m) • ((ħ / 2) • (I * (γ 3 * γ 0))) := by
  intro h
  rw [smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul] at h
  have hB : I * (γ 3 * γ 0) ≠ 0 := by rw [← B_eq_Iσ3]; exact B_ne_zero
  have := (smul_eq_zero.mp h).resolve_right hB
  field_simp at this
  have : e * ħ = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact he h1
  · exact hħ h1

/-! ## Every orbit has `g = 1` -/

/-- **The orbital gyromagnetic ratio is `e/2m` for every orbit.** For any relative position `r`
and velocity `ṙ` — any radius, any speed — the classical moment `(e/2) r ∧ ṙ` (an input from
classical electrodynamics) of a point charge is
`(e/2m)` times its angular momentum `m r ∧ ṙ`. -/
theorem orbital_moment {m : ℝ} (hm : m ≠ 0) (e : ℝ) (r v : STA) :
    (e / 2) • wedge r v = (e / (2 * m)) • (m • wedge r v) := by
  rw [smul_smul]; congr 1; field_simp

/-- **No orbit gives `g = 2`.** If a charge `e` of mass `m` carries the spin `S ≠ 0` as orbital
angular momentum `m r ∧ ṙ` (P5), its classical moment `(e/2) r ∧ ṙ` cannot be the Gordon
magnetization `(e/m) S` (from Dirac theory), whatever the radius and speed. So reading the
magnetization current `∇·S` as the flow of P1's circulating charge requires giving up P5 or the
classical moment formula for that charge. -/
theorem no_orbit_gives_g2 {m e : ℝ} (hm : m ≠ 0) (he : e ≠ 0) {S : STA} (hS : S ≠ 0) :
    ¬ ∃ r v : STA, m • wedge r v = S ∧ (e / 2) • wedge r v = (e / m) • S := by
  rintro ⟨r, v, hL, hM⟩
  rw [orbital_moment hm e r v, hL, ← sub_eq_zero, ← sub_smul] at hM
  have := (smul_eq_zero.mp hM).resolve_right hS
  field_simp at this
  exact he (by linarith)

end Zitter
