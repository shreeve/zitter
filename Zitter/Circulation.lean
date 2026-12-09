/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Aether

/-!
# Charge circulates twice as strongly as momentum

Two circulating flows are derived from the Dirac theory in this project:

* the **magnetization current** `(e/m)∇·S` of the Gordon decomposition (`gordon_charge`), the
  spin part of the electric current, with `S = (ħ/2)ψiσ₃ψ̃`;
* the **Belinfante flow** `½∇×s` (`belinfante_derived`, `belinfante_slice`), the spin part of the
  momentum density, with `s = (ħ/2)ψγ₃ψ̃`, whose orbital angular momentum is the spin `∫s`
  (`belinfante_angular_momentum`).

**The ratio is `2e/m`** (`gordon_twice_belinfante`). For a spinor field with no boost and
Takabayasi angle `β = 0` — values `ψ = q⁰ + q¹ iσ₁ + q²iσ₂ + q³iσ₃` (`pauli`), the Pauli spinors,
which describe an electron whose current is at rest in the chosen frame — the divergence of the
spin density is exactly twice the Belinfante momentum at every point:
`∇·S = 2 · ½∇×s` (`spinDensity_div`). So the spin part of the charge current is `2(e/m)` times
the spin part of the momentum flow. Its moment is therefore `(e/m)∫s`: `g = 2`.

**Charge carried with the momentum gives `g = 1`** (`moment_of_flow`). A current `κ` times the
spin-carrying flow `½∇×s` has moment `(κ/2)∫s`. If the charge moves with the momentum, `κ = e/m`
and the moment is `(e/2m)∫s`: `g = 1`, as for a point charge (`no_orbit_gives_g2`). Dirac's
`g = 2` needs `κ = 2e/m`: the charge's circulation is not the momentum's.

**What this says about Hestenes 2025.** Its eq. 188 puts the electron's momentum along the
charge's null velocity `u`, so the charge and the momentum circulate together; that is the case
`κ = e/m`. Its §VI.F reads `ρp = mρv − ∇·(ρS)` with the mass flowing along `v` and the charge
circulating; there only the charge circulates, but the spin is then the moment of the Belinfante
flow, not `m r ∧ ṙ` of the charge (P5).

**Scope.** The pointwise ratio `2` is proved for Pauli spinors (no boost, `β = 0`); for a boosted
spinor or `β ≠ 0`, `S = e^{Iβ} I (s ∧ J)/ρ` mixes in the current and `β`, and the two flows are
not proportional pointwise. The Dirac equation is not needed for the identity itself; it is what
makes `(e/m)∇·S` the magnetization current (`gordon_charge`) and `½∇×s` the Belinfante momentum
(`belinfante_derived`).
-/

noncomputable section

namespace Zitter

open CliffordAlgebra MeasureTheory Matrix

/-- A **Pauli spinor** `q⁰ + q¹ iσ₁ + q² iσ₂ + q³ iσ₃` (`iσ₁ = γ₃γ₂`, `iσ₂ = γ₁γ₃`,
`iσ₃ = γ₂γ₁`): an even element commuting with `γ₀`, a spatial rotor times a density, with
Takabayasi angle `0`. -/
def pauli (q : Fin 4 → ℝ) : STA :=
  q 0 • (1 : STA) + q 1 • (γ 3 * γ 2) + q 2 • (γ 1 * γ 3) + q 3 • (γ 2 * γ 1)

theorem reverse_pauli (q : Fin 4 → ℝ) :
    reverse (pauli q) =
      q 0 • (1 : STA) - q 1 • (γ 3 * γ 2) - q 2 • (γ 1 * γ 3) - q 3 • (γ 2 * γ 1) := by
  simp only [pauli, map_add, map_smul, reverse.map_mul, reverse_γ, reverse.map_one]
  sta_norm
  match_scalars <;> ring

/-- Pauli spinors commute with `γ₀` (certifies the definition of `pauli`; not used below). -/
theorem pauli_comm_γ0 (q : Fin 4 → ℝ) : pauli q * γ 0 = γ 0 * pauli q := by
  simp only [pauli]
  sta_norm

/-- Their current `ψγ₀ψ̃` is `ρ γ₀`: at rest (certifies the module doc; not used below). -/
theorem pauli_current (q : Fin 4 → ℝ) :
    pauli q * γ 0 * reverse (pauli q) = (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) • γ 0 := by
  rw [reverse_pauli]
  simp only [pauli]
  sta_norm
  match_scalars <;> ring

/-- Their `ψψ̃` is the scalar `ρ`: Takabayasi angle `0` (certifies the module doc; not used
below). -/
theorem pauli_takabayasi (q : Fin 4 → ℝ) :
    pauli q * reverse (pauli q) = (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) • (1 : STA) := by
  rw [reverse_pauli]
  simp only [pauli]
  sta_norm
  match_scalars <;> ring

/-! ## The spin density and the spin vector of a Pauli field -/

/-- The derivative of `ψγ₃ψ̃` in terms of `q` and its derivative `d`: a spatial vector. -/
def pauliSpinDeriv (q d : Fin 4 → ℝ) : Spacetime :=
  ![0, 2 * (q 1 * d 3 + q 3 * d 1 - q 0 * d 2 - q 2 * d 0),
    2 * (q 0 * d 1 + q 1 * d 0 + q 2 * d 3 + q 3 * d 2),
    2 * (q 0 * d 0 - q 1 * d 1 - q 2 * d 2 + q 3 * d 3)]

theorem pauli_dspin_core (q d : Fin 4 → ℝ) :
    pauli d * γ 3 * reverse (pauli q) + pauli q * γ 3 * reverse (pauli d) =
      vec (pauliSpinDeriv q d) := by
  rw [reverse_pauli, reverse_pauli]
  simp only [pauli, pauliSpinDeriv, vec_eq]
  simp only [Fin.isValue, cons_val_zero, zero_smul, cons_val_one, zero_add, cons_val]
  sta_norm
  match_scalars <;> ring

/-- For Pauli spinors the derivative of the spin density is `I (∂s) γ₀`. -/
theorem pauli_dS_core (q d : Fin 4 → ℝ) :
    gordonX (pauli d) (pauli q) - reverse (gordonX (pauli d) (pauli q)) =
      I * ((pauli d * γ 3 * reverse (pauli q) + pauli q * γ 3 * reverse (pauli d)) * γ 0) := by
  simp only [gordonX, reverse.map_mul, reverse_reverse, reverse_B]
  rw [reverse_pauli, reverse_pauli]
  simp only [pauli, B, I]
  sta_norm
  match_scalars <;> ring

/-- `∇·(I s γ₀) = ∇×s` for a spatial vector field `s` with derivatives `w μ = ∂_μ s`. -/
theorem div_I_γ0 (w : Fin 4 → Spacetime) (hw : ∀ μ, w μ 0 = 0) :
    divergence (fun μ => I * (vec (w μ) * γ 0)) = vec (spatialCurl w) := by
  simp only [divergence, spatialCurl, vec_eq, Fin.sum_univ_four, γup, η, I, hw]
  simp only [one_div, Fin.isValue, cons_val_zero, one_smul, zero_smul, zero_add, cons_val_one,
      neg_smul, neg_mul, mul_neg, sub_neg_eq_add, cons_val, smul_add, smul_neg]
  sta_norm
  match_scalars <;> ring

/-- The partial derivatives of `q` at `x`, `d μ i = ∂_μ qⁱ`. -/
def pauliPartials (q : Spacetime → Fin 4 → ℝ) (x : Spacetime) (μ : Fin 4) : Fin 4 → ℝ :=
  fun i => fderiv ℝ (fun z => q z i) x (basis μ)

/-- A differentiable Pauli field has partial derivatives `pauli (∂_μ q)`. -/
theorem hasPartial_pauli {q : Spacetime → Fin 4 → ℝ} (hq : ∀ i, Differentiable ℝ fun z => q z i)
    (x : Spacetime) (μ : Fin 4) :
    HasPartial (fun z => pauli (q z)) μ x (pauli (pauliPartials q x μ)) := by
  rw [hasPartial_iff]
  have h : ∀ i, HasDerivAt (fun t : ℝ => q (x + t • basis μ) i) (pauliPartials q x μ i) 0 :=
    fun i => hasDerivAt_partial_fderiv (hq i) x μ
  simp only [pauli]
  exact ((((h 0).smul_const (1 : STA)).add ((h 1).smul_const _)).add
    ((h 2).smul_const _)).add ((h 3).smul_const _)

/-- **`∇·S = ∇×s` for a Pauli field.** With `dS μ` the partial derivatives of the spin density
and `v μ = ∂_μ s` those of the spin vector, `∇·S` is the spatial curl of `s`. -/
theorem spinDensity_div {q : Spacetime → Fin 4 → ℝ} (hq : ∀ i, Differentiable ℝ fun z => q z i)
    (ħ : ℝ) (x : Spacetime) :
    (∀ μ, HasPartial (fun z => spinVec ħ (pauli (q z))) μ x
      (vec ((ħ / 2) • pauliSpinDeriv (q x) (pauliPartials q x μ)))) ∧
    divergence (fun μ => (ħ / 2) • (gordonX (pauli (pauliPartials q x μ)) (pauli (q x)) -
        reverse (gordonX (pauli (pauliPartials q x μ)) (pauli (q x))))) =
      vec (spatialCurl fun μ => (ħ / 2) • pauliSpinDeriv (q x) (pauliPartials q x μ)) := by
  refine ⟨fun μ => ?_, ?_⟩
  · have h := hasPartial_spinVec (hasPartial_pauli hq x μ) ħ
    rwa [dspin, pauli_dspin_core, ← map_smul] at h
  · rw [← div_I_γ0 _ (fun μ => by simp [pauliSpinDeriv])]
    congr 1
    funext μ
    rw [pauli_dS_core, pauli_dspin_core, map_smul, smul_mul_assoc, mul_smul_comm]

/-- **The magnetization current is twice the Belinfante momentum.** For a differentiable Pauli
field, at every point, the divergence `∇·S` of the spin density (Gordon's spin term) is twice the
momentum density `½∇×s` that the Belinfante tensor adds to Tetrode's. So the spin part of the
charge current, `(e/m)∇·S`, is `2(e/m)` times the spin part of the momentum flow. For `m ≠ 0`; at
`m = 0` both sides are `0` (`e/0 = 0`), and the content is `∇·S = ∇×s` (`spinDensity_div`). -/
theorem gordon_twice_belinfante {q : Spacetime → Fin 4 → ℝ}
    (hq : ∀ i, Differentiable ℝ fun z => q z i) (ħ e m : ℝ) (a x : Spacetime) :
    let ψx := pauli (q x)
    let D := fun μ => pauli (pauliPartials q x μ)
    (∀ μ, HasPartial (fun z => pauli (q z)) μ x (D μ)) ∧
    (∀ μ, HasPartial (fun z => spinDensity ħ (pauli (q z))) μ x
      ((ħ / 2) • (gordonX (D μ) ψx - reverse (gordonX (D μ) ψx)))) ∧
    (e / m) • divergence (fun μ => (ħ / 2) • (gordonX (D μ) ψx - reverse (gordonX (D μ) ψx))) =
      (2 * e / m) • (adjoint (belinfanteT ħ e a ψx D) 0 - adjoint (tetrode ħ e a ψx D) 0) := by
  intro ψx D
  refine ⟨hasPartial_pauli hq x, fun μ => hasPartial_spinDensity (hasPartial_pauli hq x μ) ħ, ?_⟩
  obtain ⟨hv, hdiv⟩ := spinDensity_div hq ħ x
  have hds : ∀ μ, dspin ħ ψx (D μ) =
      vec ((ħ / 2) • pauliSpinDeriv (q x) (pauliPartials q x μ)) := fun μ => by
    simp only [dspin, ψx, D, pauli_dspin_core, map_smul]
  have hB : belinfanteT ħ e a ψx D = fun ν => tetrode ħ e a ψx D ν +
      improvement (I * wedgeSum fun μ =>
        vec ((ħ / 2) • pauliSpinDeriv (q x) (pauliPartials q x μ))) ν := by
    funext ν; simp only [belinfanteT, hds]
  rw [hdiv, hB, adjoint_add, add_sub_cancel_left, improvement_momentum, smul_smul]
  congr 1
  ring

/-! ## The moment of a current carried by the spin flow -/

/-- **The moment of a current proportional to the spin flow.** If the current is `κ` times the
Belinfante flow `½∇×s` (whose orbital angular momentum is `∫s`), its magnetic moment
`½∫ x × j` is `(κ/2)∫s`. Charge riding with the momentum (`κ = e/m`) gives `(e/2m)∫s`, `g = 1`;
the Gordon current (`κ = 2e/m`, `gordon_twice_belinfante`) gives `(e/m)∫s`, `g = 2`. -/
theorem moment_of_flow {s : Space → Space} (hs : ∀ i, ContDiff ℝ 1 fun x => s x i)
    (hc : ∀ i, HasCompactSupport fun x => s x i) (κ : ℝ) (i : Fin 3) :
    (1 / 2 : ℝ) * ∫ x, (x ⨯₃ (κ • ((1 / 2 : ℝ) • curl3 s x))) i = (κ / 2) * ∫ x, s x i := by
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [integral_const_mul, integral_const_mul, integral_cross_curl hs hc]
  ring

/-- **Charge carried with the momentum gives `g = 1`.** With `κ = e/m` the moment is `(e/2m)`
times the spin. -/
theorem comoving_charge_g1 {s : Space → Space} (hs : ∀ i, ContDiff ℝ 1 fun x => s x i)
    (hc : ∀ i, HasCompactSupport fun x => s x i) (e m : ℝ) (i : Fin 3) :
    (1 / 2 : ℝ) * ∫ x, (x ⨯₃ ((e / m) • ((1 / 2 : ℝ) • curl3 s x))) i =
      (e / (2 * m)) * ∫ x, s x i := by
  rw [moment_of_flow hs hc]; congr 1; ring

/-- The two moments `(e/2m) L` and `(2e/2m) L` differ whenever `e, m, L ≠ 0`. This is real
arithmetic in `e, m, L`; `comoving_ne_gordon_flow` states it for the flows of `moment_of_flow`. -/
theorem comoving_ne_gordon {e m : ℝ} (he : e ≠ 0) (hm : m ≠ 0) {L : ℝ} (hL : L ≠ 0) :
    (e / m / 2) * L ≠ (2 * e / m / 2) * L := by
  intro h
  have : (e / m / 2 - 2 * e / m / 2) * L = 0 := by rw [sub_mul, h, sub_self]
  rcases mul_eq_zero.mp this with h1 | h1
  · field_simp at h1; exact he (by linarith)
  · exact hL h1

/-- **The two flows have different moments.** For a spin field `s` with `∫sᵢ ≠ 0`, the moment of
the current `(e/m)·½∇×s` (charge with the momentum) differs from that of `(2e/m)·½∇×s` (Gordon). -/
theorem comoving_ne_gordon_flow {s : Space → Space} (hs : ∀ i, ContDiff ℝ 1 fun x => s x i)
    (hc : ∀ i, HasCompactSupport fun x => s x i) {e m : ℝ} (he : e ≠ 0) (hm : m ≠ 0) (i : Fin 3)
    (hL : ∫ x, s x i ≠ 0) :
    (1 / 2 : ℝ) * ∫ x, (x ⨯₃ ((e / m) • ((1 / 2 : ℝ) • curl3 s x))) i ≠
      (1 / 2 : ℝ) * ∫ x, (x ⨯₃ ((2 * e / m) • ((1 / 2 : ℝ) • curl3 s x))) i := by
  rw [moment_of_flow hs hc, moment_of_flow hs hc]
  exact comoving_ne_gordon he hm hL

/-! ## Non-vacuity -/

/-- The Pauli field `ψ = 1 + x¹ iσ₁`. -/
def twistField (z : Spacetime) : Fin 4 → ℝ := ![1, z 1, 0, 0]

theorem twistField_diff (i : Fin 4) : Differentiable ℝ fun z => twistField z i := by
  fin_cases i <;> simp only [twistField, Fin.isValue, Fin.zero_eta, cons_val_zero,
      differentiable_const, Fin.mk_one, cons_val_one, Fin.reduceFinMk, cons_val]
  fun_prop

/-- **The identity is not vacuous.** For `ψ = 1 + x¹ iσ₁` at the origin both sides are
`vec (0, 0, 0, ħ)`, nonzero when `ħ ≠ 0`: the spin varies along `x¹` and both flows circulate. -/
theorem twistField_curl (ħ : ℝ) :
    vec (spatialCurl fun μ => (ħ / 2) • pauliSpinDeriv (twistField 0)
      (pauliPartials twistField 0 μ)) = vec ![0, 0, 0, ħ] := by
  have h1 : (fun z : Spacetime => twistField z 1) = fun z => z 1 := by
    funext z; simp [twistField]
  have hp : ∀ μ i, pauliPartials twistField 0 μ i = if μ = 1 ∧ i = 1 then 1 else 0 := by
    intro μ i
    by_cases hi : i = 1
    · subst hi
      simp only [pauliPartials, h1, (hasFDerivAt_apply 1 (0 : Spacetime)).fderiv]
      fin_cases μ <;> simp [basis]
    · have hc : (fun z : Spacetime => twistField z i) = fun _ => twistField 0 i := by
        funext z; fin_cases i <;> simp_all [twistField]
      simp [pauliPartials, hc, hi]
  congr 1
  ext k
  fin_cases k <;> simp [spatialCurl, pauliSpinDeriv, hp, twistField]

end Zitter
