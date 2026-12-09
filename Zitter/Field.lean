/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Covariance
import Zitter.Finite

/-!
# The zitter electron in an electromagnetic field

## Postulate P4: rotor coupling

The electromagnetic field is a bivector `F` (with `F̃ = −F`), evaluated along the worldline. The
electron's frame rotor obeys Hestenes' rotor equation

  `Ṙ = (e/2m) F R − (ω/2) R B`.

The field acts on the left (in spacetime); the zitter rotation acts on the right (in the body
frame, about the spin plane `B = iσ₃`). With `F = 0` this is exactly P2 (`zitterInField_free`).

## What is proved

From P4 alone, with no further assumption:

* `field_velocity` — the velocity `v = Rγ₀R̃` obeys the **Lorentz force** law `v̇ = (e/m) F·v`;
  `dotV_electric`, `dotV_magnetic_rest`, `dotV_magnetic_moving` check it is the familiar force.
* `field_spinVector`, `field_spinBivector` — the spin vector `s = Rγ₃R̃` and spin bivector
  `S = RBR̃` precess by the **same** law, `ṡ = (e/m) F·s`. The zitter rotation affects neither.
* `bmt_iff_g_eq_two` — the Bargmann–Michel–Telegdi equation with gyromagnetic ratio `g` agrees
  with that law for every field and spin **exactly when `g = 2`**.

So `g = 2` is a consequence of the form of P4, not of Dirac's equation: P4 postulates one rotor
for both velocity and spin, and the Lorentz force then fixes the coupling `e/2m` for both. Dirac's
equation reaches `g = 2` by its own route, the Gordon magnetization `(e/m) S` (`gordon_charge`).

Here `F·a` is the commutator product `½(Fa − aF)`, which for a bivector `F` and vector `a` is
the vector `F·a`.
-/

noncomputable section

namespace Zitter

open CliffordAlgebra Real

/-- The commutator product `F·a = ½(Fa − aF)`. -/
def dotV (F a : STA) : STA := (1 / 2 : ℝ) • (F * a - a * F)

theorem dotV_smul (c : ℝ) (F a : STA) : dotV (c • F) a = c • dotV F a := by
  simp only [dotV, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_comm c]

/-! ## Conjugation along a rotor curve -/

/-- If `Ṙ = ½ΩR + ½RΛ` with `Ω̃ = −Ω`, `Λ̃ = −Λ`, then
`d/dτ (R a R̃) = Ω·(R a R̃) + R (Λ·a) R̃`. -/
theorem hasDerivAt_conj {R : ℝ → STA} {Ω Λ : STA} {τ : ℝ} (hΩ : reverse Ω = -Ω)
    (hΛ : reverse Λ = -Λ)
    (hR : HasDerivAt R ((1 / 2 : ℝ) • (Ω * R τ) + (1 / 2 : ℝ) • (R τ * Λ)) τ) (a : STA) :
    HasDerivAt (fun t => R t * a * reverse (R t))
      (dotV Ω (R τ * a * reverse (R τ)) + R τ * dotV Λ a * reverse (R τ)) τ := by
  have h := HasDerivAt.sta_mul (HasDerivAt.sta_mul hR (hasDerivAt_const τ a))
    (HasDerivAt.sta_reverse hR)
  convert h using 1
  simp only [dotV, map_add, map_smul, reverse.map_mul, hΩ, hΛ, mul_zero, zero_add, mul_add,
    add_mul, mul_sub, sub_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, mul_assoc,
    smul_sub, smul_neg]
  module

/-! ## Postulate P4 -/

/-- **P4.** The frame rotor `R` of an electron of charge `e`, mass `m` and zitter frequency `ω`
in the field `F` obeys `Ṙ = (e/2m) F R − (ω/2) R B`. -/
def ZitterInField (e m ω : ℝ) (F R : ℝ → STA) : Prop :=
  ∀ τ, HasDerivAt R ((e / (2 * m)) • (F τ * R τ) - (ω / 2) • (R τ * B)) τ

theorem hasDerivAt_rotor_lin (κ τ : ℝ) :
    HasDerivAt (fun t => rotor (κ * t)) (-(κ / 2) • (rotor (κ * τ) * B)) τ := by
  have h1 : HasDerivAt (fun t : ℝ => κ * t / 2) (κ / 2) τ := by
    simpa using ((hasDerivAt_id' τ).const_mul κ).div_const 2
  have h := (h1.cos.smul_const (1 : STA)).sub (h1.sin.smul_const B)
  have hf : (fun t => rotor (κ * t)) =
      (fun y => cos (κ * y / 2) • (1 : STA)) - fun y => sin (κ * y / 2) • B := by
    funext t; simp [rotor]
  rw [hf]
  convert h using 1
  simp only [rotor, sub_mul, smul_mul_assoc, one_mul, B_mul_B, smul_neg, sub_neg_eq_add,
    smul_add]
  module

theorem rotor_comm_B (θ : ℝ) : B * rotor θ = rotor θ * B := by
  simp only [rotor, B]; sta_norm; abel

/-- With no field, P4 is solved by the free zitter rotor of P2. -/
theorem zitterInField_free (e m ω : ℝ) :
    ZitterInField e m ω (fun _ => 0) (fun t => rotor (ω * t)) := by
  intro τ
  convert hasDerivAt_rotor_lin ω τ using 1
  simp only [zero_mul, smul_zero, zero_sub, neg_smul]

/-- In a constant magnetic field `b iσ₃` along the spin axis, P4 is solved exactly by a zitter
rotor whose frequency is shifted from `ω` to `ω − eb/m`. -/
theorem zitterInField_magnetic {e m : ℝ} (hm : m ≠ 0) (ω b : ℝ) :
    ZitterInField e m ω (fun _ => b • B) (fun t => rotor ((ω - e * b / m) * t)) := by
  intro τ
  convert hasDerivAt_rotor_lin (ω - e * b / m) τ using 1
  simp only [smul_mul_assoc, rotor_comm_B]
  match_scalars
  field_simp
  ring

/-- **Zeeman shift.** With `ω = 2m/ħ`, the rest energy read from the rotor phase frequency,
`E = ħ · (ω − eb/m)/2`, is `m − (eħ/2m) b`: the Zeeman energy of a magnetic moment of one Bohr
magneton `eħ/2m`, i.e. `g = 2`. (Reading `ħ × phase frequency` as energy is the plane-wave
relation `E = p₀` of `restFrame_zitter`.) -/
theorem zeeman_shift {e m ħ ω : ℝ} (hm : m ≠ 0) (hħ : ħ ≠ 0) (hP3 : ω = 2 * m / ħ) (b : ℝ) :
    ħ * ((ω - e * b / m) / 2) = m - (e * ħ / (2 * m)) * b := by
  rw [hP3]; field_simp

theorem B_ne_zero : B ≠ 0 := by
  intro h
  have := B_mul_B
  rw [h, zero_mul, eq_comm, neg_eq_zero] at this
  exact one_ne_zero this

/-- P4 is not vacuous: a non-rotating frame does not solve it when `ω ≠ 0`. -/
theorem zitterInField_nontrivial (e m : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    ¬ ZitterInField e m ω (fun _ => 0) (fun _ => 1) := by
  intro h
  have h0 := (h 0).unique (hasDerivAt_const 0 (1 : STA))
  simp only [zero_mul, smul_zero, one_mul, zero_sub, neg_eq_zero, smul_eq_zero] at h0
  rcases h0 with h0 | h0
  · exact hω (by linarith)
  · exact B_ne_zero h0

/-- P4 in the form `Ṙ = ½ΩR + ½RΛ` with `Ω = (e/m)F`, `Λ = −ωB`. -/
theorem ZitterInField.split {e m ω : ℝ} {F R : ℝ → STA} (h : ZitterInField e m ω F R) (τ : ℝ) :
    HasDerivAt R ((1 / 2 : ℝ) • ((e / m) • F τ * R τ) + (1 / 2 : ℝ) • (R τ * (-ω • B))) τ := by
  convert h τ using 1
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, neg_smul, mul_neg, smul_neg]
  match_scalars <;> ring

theorem reverse_ωB (ω : ℝ) : reverse (-ω • B) = -(-ω • B) := by
  rw [map_smul, reverse_B, smul_neg]

theorem reverse_eF {e m : ℝ} {F : STA} (hF : reverse F = -F) :
    reverse ((e / m) • F) = -((e / m) • F) := by rw [map_smul, hF, smul_neg]

/-- A frame vector `a` that commutes with the spin plane is untouched by the zitter rotation. -/
theorem field_conj {e m ω : ℝ} {F R : ℝ → STA} (hF : ∀ t, reverse (F t) = -F t)
    (h : ZitterInField e m ω F R) (τ : ℝ) {a : STA} (ha : B * a = a * B) :
    HasDerivAt (fun t => R t * a * reverse (R t))
      ((e / m) • dotV (F τ) (R τ * a * reverse (R τ))) τ := by
  have hd := hasDerivAt_conj (reverse_eF (e := e) (m := m) (hF τ)) (reverse_ωB ω) (h.split τ) a
  have hz : dotV (-ω • B) a = 0 := by simp only [dotV, smul_mul_assoc, mul_smul_comm, ha, sub_self,
    smul_zero]
  rw [hz, mul_zero, zero_mul, add_zero, dotV_smul] at hd
  exact hd

theorem B_comm_γ0 : B * γ 0 = γ 0 * B := by simp only [B]; sta_norm
theorem B_comm_γ3 : B * γ 3 = γ 3 * B := by simp only [B]; sta_norm

/-! ## Lorentz force and spin precession -/

/-- **Lorentz force.** Under P4 the centre velocity `v = Rγ₀R̃` obeys `v̇ = (e/m) F·v`. -/
theorem field_velocity {e m ω : ℝ} {F R : ℝ → STA} (hR : ∀ t, R t ∈ spinGroup Q)
    (hF : ∀ t, reverse (F t) = -F t) (h : ZitterInField e m ω F R) (τ : ℝ) :
    ∃ v', HasDerivAt (fun t => lorentz (hR t) (basis 0)) v' τ ∧
      vec v' = (e / m) • dotV (F τ) (vec (lorentz (hR τ) (basis 0))) := by
  have hd := field_conj hF h τ B_comm_γ0
  simp only [← show ∀ t, vec (lorentz (hR t) (basis 0)) = R t * γ 0 * reverse (R t) from
    fun t => vec_lorentz (hR t) _] at hd
  exact exists_hasDerivAt_of_vec hd

/-- **Spin precession with `g = 2`.** Under P4 the spin vector `s = Rγ₃R̃` obeys the same law as
the velocity: `ṡ = (e/m) F·s`. -/
theorem field_spinVector {e m ω : ℝ} {F R : ℝ → STA} (hR : ∀ t, R t ∈ spinGroup Q)
    (hF : ∀ t, reverse (F t) = -F t) (h : ZitterInField e m ω F R) (τ : ℝ) :
    ∃ s', HasDerivAt (fun t => lorentz (hR t) (basis 3)) s' τ ∧
      vec s' = (e / m) • dotV (F τ) (vec (lorentz (hR τ) (basis 3))) := by
  have hd := field_conj hF h τ B_comm_γ3
  simp only [← show ∀ t, vec (lorentz (hR t) (basis 3)) = R t * γ 3 * reverse (R t) from
    fun t => vec_lorentz (hR t) _] at hd
  exact exists_hasDerivAt_of_vec hd

/-- The spin bivector `S = (ħ/2) R B R̃` obeys `Ṡ = (e/m) F × S`. -/
theorem field_spinBivector {e m ω : ℝ} {F R : ℝ → STA} (hF : ∀ t, reverse (F t) = -F t)
    (h : ZitterInField e m ω F R) (ħ τ : ℝ) :
    HasDerivAt (fun t => (ħ / 2) • (R t * B * reverse (R t)))
      ((e / m) • dotV (F τ) ((ħ / 2) • (R τ * B * reverse (R τ)))) τ := by
  have hd := (field_conj hF h τ rfl).const_smul (ħ / 2)
  convert hd using 1
  simp only [dotV, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
  congr 2 <;> ring_nf

/-! ## It is the familiar force -/

/-- An electric field `E σ₁` pushes a charge at rest along `γ₁`. -/
theorem dotV_electric (E : ℝ) : dotV (E • (γ 1 * γ 0)) (γ 0) = E • γ 1 := by
  simp only [dotV]; sta_norm; module

/-- A magnetic field `b iσ₃` (along `γ₃`) exerts no force on a charge at rest… -/
theorem dotV_magnetic_rest (b : ℝ) : dotV (b • B) (γ 0) = 0 := by
  simp only [dotV, B]; sta_norm; abel

/-- …and turns a charge moving along `γ₁` toward `−γ₂` (the `v × B` force). -/
theorem dotV_magnetic_moving (b : ℝ) : dotV (b • B) (γ 1) = -b • γ 2 := by
  simp only [dotV, B]; sta_norm; module

/-- A spin along the magnetic field does not precess… -/
theorem dotV_magnetic_spin_parallel (b : ℝ) : dotV (b • B) (γ 3) = 0 := by
  simp only [dotV, B]; sta_norm; abel

/-- …while a spin along `γ₃` in a field `b iσ₁` (along `γ₁`) turns toward `γ₂` at rate `b`. -/
theorem dotV_magnetic_spin_transverse (b : ℝ) : dotV (b • (I * (γ 1 * γ 0))) (γ 3) = b • γ 2 := by
  simp only [dotV, I]; sta_norm; module

/-! ## `g = 2` -/

/-- The Bargmann–Michel–Telegdi spin equation for uniform fields with gyromagnetic ratio `g`:
`ṡ = (e/m)[(g/2) F·s + (g/2 − 1) (s·(F·v)) v]`, where `Fv` is the vector `F·v`. -/
def bmt (g e m : ℝ) (F : STA) (v s Fv : Spacetime) : STA :=
  ((g / 2) * (e / m)) • dotV F (vec s) + ((g / 2 - 1) * (e / m) * mdot s Fv) • vec v

/-- **`g = 2`.** The BMT equation agrees with the rotor law `ṡ = (e/m) F·s` of P4 for every field,
velocity and spin exactly when `g = 2`. -/
theorem bmt_iff_g_eq_two {g e m : ℝ} (he : e ≠ 0) (hm : m ≠ 0) :
    (∀ (F : STA) (v s Fv : Spacetime), vec Fv = dotV F (vec v) →
      bmt g e m F v s Fv = (e / m) • dotV F (vec s)) ↔ g = 2 := by
  constructor
  · intro h
    have hFv : vec 0 = dotV (I * (γ 1 * γ 0)) (vec (basis 0)) := by
      rw [map_zero, show vec (basis 0) = γ 0 from rfl]
      simp only [dotV, I]; sta_norm; abel
    have h1 := h _ _ (basis 3) _ hFv
    rw [bmt, show vec (basis 3) = γ 3 from rfl] at h1
    have h2 := dotV_magnetic_spin_transverse 1
    rw [one_smul, one_smul] at h2
    rw [h2] at h1
    have h3 : ((g / 2) * (e / m) - e / m) • γ 2 = 0 := by
      have : mdot (basis 3) 0 = 0 := by simp [mdot]
      rw [this, mul_zero, zero_smul, add_zero] at h1
      rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.mp h3 with h4 | h4
    · have : e / m ≠ 0 := div_ne_zero he hm
      have : (g / 2 - 1) * (e / m) = 0 := by linarith
      rcases mul_eq_zero.mp this with h5 | h5
      · linarith
      · contradiction
    · exact absurd h4 (γ_ne_zero 2)
  · rintro rfl F v s Fv _
    simp [bmt]

end Zitter
