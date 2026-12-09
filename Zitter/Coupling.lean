/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Canonical

/-!
# Minimal coupling and local gauge invariance

With an electromagnetic potential `A`, the matrix Dirac equation and the Dirac–Hestenes equation
become

  `iħ γ̂^μ ∂_μ Ψ − e γ̂^μ A_μ Ψ = m Ψ`  and  `∇ψ iσ₃ ħ − e A ψ = m ψ γ₀`,

and they are still the same equation (`diracMatrixA_iff`). With `A = 0` they are the free ones
(`diracHestenesA_zero`).

* **Local gauge covariance.** For any `χ(x)` with partial derivatives, `ψ ↦ ψ R(χ)` together with
  `A ↦ A + (ħ/2e) ∇χ` maps solutions to solutions (`diracHestenesA_gauge`); in matrix language
  `Ψ ↦ e^{−iχ/2} Ψ` (`diracMatrixA_gauge`). Only the partial derivatives of `χ` are assumed.
  The added potential is the gradient `∇χ`; for twice continuously differentiable `χ` its curl
  vanishes, so `F = ∇∧A` is unchanged (`hasCurl_gauge`, `gauge_keeps_field` in `Torque.lean`).
* **The zitter rotation can be gauged away.** The gauge `χ = −2m x⁰/ħ` turns the free rest-frame
  solution `R(2m x⁰/ħ)` into the constant spinor `1`, solving the coupled equation in the constant
  potential `A = −(m/e) γ₀`, whose field is zero (`zitter_gauged_away`). The constant spinor does
  not solve the free equation: the "rotation" was moved into the potential.
* **What is gauge invariant.** For a plane wave `S R(2p·x/ħ)` in a constant potential `A₀`, the
  equation holds exactly when the kinetic momentum is `p − eA₀ = m v` (`coupledWave_spin_iff`). The
  covariant frequency `2(p − eA₀)·v/ħ` is always `2m/ħ` (`covariant_frequency`), while the phase
  rate `2p·v/ħ` of the same physical situation can be any real number
  (`phase_frequency_arbitrary`). So the zitter frequency is a statement about the covariant
  derivative, not about the phase of `ψ`.
* **No gauge-invariant charge position.** No gauge-invariant function of `ψ` determines
  `ψγ₁ψ̃`, the direction from the helix axis to P1's charge (`no_gaugeInvariant_offset`); in
  particular the current, spin axis and spin bivector do not (`observables_dont_fix_offset`).
-/

noncomputable section

namespace Zitter

open CliffordAlgebra Real

/-! ## Derivatives -/

/-- Weak and ordinary partial derivatives agree in the finite-dimensional algebra. -/
theorem hasPartial_iff {ψ : Spacetime → STA} {μ : Fin 4} {x : Spacetime} {D : STA} :
    HasPartial ψ μ x D ↔ HasDerivAt (fun t : ℝ => ψ (x + t • basis μ)) D 0 :=
  ⟨fun h => hasDerivAt_of_dual h, fun h φ =>
    (LinearMap.toContinuousLinearMap φ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h⟩

theorem HasDerivAt.rotor_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => rotor (f s)) (-(f' / 2) • (rotor (f t) * B)) t := by
  have h1 : HasDerivAt (fun s => f s / 2) (f' / 2) t := hf.div_const 2
  have h := (h1.cos.smul_const (1 : STA)).sub (h1.sin.smul_const B)
  convert h using 1
  · funext s; simp only [Pi.sub_apply, rotor]
  · simp only [rotor, sub_mul, smul_mul_assoc, one_mul, B_mul_B, smul_neg, sub_neg_eq_add,
      smul_add]
    module

/-! ## The coupled equations -/

/-- The Dirac–Hestenes equation with potential `A`: `∇ψ iσ₃ ħ − e A ψ = m ψ γ₀`. -/
def DiracHestenesA (m ħ e : ℝ) (A : Spacetime → Spacetime) (ψ : Spacetime → STA) : Prop :=
  (∀ x, ψ x ∈ even Q) ∧
    ∀ x, ∃ D : Fin 4 → STA, (∀ μ, HasPartial ψ μ x (D μ)) ∧
      ħ • ((∑ μ, γup μ * D μ) * B) - e • (vec (A x) * ψ x) = m • (ψ x * γ 0)

theorem diracHestenesA_zero (m ħ e : ℝ) (ψ : Spacetime → STA) :
    DiracHestenesA m ħ e (fun _ => 0) ψ ↔ DiracHestenes m ħ ψ := by
  simp [DiracHestenesA, DiracHestenes]

/-- The matrix Dirac equation with potential `A`: `iħ γ̂^μ ∂_μ Ψ − e γ̂^μ A_μ Ψ = m Ψ`. Since
`γ̂^μ A_μ = γ̂_μ A^μ`, the potential enters through its components `A^μ`. -/
def DiracMatrixA (m ħ e : ℝ) (A : Spacetime → Spacetime) (Ψ : Spacetime → (Fin 4 → ℂ)) : Prop :=
  ∀ x, ∃ D : Fin 4 → (Fin 4 → ℂ), (∀ μ, HasDerivAt (fun t : ℝ => Ψ (x + t • basis μ)) (D μ) 0) ∧
    Complex.I • ħ • ∑ μ, (γhatUp μ).mulVec (D μ) - e • ∑ μ, A x μ • (γhat μ).mulVec (Ψ x) =
      m • Ψ x

/-- `γ̂_μ A^μ Ψ` corresponds to `A ψ γ₀`. -/
theorem toSTA_slash (a : Spacetime) (Ψ : Fin 4 → ℂ) :
    toSTA (∑ μ, a μ • (γhat μ).mulVec Ψ) = vec a * toSTA Ψ * γ 0 := by
  rw [map_sum]
  simp only [map_smul, toSTA_γhat, Fin.sum_univ_four, vec_eq, add_mul, smul_mul_assoc]

/-- **The coupled matrix equation is the coupled Dirac–Hestenes equation.** -/
theorem diracMatrixA_iff (m ħ e : ℝ) (A : Spacetime → Spacetime) (Ψ : Spacetime → (Fin 4 → ℂ)) :
    DiracMatrixA m ħ e A Ψ ↔ DiracHestenesA m ħ e A (fun x => toSTA (Ψ x)) := by
  constructor
  · intro h
    refine ⟨fun x => toSTA_mem_even _, fun x => ?_⟩
    obtain ⟨D, hD, heq⟩ := h x
    refine ⟨fun μ => toSTA (D μ), fun μ => hasPartial_toSTA (hD μ), ?_⟩
    have := congrArg (· * γ 0) (congrArg toSTA heq)
    simp only [map_sub, toSTA_diracOp, map_smul, toSTA_slash, sub_mul, smul_mul_assoc, mul_assoc,
      γ0_mul_γ0, mul_one] at this
    simpa only [smul_mul_assoc, mul_assoc] using this
  · rintro ⟨-, h⟩ x
    obtain ⟨D, hD, heq⟩ := h x
    refine ⟨fun μ => fromSTA (D μ), fun μ => hasDerivAt_of_hasPartial (hD μ), ?_⟩
    have hD' : ∀ μ, toSTA (fromSTA (D μ)) = D μ := fun μ =>
      (hasPartial_toSTA (hasDerivAt_of_hasPartial (hD μ))).unique (hD μ)
    apply toSTA_injective
    rw [map_sub, toSTA_diracOp, map_smul, map_smul, toSTA_slash]
    simp only [hD']
    have := congrArg (· * γ 0) heq
    simp only [sub_mul, smul_mul_assoc, mul_assoc, γ0_mul_γ0, mul_one] at this ⊢
    exact this

/-! ## Local gauge covariance -/

/-- The gradient `∇χ = γ^μ ∂_μχ` as a vector, from the partial derivatives `d μ = ∂_μχ`. -/
def grad (d : Fin 4 → ℝ) : Spacetime := fun μ => η μ * d μ

theorem diracHestenesA_gauge_imp {m ħ e : ℝ} (he : e ≠ 0) {A : Spacetime → Spacetime}
    {ψ : Spacetime → STA} {χ : Spacetime → ℝ} {dχ : Spacetime → Fin 4 → ℝ}
    (hχ : ∀ x μ, HasDerivAt (fun t : ℝ => χ (x + t • basis μ)) (dχ x μ) 0)
    (h : DiracHestenesA m ħ e A ψ) :
    DiracHestenesA m ħ e (fun x => A x + (ħ / (2 * e)) • grad (dχ x))
      (fun x => ψ x * rotor (χ x)) := by
  refine ⟨fun x => mul_mem (h.1 x) (rotor_mem_even _), fun x => ?_⟩
  obtain ⟨D, hD, heq⟩ := h.2 x
  refine ⟨fun μ => ψ x * (-(dχ x μ / 2) • (rotor (χ x) * B)) + D μ * rotor (χ x),
    fun μ => ?_, ?_⟩
  · rw [hasPartial_iff]
    have h1 := HasDerivAt.sta_mul (hasPartial_iff.mp (hD μ)) (HasDerivAt.rotor_comp (hχ x μ))
    simpa using h1
  · have hsum : ∑ μ, γup μ * (ψ x * (-(dχ x μ / 2) • (rotor (χ x) * B)) + D μ * rotor (χ x)) =
        (∑ μ, γup μ * D μ) * rotor (χ x) -
          (1 / 2 : ℝ) • (vec (grad (dχ x)) * ψ x * rotor (χ x) * B) := by
      simp only [Fin.sum_univ_four, γup, grad, vec_eq, η, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
        mul_assoc, smul_add]
      module
    have hc : e * (ħ / (2 * e)) = ħ / 2 := by field_simp
    have key : ħ • (((∑ μ, γup μ * D μ) * rotor (χ x) -
          (1 / 2 : ℝ) • (vec (grad (dχ x)) * ψ x * rotor (χ x) * B)) * B) -
        e • (vec (A x + (ħ / (2 * e)) • grad (dχ x)) * (ψ x * rotor (χ x))) =
        (ħ • ((∑ μ, γup μ * D μ) * B) - e • (vec (A x) * ψ x)) * rotor (χ x) := by
      rw [sub_mul ((∑ μ, γup μ * D μ) * rotor (χ x)), mul_assoc (∑ μ, γup μ * D μ),
        ← rotor_comm_B, ← mul_assoc, map_add, map_smul]
      simp only [sub_mul, smul_mul_assoc, mul_assoc, B_mul_B, mul_neg, mul_one, add_mul,
        smul_add, smul_sub, smul_neg, smul_smul, hc]
      module
    rw [hsum, key, heq, smul_mul_assoc, mul_assoc, ← rotor_comm_γ0, ← mul_assoc]

/-- **Local gauge covariance.** `ψ R(χ)` solves the coupled equation with `A + (ħ/2e)∇χ` exactly
when `ψ` solves it with `A`. -/
theorem diracHestenesA_gauge {m ħ e : ℝ} (he : e ≠ 0) {A : Spacetime → Spacetime}
    {ψ : Spacetime → STA} {χ : Spacetime → ℝ} {dχ : Spacetime → Fin 4 → ℝ}
    (hχ : ∀ x μ, HasDerivAt (fun t : ℝ => χ (x + t • basis μ)) (dχ x μ) 0) :
    DiracHestenesA m ħ e (fun x => A x + (ħ / (2 * e)) • grad (dχ x))
      (fun x => ψ x * rotor (χ x)) ↔ DiracHestenesA m ħ e A ψ := by
  refine ⟨fun h => ?_, diracHestenesA_gauge_imp he hχ⟩
  have hχ' : ∀ x μ, HasDerivAt (fun t : ℝ => -χ (x + t • basis μ)) (-dχ x μ) 0 :=
    fun x μ => (hχ x μ).neg
  have := diracHestenesA_gauge_imp (χ := fun y => -χ y) (dχ := fun y μ => -dχ y μ) he hχ' h
  have hg : ∀ x, grad (fun μ => -dχ x μ) = -grad (dχ x) := fun x => funext fun μ => by
    simp [grad]
  convert this using 1
  · funext x; rw [hg, smul_neg, add_neg_cancel_right]
  · funext x; rw [mul_assoc, rotor_add, add_neg_cancel, rotor_zero, mul_one]

/-- The matrix gauge phase `e^{−iχ/2}` is `R(χ)` on the right. -/
theorem toSTA_phase (θ : ℝ) (Ψ : Fin 4 → ℂ) :
    toSTA (Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I) • Ψ) = toSTA Ψ * rotor θ := by
  have hexp : Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I) =
      (Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hexp, sub_smul, mul_smul, Complex.coe_smul, Complex.coe_smul, map_sub, map_smul, map_smul,
    toSTA_I]
  simp [rotor, mul_sub]

/-- **Local gauge covariance of the matrix equation**: `Ψ ↦ e^{−iχ/2} Ψ`, `A ↦ A + (ħ/2e)∇χ`. -/
theorem diracMatrixA_gauge {m ħ e : ℝ} (he : e ≠ 0) {A : Spacetime → Spacetime}
    {Ψ : Spacetime → (Fin 4 → ℂ)} {χ : Spacetime → ℝ} {dχ : Spacetime → Fin 4 → ℝ}
    (hχ : ∀ x μ, HasDerivAt (fun t : ℝ => χ (x + t • basis μ)) (dχ x μ) 0) :
    DiracMatrixA m ħ e (fun x => A x + (ħ / (2 * e)) • grad (dχ x))
      (fun x => Complex.exp (-((χ x / 2 : ℝ) : ℂ) * Complex.I) • Ψ x) ↔
      DiracMatrixA m ħ e A Ψ := by
  rw [diracMatrixA_iff, diracMatrixA_iff]
  simp only [toSTA_phase]
  exact diracHestenesA_gauge he hχ

/-! ## The zitter rotation can be gauged away -/

theorem restWave_gauged (m ħ : ℝ) (x : Spacetime) :
    planeWave 1 (m • basis 0) ħ x * rotor (-(2 * m * x 0 / ħ)) = 1 := by
  rw [planeWave, one_mul, rotor_add]
  convert rotor_zero using 2
  simp [mdot, basis]
  ring

/-- **The free zitter rotation is a gauge artefact of the phase.** The gauge `χ = −2m x⁰/ħ` turns
the free rest-frame solution into the constant spinor `1`, which solves the coupled equation in the
constant potential `A = −(m/e) γ₀` (zero field) but not the free equation. -/
theorem zitter_gauged_away {m ħ e : ℝ} (hm : m ≠ 0) (hħ : ħ ≠ 0) (he : e ≠ 0) :
    DiracHestenes m ħ (planeWave 1 (m • basis 0) ħ) ∧
    (∀ x, planeWave 1 (m • basis 0) ħ x * rotor (-(2 * m * x 0 / ħ)) = 1) ∧
    DiracHestenesA m ħ e (fun _ => -(m / e) • basis 0) (fun _ => 1) ∧
    ¬ DiracHestenes m ħ (fun _ => 1) := by
  refine ⟨restFrame_solution hħ, restWave_gauged m ħ, ?_, ?_⟩
  · have hχ : ∀ x μ, HasDerivAt (fun t : ℝ => -(2 * m * (x + t • basis μ) 0 / ħ))
        (-(2 * m / ħ) * basis 0 μ) 0 := by
      intro x μ
      have hf : (fun t : ℝ => -(2 * m * (x + t • basis μ) 0 / ħ)) =
          fun t => -(2 * m * x 0 / ħ) + t * (-(2 * m / ħ) * basis 0 μ) := by
        funext t; fin_cases μ <;> simp [basis]
        ring
      rw [hf]
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (-(2 * m / ħ) * basis 0 μ)).const_add
        (-(2 * m * x 0 / ħ))
    have := diracHestenesA_gauge_imp (A := fun _ => 0) (χ := fun y => -(2 * m * y 0 / ħ)) he hχ
      ((diracHestenesA_zero m ħ e _).mpr (restFrame_solution hħ))
    convert this using 1
    · funext x μ
      fin_cases μ <;> simp [grad, basis, η]
      field_simp
    · funext x; exact (restWave_gauged m ħ x).symm
  · rintro ⟨-, h⟩
    obtain ⟨D, hD, heq⟩ := h 0
    have hD0 : ∀ μ, D μ = 0 := fun μ =>
      (hD μ).unique (hasPartial_iff.mpr (hasDerivAt_const _ _))
    simp only [hD0, mul_zero, Finset.sum_const_zero, zero_mul, smul_zero, one_mul] at heq
    exact γ_ne_zero 0 ((smul_eq_zero.mp heq.symm).resolve_left hm)

/-! ## What is gauge invariant: the covariant frequency -/

/-- A plane wave solves the coupled equation in a constant potential `A₀` exactly when its
amplitude is even and `(p − eA₀) ψ₀ = m ψ₀ γ₀`: the kinetic momentum `p − eA₀` replaces `p`. -/
theorem coupledWave_iff {m ħ e : ℝ} (hħ : ħ ≠ 0) (ψ₀ : STA) (p A₀ : Spacetime) :
    DiracHestenesA m ħ e (fun _ => A₀) (planeWave ψ₀ p ħ) ↔
      ψ₀ ∈ even Q ∧ vec (p - e • A₀) * ψ₀ = m • (ψ₀ * γ 0) := by
  constructor
  · intro hD
    refine ⟨planeWave_zero ψ₀ p ħ ▸ hD.1 0, ?_⟩
    obtain ⟨D, hpart, heq⟩ := hD.2 0
    have hD : D = fun μ => -(η μ * p μ / ħ) • (planeWave ψ₀ p ħ 0 * B) :=
      funext fun μ => (hpart μ).unique (hasPartial_planeWave ψ₀ p hħ 0 μ)
    rw [hD, nabla_planeWave p hħ, planeWave_zero] at heq
    rw [map_sub, map_smul, sub_mul, smul_mul_assoc]
    exact heq
  · rintro ⟨hψ, h⟩
    refine ⟨fun x => mul_mem hψ (rotor_mem_even _), fun x => ?_⟩
    refine ⟨_, fun μ => hasPartial_planeWave ψ₀ p hħ x μ, ?_⟩
    rw [nabla_planeWave p hħ]
    beta_reduce
    simp only [planeWave]
    rw [show vec p * (ψ₀ * rotor (2 * mdot p x / ħ)) -
          e • (vec A₀ * (ψ₀ * rotor (2 * mdot p x / ħ)))
        = vec (p - e • A₀) * ψ₀ * rotor (2 * mdot p x / ħ) by
          rw [map_sub, map_smul]; simp only [sub_mul, smul_mul_assoc, mul_assoc],
      h, smul_mul_assoc, mul_assoc, ← rotor_comm_γ0, ← mul_assoc]

/-- For a rotor amplitude `S`, the coupled plane wave solves the equation exactly when the kinetic
momentum is `p − eA₀ = m v`, with `v = Sγ₀S̃`. -/
theorem coupledWave_spin_iff {S : STA} (hS : S ∈ spinGroup Q) {m ħ e : ℝ} (hħ : ħ ≠ 0)
    (p A₀ : Spacetime) :
    DiracHestenesA m ħ e (fun _ => A₀) (planeWave S p ħ) ↔
      p - e • A₀ = m • lorentz hS (basis 0) := by
  rw [coupledWave_iff hħ, ← movingWave_iff hS hħ, planeWave_solves_iff hħ]

/-- **The covariant frequency is gauge invariant**: along `v`, `2(p − eA₀)·v/ħ = 2m/ħ`. -/
theorem covariant_frequency {S : STA} (hS : S ∈ spinGroup Q) {m ħ e : ℝ} (hħ : ħ ≠ 0)
    {p A₀ : Spacetime} (h : DiracHestenesA m ħ e (fun _ => A₀) (planeWave S p ħ)) :
    2 * mdot (p - e • A₀) (lorentz hS (basis 0)) / ħ = 2 * m / ħ := by
  rw [(coupledWave_spin_iff hS hħ p A₀).mp h, mdot_smul_left, mdot_self, Q_lorentz, Q_basis]
  simp [η]

/-- **The phase rate is not.** For any `ω'`, the same amplitude `S` and the same (zero) field admit
a gauge in which the phase of `ψ` turns at rate `2p·v/ħ = ω'` along the worldline. -/
theorem phase_frequency_arbitrary {S : STA} (hS : S ∈ spinGroup Q) {m ħ e : ℝ} (hħ : ħ ≠ 0)
    (he : e ≠ 0) (ω' : ℝ) :
    ∃ p A₀ : Spacetime, DiracHestenesA m ħ e (fun _ => A₀) (planeWave S p ħ) ∧
      2 * mdot p (lorentz hS (basis 0)) / ħ = ω' := by
  refine ⟨(ħ * ω' / 2) • lorentz hS (basis 0),
    e⁻¹ • ((ħ * ω' / 2) • lorentz hS (basis 0) - m • lorentz hS (basis 0)), ?_, ?_⟩
  · rw [coupledWave_spin_iff hS hħ, smul_smul, mul_inv_cancel₀ he, one_smul, sub_sub_cancel]
  · rw [mdot_smul_left, mdot_self, Q_lorentz, Q_basis]
    simp [η]
    field_simp

/-- Two plane waves differing only in momentum are related by the gauge `χ = 2q·x/ħ`, whose
gradient is constant. -/
theorem planeWave_gauge (ψ₀ : STA) (p q : Spacetime) (ħ : ℝ) (x : Spacetime) :
    planeWave ψ₀ p ħ x * rotor (2 * mdot q x / ħ) = planeWave ψ₀ (p + q) ħ x := by
  rw [planeWave, planeWave, mul_assoc, rotor_add]
  congr 2
  simp [mdot]
  ring

/-! ## No gauge-invariant charge position -/

/-- **No gauge-invariant function of `ψ` determines `ψγ₁ψ̃`**, the direction from the helix axis
to P1's charge. -/
theorem no_gaugeInvariant_offset {X : Type*} (f : STA → X)
    (hf : ∀ ψ φ, f (ψ * rotor φ) = f ψ) :
    ¬ ∃ g : X → STA, ∀ ψ ∈ spinGroup Q, g (f ψ) = ψ * γ 1 * reverse ψ := by
  rintro ⟨g, hg⟩
  have h1 := hg 1 (one_mem _)
  have h2 := hg (1 * rotor π) (by rw [one_mul]; exact rotor_mem_spin π)
  rw [hf, h1, gauge_γ1 1 π] at h2
  simp only [one_mul, reverse.map_one, mul_one, cos_pi, sin_pi, zero_smul, add_zero, neg_one_smul]
    at h2
  have h3 : (2 : ℝ) • γ 1 = 0 := by rw [two_smul]; nth_rewrite 2 [h2]; exact add_neg_cancel _
  exact γ_ne_zero 1 ((smul_eq_zero.mp h3).resolve_left two_ne_zero)

/-- In particular the current direction, spin axis and spin bivector — every observable of the
free theory read from `ψ` — do not fix where the charge is on the helix. -/
theorem observables_dont_fix_offset :
    ¬ ∃ g : STA × STA × STA → STA, ∀ ψ ∈ spinGroup Q,
      g (ψ * γ 0 * reverse ψ, ψ * γ 3 * reverse ψ, ψ * B * reverse ψ) = ψ * γ 1 * reverse ψ :=
  no_gaugeInvariant_offset (fun ψ => (ψ * γ 0 * reverse ψ, ψ * γ 3 * reverse ψ, ψ * B * reverse ψ))
    (fun ψ φ => by simp only [gauge_γ0, gauge_γ3, gauge_B])

end Zitter
