/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Eikonal

/-!
# P4 at first order in `ħ`: the transport equation

`Eikonal.lean` writes `ψ = L R(2S/ħ)` and finds the exact equation
`(∇S − eA) L − m L γ₀ = −ħ (∇L) iσ₃`. Expanding `L = L₀ + ħ L₁ + …` (the WKB ansatz, assumed):

* order `ħ⁰`: `p L₀ = m L₀ γ₀` with `p = ∇S − eA = m v`, the eikonal equation;
* order `ħ¹`: `p L₁ − m L₁ γ₀ = −(∇L₀) iσ₃`.

The second has a solution `L₁` only if `P(L̃₀ ∇L₀) = 0`, where `P` keeps the part commuting with
`γ₀` (`solvability`). Differentiating `v L₀ = L₀ γ₀` turns that condition into the **transport
equation** (`transport_core`)

  `2 (v·∇) L₀ = −(∇v) L₀`,  `∇v = ∇·v + ∇∧v`.

Since `m ∇∧v = ∇∧(∇S − eA) = −e F`, along the flow of `v` (`transport_field`)

  `L̇₀ = (e/2m) F L₀ − ½ (∇·v) L₀`.

The second term only rescales `L₀` (`ρ̇ = −(∇·v) ρ`, the continuity equation). So the normalized
spinor `R = ψ/√ρ` obeys **P4 exactly**, `Ṙ = (e/2m) F R − (ω/2) R iσ₃` with `g = 2` and
`ω = 2m/ħ`, in a gauge with `e A·v = 0` (`semiclassical_P4`).

The hypotheses are satisfiable with `F ≠ 0`: in the crossed field of `Eikonal.lean`, an amplitude
whose spin turns at rate `κ` meets the solvability condition exactly when `κ = e/2m`
(`crossedL_solv_iff`), and then P4 holds (`crossed_semiclassical`).

What is assumed: the WKB ansatz with one phase `S` (one positive-frequency component), a second
order term `L₁` existing at the point, `LL̃ = ρ > 0`, the flow line of `v` as worldline, and the
gauge `e A·v = 0` there. The asymptotic validity of the WKB expansion is not formalized.
-/

noncomputable section

namespace Zitter

open CliffordAlgebra Real

/-- The part of `W` that commutes with `γ₀`: `½(W + γ₀Wγ₀)`. -/
def Pγ0 (W : STA) : STA := (1 / 2 : ℝ) • (W + γ 0 * W * γ 0)

theorem γ0_mul_γ0_mul (X : STA) : γ 0 * (γ 0 * X) = X := by
  rw [← mul_assoc, γ0_mul_γ0, one_mul]

theorem Pγ0_comm_sub (Z : STA) : Pγ0 (γ 0 * Z - Z * γ 0) = 0 := by
  simp only [Pγ0, mul_sub, sub_mul, mul_assoc, γ0_mul_γ0_mul, γ0_mul_γ0, mul_one]
  rw [show Z * γ 0 - γ 0 * Z = -(γ 0 * Z - Z * γ 0) by abel]
  simp

theorem γ0_mul_Pγ0 (Z : STA) : (2 : ℝ) • (γ 0 * Pγ0 Z) = γ 0 * Z + Z * γ 0 := by
  simp only [Pγ0, mul_smul_comm, smul_smul, mul_add, ← mul_assoc, γ0_mul_γ0, one_mul]
  norm_num

theorem Pγ0_mul_comm (W Z : STA) (hZ : Z * γ 0 = γ 0 * Z) : Pγ0 (W * Z) = Pγ0 W * Z := by
  simp only [Pγ0, smul_mul_assoc, add_mul, mul_assoc, hZ]

theorem Pγ0_smul (c : ℝ) (W : STA) : Pγ0 (c • W) = c • Pγ0 W := by
  simp only [Pγ0, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul, mul_comm c]

theorem Pγ0_neg (W : STA) : Pγ0 (-W) = -Pγ0 W := by
  simp only [Pγ0, mul_neg, neg_mul, smul_neg, ← neg_add, smul_neg]

theorem reverse_eikonal {m : ℝ} {p : Spacetime} {L : STA} (h : vec p * L = m • (L * γ 0)) :
    reverse L * vec p = m • (γ 0 * reverse L) := by
  have := congrArg reverse h
  simpa [reverse.map_mul, reverse_ι, reverse_γ] using this

/-- **Solvability at order `ħ`.** If `p L₀ = m L₀ γ₀` and the next order
`p L₁ − m L₁ γ₀ = −(∇L₀) iσ₃` has a solution `L₁`, then `P(L̃₀ ∇L₀) = 0`: the part of `L̃₀ ∇L₀`
commuting with `γ₀` vanishes. -/
theorem solvability {m : ℝ} {p : Spacetime} {L L₁ D : STA} (h0 : vec p * L = m • (L * γ 0))
    (h1 : vec p * L₁ - m • (L₁ * γ 0) = -(D * B)) : Pγ0 (reverse L * D) = 0 := by
  have hr := reverse_eikonal h0
  have h2 : reverse L * (vec p * L₁ - m • (L₁ * γ 0)) =
      m • (γ 0 * (reverse L * L₁) - reverse L * L₁ * γ 0) := by
    rw [mul_sub, ← mul_assoc, hr, mul_smul_comm, smul_sub, smul_mul_assoc, mul_assoc, mul_assoc]
  rw [h1, mul_neg, ← mul_assoc] at h2
  have h3 := congrArg Pγ0 h2
  rw [Pγ0_neg, Pγ0_smul, Pγ0_comm_sub, smul_zero, neg_eq_zero,
    Pγ0_mul_comm _ _ B_comm_γ0] at h3
  have h4 := congrArg (· * B) h3
  simpa [mul_assoc, B_mul_B] using h4

/-- `γ^μ v + v γ^μ = 2 v^μ`. -/
theorem γup_anticomm (μ : Fin 4) (w : Spacetime) :
    γup μ * vec w + vec w * γup μ = (2 * w μ) • (1 : STA) := by
  have h0 : γup 0 * vec w + vec w * γup 0 = (2 * w 0) • (1 : STA) := by
    simp only [γup, vec_eq, η, Matrix.cons_val_zero]
    sta_norm
    module
  have h1 : γup 1 * vec w + vec w * γup 1 = (2 * w 1) • (1 : STA) := by
    simp only [γup, vec_eq, η, Matrix.cons_val_zero, Matrix.cons_val_one]
    sta_norm
    module
  have h2 : γup 2 * vec w + vec w * γup 2 = (2 * w 2) • (1 : STA) := by
    simp only [γup, vec_eq, η, Matrix.cons_val]
    sta_norm
    module
  have h3 : γup 3 * vec w + vec w * γup 3 = (2 * w 3) • (1 : STA) := by
    simp only [γup, vec_eq, η, Matrix.cons_val]
    sta_norm
    module
  fin_cases μ
  exacts [h0, h1, h2, h3]

/-- **The transport equation.** Let `v L = L γ₀` hold near a point, with derivatives
`∂_μv L + v ∂_μL = ∂_μL γ₀`, let `LL̃ = ρ ≠ 0`, and let the solvability condition `P(L̃ ∇L) = 0`
hold. Then `2 (v·∇)L = −(∇v) L`, with `∇v = Σ γ^μ ∂_μv`. -/
theorem transport_core {L : STA} {DL : Fin 4 → STA} {v : Spacetime} {Dv : Fin 4 → Spacetime}
    {ρ : ℝ} (hρ : ρ ≠ 0) (hL : L * reverse L = ρ • (1 : STA)) (h1 : vec v * L = L * γ 0)
    (h2 : ∀ μ, vec (Dv μ) * L + vec v * DL μ = DL μ * γ 0)
    (h3 : Pγ0 (reverse L * ∑ μ, γup μ * DL μ) = 0) :
    (2 : ℝ) • ∑ μ, v μ • DL μ + (∑ μ, γup μ * vec (Dv μ)) * L = 0 := by
  set D := ∑ μ, γup μ * DL μ
  have e1 : ∑ μ, γup μ * (vec (Dv μ) * L + vec v * DL μ) = ∑ μ, γup μ * (DL μ * γ 0) :=
    Finset.sum_congr rfl fun μ _ => by rw [h2 μ]
  have e2 : ∀ μ, γup μ * (vec v * DL μ) = (2 * v μ) • DL μ - vec v * (γup μ * DL μ) := by
    intro μ
    rw [← mul_assoc, eq_sub_of_add_eq (γup_anticomm μ v), sub_mul, smul_mul_assoc, one_mul,
      mul_assoc]
  simp only [mul_add, Finset.sum_add_distrib, e2, Finset.sum_sub_distrib,
    ← mul_assoc, ← Finset.sum_mul] at e1
  have e3 : ∑ x, vec v * γup x * DL x = vec v * D := by simp only [D, Finset.mul_sum, mul_assoc]
  rw [e3] at e1
  have hG : (2 : ℝ) • ∑ μ, v μ • DL μ + (∑ μ, γup μ * vec (Dv μ)) * L = vec v * D + D * γ 0 := by
    rw [← e1, Finset.smul_sum]
    simp only [smul_smul]
    abel
  have hr : reverse L * vec v = γ 0 * reverse L := by
    simpa using reverse_eikonal (m := 1) (by simpa using h1)
  have hz : reverse L * (vec v * D + D * γ 0) = (2 : ℝ) • (γ 0 * Pγ0 (reverse L * D)) := by
    rw [γ0_mul_Pγ0, mul_add, ← mul_assoc, hr, mul_assoc, mul_assoc]
  rw [h3, mul_zero, smul_zero] at hz
  rw [hG]
  calc vec v * D + D * γ 0 = (1 / ρ) • (L * reverse L * (vec v * D + D * γ 0)) := by
        rw [hL, smul_mul_assoc, one_mul, smul_smul, one_div_mul_cancel hρ, one_smul]
    _ = 0 := by rw [mul_assoc, hz, mul_zero, smul_zero]

/-- `γ^μ w = w^μ + γ^μ ∧ w`. -/
theorem γup_mul_vec (μ : Fin 4) (w : Spacetime) :
    γup μ * vec w = w μ • (1 : STA) + wedge (γup μ) (vec w) := by
  have h := γup_anticomm μ w
  simp only [wedge]
  rw [show vec w * γup μ = (2 * w μ) • (1 : STA) - γup μ * vec w from eq_sub_of_add_eq' h]
  module

/-- `∇v = ∇·v + ∇∧v`. -/
theorem nabla_split (Dv : Fin 4 → Spacetime) :
    ∑ μ, γup μ * vec (Dv μ) = (∑ μ, Dv μ μ) • (1 : STA) + curl Dv := by
  simp only [γup_mul_vec, Finset.sum_add_distrib, Finset.sum_smul, curl]

/-- The divergence `∇·p = Σ ∂_μp^μ` of the kinetic momentum. -/
def divKin (e : ℝ) (S : Spacetime → ℝ) (A : Spacetime → Spacetime) (x : Spacetime) : ℝ :=
  ∑ μ, (grad (fun ν => fderiv ℝ (fderiv ℝ S) x (basis μ) (basis ν)) -
    e • fderiv ℝ A x (basis μ)) μ

/-- **The amplitude obeys P4's field law.** Let `L` solve the eikonal equation
`(∇S − eA) L = m L γ₀` everywhere, with `LL̃ = ρ ≠ 0` at `x`, and let the order-`ħ` solvability
condition `P(L̃∇L) = 0` hold at `x`. Along any curve through `x` tangent to `v = (∇S − eA)/m`,

  `L̇ = (e/2m) F L − ½ (∇·v) L`,  `F = ∇∧A`:

the rotor equation of P4 with `g = 2`, plus a change of scale. -/
theorem transport_field {m e : ℝ} (hm : m ≠ 0) {S : Spacetime → ℝ} {A : Spacetime → Spacetime}
    {L : Spacetime → STA} (hS : ContDiff ℝ 2 S) (hA : Differentiable ℝ A)
    (hL : Differentiable ℝ L) (heik : ∀ y, vec (kinMom e S A y) * L y = m • (L y * γ 0))
    {X : ℝ → Spacetime} {τ ρ : ℝ} (hρ : ρ ≠ 0) (hLρ : L (X τ) * reverse (L (X τ)) = ρ • (1 : STA))
    (hsolv : Pγ0 (reverse (L (X τ)) * ∑ μ, γup μ * fderiv ℝ L (X τ) (basis μ)) = 0)
    (hX : HasDerivAt X ((1 / m) • kinMom e S A (X τ)) τ) :
    ∃ F, HasCurl A (X τ) F ∧ HasDerivAt (fun t => L (X t))
      ((-(1 / (2 * m)) * divKin e S A (X τ)) • L (X τ) + (e / (2 * m)) • (F * L (X τ))) τ := by
  set x := X τ
  set H : Fin 4 → Fin 4 → ℝ := fun μ ν => fderiv ℝ (fderiv ℝ S) x (basis μ) (basis ν)
  set dA : Fin 4 → Spacetime := fun μ => fderiv ℝ A x (basis μ)
  set Dp : Fin 4 → Spacetime := fun μ => grad (H μ) - e • dA μ
  have hsymm : ∀ μ ν, H μ ν = H ν μ := fun μ ν =>
    (hS.contDiffAt.isSymmSndFDerivAt (by simp)) (basis μ) (basis ν)
  -- the derivative of the eikonal equation along `γ_μ`
  have h2 : ∀ μ, vec ((1 / m) • Dp μ) * L x + vec ((1 / m) • kinMom e S A x) *
      fderiv ℝ L x (basis μ) = fderiv ℝ L x (basis μ) * γ 0 := by
    intro μ
    have hp := hasDerivAt_kinMom (e := e) hS hA (hasDerivAt_line x μ)
    have hl := hasDerivAt_partial (hL x) μ
    simp only [zero_smul, add_zero] at hp
    have hlhs := HasDerivAt.sta_mul (HasDerivAt.sta_vec hp) hl
    have hrhs := (HasDerivAt.sta_mul hl (hasDerivAt_const (0 : ℝ) (γ 0))).const_smul m
    simp only [zero_smul, add_zero] at hlhs hrhs
    have heq : (fun t : ℝ => vec (kinMom e S A (x + t • basis μ)) * L (x + t • basis μ)) =
        fun t => m • (L (x + t • basis μ) * γ 0) := funext fun t => heik _
    rw [heq] at hlhs
    have := hlhs.unique hrhs
    simp only [mul_zero, zero_add] at this
    rw [map_smul, map_smul, smul_mul_assoc, smul_mul_assoc, ← smul_add, add_comm, this,
      smul_smul, one_div_mul_cancel hm, one_smul]
  have h1 : vec ((1 / m) • kinMom e S A x) * L x = L x * γ 0 := by
    rw [map_smul, smul_mul_assoc, heik, smul_smul, one_div_mul_cancel hm, one_smul]
  have hcore := transport_core hρ hLρ h1 h2 hsolv
  rw [nabla_split] at hcore
  have hcurl : curl (fun μ => (1 / m) • Dp μ) = -(e / m) • curl dA := by
    rw [show (fun μ => (1 / m) • Dp μ) = (1 / m) • ((fun μ => grad (H μ)) - e • dA) from rfl,
      curl_smul, curl_sub, curl_smul, curl_grad H hsymm]
    module
  rw [hcurl] at hcore
  refine ⟨curl dA, ⟨dA, fun μ => hasDerivAt_partial (hA x) μ, rfl⟩, ?_⟩
  have hd := (hL x).hasFDerivAt.comp_hasDerivAt τ hX
  refine hd.congr_deriv ?_
  have hsum : fderiv ℝ L x ((1 / m) • kinMom e S A x) =
      ∑ μ, ((1 / m) • kinMom e S A x) μ • fderiv ℝ L x (basis μ) := by
    conv_lhs => rw [sum_basis ((1 / m) • kinMom e S A x)]
    simp [map_sum, map_smul]
  rw [hsum]
  have hdiv : (∑ μ, ((1 / m) • Dp μ) μ) = (1 / m) * divKin e S A x := by
    simp only [divKin, Dp, H, dA, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [hdiv] at hcore
  have key := congrArg (fun z => (1 / 2 : ℝ) • z) hcore
  simp only [smul_add, smul_zero, add_mul, smul_mul_assoc, one_mul] at key
  rw [← sub_eq_zero, ← key]
  simp only [smul_smul, neg_smul, neg_mul]
  module

/-- The field is a bivector: `F̃ = −F`. -/
theorem reverse_curl (dA : Fin 4 → Spacetime) : reverse (curl dA) = -curl dA := by
  simp only [curl, wedge, γup, map_sum, map_smul, map_sub, reverse.map_mul, reverse_γ, reverse_ι,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [smul_mul_assoc, mul_smul_comm, smul_sub]
  abel

theorem exists_dual_one : ∃ φ : Module.Dual ℝ STA, φ 1 ≠ 0 := by
  by_contra h
  exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff ℝ (1 : STA)).mp
    fun φ => by_contra fun hφ => h ⟨φ, hφ⟩)

/-- A real function whose multiple of `1` has derivative `d • 1` has derivative `d`. -/
theorem hasDerivAt_of_smul_one {g : ℝ → ℝ} {d τ : ℝ}
    (h : HasDerivAt (fun t => g t • (1 : STA)) (d • (1 : STA)) τ) : HasDerivAt g d τ := by
  obtain ⟨φ, hφ⟩ := exists_dual_one
  have h1 := ((LinearMap.toContinuousLinearMap φ).hasFDerivAt.comp_hasDerivAt τ h).div_const (φ 1)
  simp only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', map_smul, smul_eq_mul] at h1
  convert h1 using 1
  · funext t; field_simp
  · field_simp

/-- **P4 from the Dirac equation to first order in `ħ`.** Let `ψ = L R(2S/ħ)` with `L` solving
the eikonal equation `(∇S − eA) L = m L γ₀` everywhere, `LL̃ = ρ > 0`, and the order-`ħ`
solvability condition `P(L̃∇L) = 0` at a point (`solvability` derives it from the next order).
Take any curve through that point tangent to `v = (∇S − eA)/m`, in a gauge with `e A·v = 0`
there. Then the normalized spinor `R = ψ/√ρ` obeys **P4 exactly**, with `g = 2` and
`ω = 2m/ħ`:

  `Ṙ = (e/2m) F R − (ω/2) R iσ₃`,  `F = ∇∧A`.

The statement has no hypothesis `ħ ≠ 0`. At `ħ = 0` Lean's `x/0 = 0` makes the frequency term
vanish, so the result is then only the statement with `ω = 0`; for `ħ ≠ 0` it is P4 with
`ω = 2m/ħ`. -/
theorem semiclassical_P4 {m e ħ : ℝ} (hm : m ≠ 0) {S : Spacetime → ℝ}
    {A : Spacetime → Spacetime} {L : Spacetime → STA} {ρ : Spacetime → ℝ}
    (hS : ContDiff ℝ 2 S) (hA : Differentiable ℝ A) (hL : Differentiable ℝ L)
    (heik : ∀ y, vec (kinMom e S A y) * L y = m • (L y * γ 0))
    (hLρ : ∀ y, L y * reverse (L y) = ρ y • (1 : STA))
    {X : ℝ → Spacetime} {τ : ℝ} (hρ : 0 < ρ (X τ))
    (hsolv : Pγ0 (reverse (L (X τ)) * ∑ μ, γup μ * fderiv ℝ L (X τ) (basis μ)) = 0)
    (hX : HasDerivAt X ((1 / m) • kinMom e S A (X τ)) τ)
    (hgauge : e * mdot (A (X τ)) ((1 / m) • kinMom e S A (X τ)) = 0) :
    ∃ F, HasCurl A (X τ) F ∧
      HasDerivAt (fun t => (√(ρ (X t)))⁻¹ • wkbWave L S ħ (X t))
        ((e / (2 * m)) • (F * ((√(ρ (X τ)))⁻¹ • wkbWave L S ħ (X τ))) -
          (2 * m / ħ / 2) • (((√(ρ (X τ)))⁻¹ • wkbWave L S ħ (X τ)) * B)) τ := by
  obtain ⟨F, hF, hLd⟩ := transport_field hm hS hA hL heik hρ.ne' (hLρ _) hsolv hX
  refine ⟨F, hF, ?_⟩
  set c := -(1 / (2 * m)) * divKin e S A (X τ)
  set k := e / (2 * m)
  -- the scale: `ρ̇ = 2c ρ`
  have hFrev : reverse F = -F := by
    obtain ⟨dA, -, rfl⟩ := hF
    exact reverse_curl dA
  have hρd : HasDerivAt (fun t => ρ (X t)) (2 * c * ρ (X τ)) τ := by
    apply hasDerivAt_of_smul_one
    have h := HasDerivAt.sta_mul hLd (HasDerivAt.sta_reverse hLd)
    simp only [← hLρ] at h ⊢
    convert h using 1
    rw [map_add, map_smul, map_smul, reverse.map_mul, hFrev]
    have e1 : L (X τ) * (reverse (L (X τ)) * -F) = -(ρ (X τ) • F) := by
      rw [← mul_assoc, hLρ, mul_neg, smul_mul_assoc, one_mul]
    have e2 : F * L (X τ) * reverse (L (X τ)) = ρ (X τ) • F := by
      rw [mul_assoc, hLρ, mul_smul_comm, mul_one]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, e1, e2, hLρ]
    module
  -- the phase
  have hL0 : L (X τ) ≠ 0 := by
    intro h0
    have := hLρ (X τ)
    rw [h0, zero_mul] at this
    have h1 := congrArg (fun z => (ρ (X τ))⁻¹ • z) this
    simp [smul_smul, hρ.ne'] at h1
  have hshell : Q (kinMom e S A (X τ)) = m ^ 2 := eikonal_hamiltonJacobi hL0 (heik (X τ))
  have hph := HasDerivAt.rotor_comp
    (eikonal_phase_rate (ħ := ħ) hm (hS.differentiable (by norm_num)) hshell hX)
  rw [hgauge, add_zero] at hph
  have hψ := HasDerivAt.sta_mul hLd hph
  -- the normalization
  have hs : HasDerivAt (fun t => √(ρ (X t))) (2 * c * ρ (X τ) / (2 * √(ρ (X τ)))) τ :=
    hρd.sqrt hρ.ne'
  have hsx : √(ρ (X τ)) ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
  have hR := (hs.inv hsx).smul hψ
  refine hR.congr_deriv ?_
  have hsq : √(ρ (X τ)) ^ 2 = ρ (X τ) := Real.sq_sqrt hρ.le
  have hfac : -(2 * c * ρ (X τ) / (2 * √(ρ (X τ)))) / √(ρ (X τ)) ^ 2 =
      -(c * (√(ρ (X τ)))⁻¹) := by
    rw [hsq]; field_simp
  rw [hfac]
  simp only [wkbWave]
  simp only [Pi.inv_apply, smul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  module

/-! ## Non-vacuity: the crossed field -/

theorem crossed_kinMom {m : ℝ} (hm : m ≠ 0) (e : ℝ) (y : Spacetime) :
    kinMom e (crossedS m e) crossedA y = ![m + e ^ 2 * (y 0 - y 3) ^ 2 / (2 * m),
      -(e * (y 0 - y 3)), 0, e ^ 2 * (y 0 - y 3) ^ 2 / (2 * m)] := by
  ext i
  fin_cases i <;> simp [kinMom, gradOf, grad, crossedS_fderiv hm, crossedA, η, basis]
  field_simp

/-- An amplitude for the crossed field: the boost `1 + vγ₀` times a slow spatial rotation. -/
def crossedL (m e κ : ℝ) (y : Spacetime) : STA :=
  ((2 + e ^ 2 * (y 0 - y 3) ^ 2 / (2 * m ^ 2)) • (1 : STA) +
      (-(e / m * (y 0 - y 3))) • (γ 1 * γ 0) +
      (e ^ 2 * (y 0 - y 3) ^ 2 / (2 * m ^ 2)) • (γ 3 * γ 0)) *
    ((1 : STA) + (κ * y 0) • (γ 3 * γ 1))

/-- The norm `LL̃ = ρ` of `crossedL`. -/
def crossedρ (m e κ : ℝ) (y : Spacetime) : ℝ :=
  2 * (2 + e ^ 2 * (y 0 - y 3) ^ 2 / (2 * m ^ 2)) * (1 + (κ * y 0) ^ 2)

theorem crossedL_eikonal {m : ℝ} (hm : m ≠ 0) (e κ : ℝ) (y : Spacetime) :
    vec (kinMom e (crossedS m e) crossedA y) * crossedL m e κ y = m • (crossedL m e κ y * γ 0) := by
  rw [crossed_kinMom hm, vec_eq]
  simp only [crossedL, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  sta_norm
  match_scalars <;> field_simp <;> ring

theorem crossedL_norm (m e κ : ℝ) (y : Spacetime) :
    crossedL m e κ y * reverse (crossedL m e κ y) = crossedρ m e κ y • (1 : STA) := by
  simp only [crossedL, crossedρ, map_add, map_smul, reverse.map_mul, reverse_γ, reverse.map_one]
  sta_norm
  match_scalars <;> ring

theorem crossedL_differentiable (m e κ : ℝ) : Differentiable ℝ (crossedL m e κ) := by
  have hf : Differentiable ℝ (fun y : Spacetime =>
      (2 + e ^ 2 * (y 0 - y 3) ^ 2 / (2 * m ^ 2)) • (1 : STA) +
        (-(e / m * (y 0 - y 3))) • (γ 1 * γ 0) +
        (e ^ 2 * (y 0 - y 3) ^ 2 / (2 * m ^ 2)) • (γ 3 * γ 0)) := by fun_prop
  have hg : Differentiable ℝ (fun y : Spacetime =>
      (1 : STA) + (κ * y 0) • (γ 3 * γ 1)) := by fun_prop
  exact (mulCLM.differentiable.comp hf).clm_apply hg

theorem crossedL_line (m e κ : ℝ) (c : Spacetime) :
    HasDerivAt (fun t : ℝ => crossedL m e κ (t • c))
      ((-(e / m * (c 0 - c 3))) • (γ 1 * γ 0) + (2 * κ * c 0) • (γ 3 * γ 1)) 0 := by
  have hu : HasDerivAt (fun t : ℝ => (t • c) 0 - (t • c) 3) (c 0 - c 3) 0 := by
    simpa [Pi.sub_def] using ((hasDerivAt_id (0 : ℝ)).mul_const (c 0)).sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (c 3))
  have hw : HasDerivAt (fun t : ℝ => κ * (t • c) 0) (κ * c 0) 0 := by
    simpa [mul_comm] using ((hasDerivAt_id (0 : ℝ)).mul_const (c 0)).const_mul κ
  have hq : HasDerivAt (fun t : ℝ => e ^ 2 * ((t • c) 0 - (t • c) 3) ^ 2 / (2 * m ^ 2))
      (e ^ 2 * (2 * ((0 : ℝ) • c 0 - (0 : ℝ) • c 3) * (c 0 - c 3)) / (2 * m ^ 2)) 0 := by
    have := ((hu.pow 2).const_mul (e ^ 2)).div_const (2 * m ^ 2)
    convert this using 1
    simp
  simp only [zero_smul, sub_self, mul_zero, zero_mul, zero_div] at hq
  have h1 := ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).add hq).smul_const (1 : STA)
  have h2 := (hu.const_mul (-(e / m))).smul_const (γ 1 * γ 0)
  have h3 := hq.smul_const (γ 3 * γ 0)
  have h4 := ((hasDerivAt_const (0 : ℝ) (1 : STA)).add (hw.smul_const (γ 3 * γ 1)))
  have h := HasDerivAt.sta_mul ((h1.add h2).add h3) h4
  convert h using 1
  · funext t
    simp only [crossedL, Pi.smul_apply, smul_eq_mul]
    congr 2
    · congr 1; module
  · simp
    module

theorem crossedL_fderiv (m e κ : ℝ) (c : Spacetime) :
    fderiv ℝ (crossedL m e κ) 0 c =
      (-(e / m * (c 0 - c 3))) • (γ 1 * γ 0) + (2 * κ * c 0) • (γ 3 * γ 1) := by
  have hl : HasDerivAt (fun t : ℝ => t • c) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const c
  have h := (crossedL_differentiable m e κ 0).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  exact h.unique (crossedL_line m e κ c)

theorem crossedL_P (m e κ : ℝ) :
    Pγ0 (reverse (crossedL m e κ 0) * ∑ μ, γup μ * fderiv ℝ (crossedL m e κ) 0 (basis μ)) =
      (2 * (e / m) - 4 * κ) • (γ 0 * (γ 1 * γ 3)) := by
  simp only [crossedL_fderiv, Fin.sum_univ_four, γup, η, basis, crossedL, Pγ0]
  simp only [one_div, Pi.zero_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_div, add_zero, neg_zero, Fin.isValue, zero_smul, mul_one, map_smul,
      reverse.map_one, Matrix.cons_val_zero, one_smul, Pi.single_eq_same, Fin.reduceEq,
      Pi.single_eq_of_ne, sub_zero, neg_smul, Matrix.cons_val_one, zero_ne_one, Matrix.cons_val,
      zero_sub, mul_neg, neg_neg, Algebra.mul_smul_comm, neg_mul, smul_neg, Algebra.smul_mul_assoc,
      one_mul, smul_add, inv_smul_smul₀]
  sta_norm
  module

/-- **The solvability condition fixes the precession rate.** The crossed-field amplitude, whose
spin turns at rate `κ` in `x⁰`, meets the order-`ħ` condition exactly when `κ = e/2m`: the rate
of P4 with `g = 2`. -/
theorem crossedL_solv_iff {m : ℝ} (hm : m ≠ 0) (e κ : ℝ) :
    Pγ0 (reverse (crossedL m e κ 0) * ∑ μ, γup μ * fderiv ℝ (crossedL m e κ) 0 (basis μ)) = 0 ↔
      κ = e / (2 * m) := by
  rw [crossedL_P]
  have hT : γ 0 * (γ 1 * γ 3) ≠ 0 := by
    intro h
    have : γ 0 * (γ 1 * γ 3) * (γ 0 * (γ 1 * γ 3)) = -1 := by sta_norm
    rw [h, zero_mul, eq_comm, neg_eq_zero] at this
    exact one_ne_zero this
  rw [smul_eq_zero, or_iff_left hT]
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h; rw [h]; field_simp; ring

/-- **Non-vacuity of `semiclassical_P4`.** In the crossed field, with the amplitude `crossedL`,
every hypothesis holds along `x = τ γ₀` at the origin, and the normalized spinor obeys P4 there
with a nonzero field. -/
theorem crossed_semiclassical {m : ℝ} (hm : m ≠ 0) (e ħ : ℝ) :
    ∃ F, HasCurl crossedA 0 F ∧ F ≠ 0 ∧
      HasDerivAt (fun t : ℝ => (√(crossedρ m e (e / (2 * m)) (t • basis 0)))⁻¹ •
          wkbWave (crossedL m e (e / (2 * m))) (crossedS m e) ħ (t • basis 0))
        ((e / (2 * m)) • (F * ((√(crossedρ m e (e / (2 * m)) 0))⁻¹ •
            wkbWave (crossedL m e (e / (2 * m))) (crossedS m e) ħ 0)) -
          (2 * m / ħ / 2) • (((√(crossedρ m e (e / (2 * m)) 0))⁻¹ •
            wkbWave (crossedL m e (e / (2 * m))) (crossedS m e) ħ 0) * B)) 0 := by
  have hv : (1 / m) • kinMom e (crossedS m e) crossedA ((0 : ℝ) • basis 0) = basis 0 := by
    rw [zero_smul, crossed_kinMom hm]
    ext i
    fin_cases i <;> simp [basis, hm]
  have hX : HasDerivAt (fun t : ℝ => t • basis 0)
      ((1 / m) • kinMom e (crossedS m e) crossedA ((0 : ℝ) • basis 0)) 0 := by
    rw [hv]; simpa using (hasDerivAt_id (0 : ℝ)).smul_const (basis 0)
  have hρ : 0 < crossedρ m e (e / (2 * m)) ((0 : ℝ) • basis 0) := by
    simp [crossedρ]
  have hsolv := (crossedL_solv_iff hm e (e / (2 * m))).2 rfl
  rw [← zero_smul ℝ (basis 0 : Spacetime)] at hsolv
  have hgauge : e * mdot (crossedA ((0 : ℝ) • basis 0))
      ((1 / m) • kinMom e (crossedS m e) crossedA ((0 : ℝ) • basis 0)) = 0 := by
    simp [crossedA, mdot]
  obtain ⟨F, hF, hd⟩ := semiclassical_P4 (ħ := ħ) (X := fun t : ℝ => t • basis 0) (τ := 0) hm
    (crossedS_contDiff m e) crossedA_differentiable (crossedL_differentiable m e _)
    (crossedL_eikonal hm e _) (crossedL_norm m e _) hρ hsolv hX hgauge
  simp only [zero_smul] at hF hd
  refine ⟨F, hF, ?_, hd⟩
  rw [hF.unique (crossed_field 0).1]
  exact (crossed_field 0).2

end Zitter
