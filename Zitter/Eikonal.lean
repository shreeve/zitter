/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Takabayasi

/-!
# P4 in the eikonal limit

Write a spinor as an amplitude times a phase rotor, `ψ = L R(2S/ħ) = L exp(−BS/ħ)`. Then the
coupled Dirac–Hestenes equation holds exactly when, at every point,

  `(∇S − eA) L − m L γ₀ = −ħ (∇L) iσ₃`  (`wkb_iff`).

The **eikonal limit** drops the right side, which is of order `ħ`: this is an approximation,
assumed, not derived. What it leaves is `p L = m L γ₀` with kinetic momentum `p = ∇S − eA`, so
`p² = m²` wherever `L ≠ 0` (`eikonal_hamiltonJacobi`): the Hamilton–Jacobi equation. From it:

* **The velocity half of P4 holds, in every gauge** (`eikonal_lorentz`). Along any curve tangent to
  `v = p/m`, `v̇ = (e/m) F·v` with `F = ∇∧A`: the Lorentz force, which P4 also gives
  (`field_velocity`). It is not vacuous: a null crossed field has a global solution
  (`crossed_shell`, `crossed_field`, `crossed_lorentz`).
* **The frequency of P4 holds only in a gauge** (`eikonal_phase_rate`). Along the flow the phase
  `2S/ħ` turns at `2(m + eA·v)/ħ`, which is P4's `ω = 2m/ħ` exactly where `e A·v = 0`, as for
  plane waves (`planeWave_P4_iff`).
* **The spin half of P4 is not fixed at this order** (`eikonal_spin_free`). If `L` solves
  `p L = m L γ₀`, so does `L W` for any `W` commuting with `γ₀`, at every point independently, and
  `W` turns the spin axis `Lγ₃L̃` freely. Spin precession needs the next order in `ħ`, the transport
  equation for `L`; that is not formalized here.
-/

noncomputable section

namespace Zitter

open CliffordAlgebra Real

/-- **The algebra of the Lorentz force.** If `H` is symmetric and `p · (∇H_μ − e ∂_μA) = 0` for
each `μ`, then `Σ p^μ (∇H_μ − e ∂_μA) = e F·p` with `F = ∇∧A`. -/
theorem lorentz_core (H : Fin 4 → Fin 4 → ℝ) (hH : ∀ μ ν, H μ ν = H ν μ) (dA : Fin 4 → Spacetime)
    (e : ℝ) (p : Spacetime) (hshell : ∀ μ, mdot p (grad (H μ) - e • dA μ) = 0) :
    vec (∑ μ, p μ • (grad (H μ) - e • dA μ)) = e • dotV (curl dA) (vec p) := by
  simp only [mdot, grad, η, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hshell
  have h0 := hshell 0
  have h1 := hshell 1
  have h2 := hshell 2
  have h3 := hshell 3
  simp only [curl, dotV, Fin.sum_univ_four, γup, grad, vec_eq, wedge, η, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, map_add, map_smul]
  sta_norm
  simp only [hH 1 0, hH 2 0, hH 3 0, hH 2 1, hH 3 1, hH 3 2] at h0 h1 h2 h3 ⊢
  match_scalars <;> first
    | ring1
    | linear_combination (1) * h0
    | linear_combination (-1) * h0
    | linear_combination (2) * h0
    | linear_combination (-2) * h0
    | linear_combination (1) * h1
    | linear_combination (-1) * h1
    | linear_combination (2) * h1
    | linear_combination (-2) * h1
    | linear_combination (1) * h2
    | linear_combination (-1) * h2
    | linear_combination (2) * h2
    | linear_combination (-2) * h2
    | linear_combination (1) * h3
    | linear_combination (-1) * h3

/-- The kinetic momentum `p = ∇S − eA` of a phase `S` in a potential `A`. -/
def kinMom (e : ℝ) (S : Spacetime → ℝ) (A : Spacetime → Spacetime) (x : Spacetime) : Spacetime :=
  gradOf S x - e • A x

theorem sum_basis (w : Spacetime) : w = ∑ μ, w μ • basis μ := by
  ext i; fin_cases i <;> simp [basis, Fin.sum_univ_four]

theorem hasDerivAt_kinMom {e : ℝ} {S : Spacetime → ℝ} {A : Spacetime → Spacetime}
    (hS : ContDiff ℝ 2 S) (hA : Differentiable ℝ A) {X : ℝ → Spacetime} {w : Spacetime} {τ : ℝ}
    (hX : HasDerivAt X w τ) :
    HasDerivAt (fun t => kinMom e S A (X t))
      (grad (fun ν => fderiv ℝ (fderiv ℝ S) (X τ) w (basis ν)) - e • fderiv ℝ A (X τ) w) τ := by
  have hd : Differentiable ℝ (fderiv ℝ S) :=
    (hS.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg : HasDerivAt (fun t => fderiv ℝ S (X t)) (fderiv ℝ (fderiv ℝ S) (X τ) w) τ :=
    (hd (X τ)).hasFDerivAt.comp_hasDerivAt τ hX
  have h1 : HasDerivAt (fun t => gradOf S (X t))
      (grad fun ν => fderiv ℝ (fderiv ℝ S) (X τ) w (basis ν)) τ := by
    rw [hasDerivAt_pi]
    intro ν
    have := (hg.clm_apply (hasDerivAt_const τ (basis ν))).const_mul (η ν)
    simpa [gradOf, grad] using this
  exact h1.sub (((hA (X τ)).hasFDerivAt.comp_hasDerivAt τ hX).const_smul e)

/-- The derivative of the kinetic momentum along `w`, as a sum over the partial derivatives
`H μ ν = ∂_μ∂_νS` and `∂_μA`. -/
theorem kinMom_deriv_sum (e : ℝ) (S : Spacetime → ℝ) (A : Spacetime → Spacetime)
    (x w : Spacetime) :
    grad (fun ν => fderiv ℝ (fderiv ℝ S) x w (basis ν)) - e • fderiv ℝ A x w =
      ∑ μ, w μ • (grad (fun ν => fderiv ℝ (fderiv ℝ S) x (basis μ) (basis ν)) -
        e • fderiv ℝ A x (basis μ)) := by
  conv_lhs => rw [sum_basis w]
  ext ν
  simp [grad, Fin.sum_univ_four, map_smul]
  ring

/-- The Hamilton–Jacobi equation `p² = m²` differentiated: `p · ∂_μp = 0`. -/
theorem shell_deriv {m e : ℝ} {S : Spacetime → ℝ} {A : Spacetime → Spacetime}
    (hS : ContDiff ℝ 2 S) (hA : Differentiable ℝ A) (hshell : ∀ y, Q (kinMom e S A y) = m ^ 2)
    (x : Spacetime) (μ : Fin 4) :
    mdot (kinMom e S A x) (grad (fun ν => fderiv ℝ (fderiv ℝ S) x (basis μ) (basis ν)) -
      e • fderiv ℝ A x (basis μ)) = 0 := by
  have hf := hasDerivAt_kinMom (e := e) hS hA (hasDerivAt_line x μ)
  simp only [zero_smul, add_zero] at hf
  set D := grad (fun ν => fderiv ℝ (fderiv ℝ S) x (basis μ) (basis ν)) - e • fderiv ℝ A x (basis μ)
  have hc := fun i => hasDerivAt_pi.1 hf i
  have hq := ((((hc 0).pow 2).sub ((hc 1).pow 2)).sub ((hc 2).pow 2)).sub ((hc 3).pow 2)
  have hfun : ((fun t : ℝ => kinMom e S A (x + t • basis μ) 0) ^ 2 -
      (fun t : ℝ => kinMom e S A (x + t • basis μ) 1) ^ 2 -
      (fun t : ℝ => kinMom e S A (x + t • basis μ) 2) ^ 2 -
      (fun t : ℝ => kinMom e S A (x + t • basis μ) 3) ^ 2) = fun _ => m ^ 2 := by
    funext t
    simp only [Pi.sub_apply, Pi.pow_apply]
    rw [← Q_apply, hshell]
  rw [hfun] at hq
  have := hq.unique (hasDerivAt_const (0 : ℝ) (m ^ 2))
  simp only [zero_smul, add_zero] at this
  simp only [mdot]
  linear_combination this / 2

/-- **The Lorentz force in the eikonal limit.** Let the phase `S` (twice differentiable) and the
potential `A` satisfy the Hamilton–Jacobi equation `(∇S − eA)² = m²`, and let `v = (∇S − eA)/m`.
Along any curve tangent to `v`, `v̇ = (e/m) F·v` with `F = ∇∧A`: the velocity half of P4, in
every gauge. -/
theorem eikonal_lorentz {m e : ℝ} {S : Spacetime → ℝ} {A : Spacetime → Spacetime}
    (hS : ContDiff ℝ 2 S) (hA : Differentiable ℝ A) (hshell : ∀ y, Q (kinMom e S A y) = m ^ 2)
    {X : ℝ → Spacetime} {τ : ℝ} (hX : HasDerivAt X ((1 / m) • kinMom e S A (X τ)) τ) :
    ∃ F, HasCurl A (X τ) F ∧ ∃ v', HasDerivAt (fun t => (1 / m) • kinMom e S A (X t)) v' τ ∧
      vec v' = (e / m) • dotV F (vec ((1 / m) • kinMom e S A (X τ))) := by
  set x := X τ
  set p := kinMom e S A x
  set H : Fin 4 → Fin 4 → ℝ := fun μ ν => fderiv ℝ (fderiv ℝ S) x (basis μ) (basis ν)
  set dA : Fin 4 → Spacetime := fun μ => fderiv ℝ A x (basis μ)
  have hsymm : ∀ μ ν, H μ ν = H ν μ := fun μ ν =>
    (hS.contDiffAt.isSymmSndFDerivAt (by simp)) (basis μ) (basis ν)
  refine ⟨curl dA, ⟨dA, fun μ => (hA x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (hasDerivAt_line x μ) (by simp), rfl⟩, _, (hasDerivAt_kinMom hS hA hX).const_smul (1 / m), ?_⟩
  rw [kinMom_deriv_sum]
  have hcore := lorentz_core H hsymm dA e p (fun μ => shell_deriv hS hA hshell x μ)
  change vec ((1 / m) • ∑ μ, ((1 / m) • p) μ • (grad (H μ) - e • dA μ)) = _
  have hsum : (∑ μ, ((1 / m) • p) μ • (grad (H μ) - e • dA μ)) =
      (1 / m) • ∑ μ, p μ • (grad (H μ) - e • dA μ) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_smul]
  rw [hsum, map_smul, map_smul, hcore]
  simp only [dotV, map_smul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
  module

/-- **The phase turns at `2(m + eA·v)/ħ` along the flow.** So the zitter frequency `ω = 2m/ħ`
of P4 holds in the eikonal limit exactly where `e A·v = 0`. -/
theorem eikonal_phase_rate {m e ħ : ℝ} (hm : m ≠ 0) {S : Spacetime → ℝ}
    {A : Spacetime → Spacetime} (hS : Differentiable ℝ S) {X : ℝ → Spacetime} {τ : ℝ}
    (hshell : Q (kinMom e S A (X τ)) = m ^ 2)
    (hX : HasDerivAt X ((1 / m) • kinMom e S A (X τ)) τ) :
    HasDerivAt (fun t => 2 * S (X t) / ħ)
      (2 * (m + e * mdot (A (X τ)) ((1 / m) • kinMom e S A (X τ))) / ħ) τ := by
  have h := (((hS (X τ)).hasFDerivAt.comp_hasDerivAt τ hX).const_mul 2).div_const ħ
  refine h.congr_deriv ?_
  set w := (1 / m) • kinMom e S A (X τ)
  have hg : fderiv ℝ S (X τ) w = mdot (gradOf S (X τ)) w := by
    conv_lhs => rw [sum_basis w]
    simp [mdot, gradOf, grad, η, Fin.sum_univ_four]
    ring
  have hp : gradOf S (X τ) = kinMom e S A (X τ) + e • A (X τ) := by simp [kinMom]
  have key : mdot (kinMom e S A (X τ) + e • A (X τ)) w = m + e * mdot (A (X τ)) w := by
    rw [Q_apply] at hshell
    simp only [w, mdot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination hshell
  rw [hg, hp, key]

/-- **The spin is not fixed at leading order.** If `L` solves the eikonal equation
`p L = m L γ₀`, so does `L W` for any `W` commuting with `γ₀`, which turns the spin axis
`Lγ₃L̃` freely. So the spin half of P4 needs the next order in `ħ`. -/
theorem eikonal_spin_free {m : ℝ} {p : Spacetime} {L W : STA}
    (h : vec p * L = m • (L * γ 0)) (hW : W * γ 0 = γ 0 * W) :
    vec p * (L * W) = m • (L * W * γ 0) := by
  rw [← mul_assoc, h, smul_mul_assoc, mul_assoc, mul_assoc, hW, ← mul_assoc]

/-! ## The exact equation for `ψ = L R(2S/ħ)` -/

/-- A spinor written as an amplitude `L` times the phase rotor `R(2S/ħ) = exp(−BS/ħ)`. -/
def wkbWave (L : Spacetime → STA) (S : Spacetime → ℝ) (ħ : ℝ) (x : Spacetime) : STA :=
  L x * rotor (2 * S x / ħ)

/-- The partial derivatives of `L R(2S/ħ)`. -/
theorem hasPartial_wkbWave {L : Spacetime → STA} {S : Spacetime → ℝ} {ħ : ℝ}
    (hL : Differentiable ℝ L) (hS : Differentiable ℝ S) (x : Spacetime) (μ : Fin 4) :
    HasPartial (wkbWave L S ħ) μ x
      (fderiv ℝ L x (basis μ) * rotor (2 * S x / ħ) -
        (fderiv ℝ S x (basis μ) / ħ) • (L x * rotor (2 * S x / ħ) * B)) := by
  rw [hasPartial_iff]
  have hl : HasDerivAt (fun t : ℝ => L (x + t • basis μ)) (fderiv ℝ L x (basis μ)) 0 :=
    (hL x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line x μ) (by simp)
  have hr := HasDerivAt.rotor_comp (((hasDerivAt_partial_fderiv hS x μ).const_mul 2).div_const ħ)
  have h := HasDerivAt.sta_mul hl hr
  simp only [zero_smul, add_zero] at h
  convert h using 1
  · rfl
  rw [mul_smul_comm, ← mul_assoc]
  rw [sub_eq_add_neg, add_comm, ← neg_smul]
  congr 2
  ring

/-- **The exact Dirac residual.** For `ψ = L R(2S/ħ)` in a potential `A`,
`∇ψ iσ₃ħ − eAψ − mψγ₀ = (ħ (∇L) iσ₃ + (∇S − eA) L − m L γ₀) R(2S/ħ)`. -/
theorem wkb_residual {m ħ e : ℝ} (hħ : ħ ≠ 0) {L : Spacetime → STA} {S : Spacetime → ℝ}
    (A : Spacetime → Spacetime) (x : Spacetime) :
    ħ • ((∑ μ, γup μ * (fderiv ℝ L x (basis μ) * rotor (2 * S x / ħ) -
        (fderiv ℝ S x (basis μ) / ħ) • (L x * rotor (2 * S x / ħ) * B))) * B) -
      e • (vec (A x) * wkbWave L S ħ x) - m • (wkbWave L S ħ x * γ 0) =
    (ħ • ((∑ μ, γup μ * fderiv ℝ L x (basis μ)) * B) + vec (kinMom e S A x) * L x -
      m • (L x * γ 0)) * rotor (2 * S x / ħ) := by
  simp only [wkbWave]
  set R := rotor (2 * S x / ħ)
  set P := ∑ μ, γup μ * fderiv ℝ L x (basis μ)
  have hg : (∑ μ, (fderiv ℝ S x (basis μ) / ħ) • γup μ) = (1 / ħ) • vec (gradOf S x) := by
    simp only [Fin.sum_univ_four, γup, gradOf, grad, vec_eq, η, smul_smul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    module
  have hsum : (∑ μ, γup μ * (fderiv ℝ L x (basis μ) * R -
      (fderiv ℝ S x (basis μ) / ħ) • (L x * R * B))) =
      P * R - (1 / ħ) • (vec (gradOf S x) * (L x * R * B)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, P, Finset.sum_mul, mul_assoc, mul_smul_comm]
    rw [← smul_mul_assoc, ← hg, Finset.sum_mul]
    simp only [smul_mul_assoc]
  have hRB : R * B = B * R := (rotor_comm_B _).symm
  have hRγ : R * γ 0 = γ 0 * R := rotor_comm_γ0 _
  rw [hsum]
  simp only [kinMom, map_sub, map_smul, sub_mul, add_mul, smul_mul_assoc, mul_assoc,
    smul_sub, hRB, hRγ, B_mul_B_mul, smul_smul, mul_neg, smul_neg]
  rw [show ħ * (1 / ħ) = 1 by field_simp, one_smul]
  abel

/-- **The coupled equation for `ψ = L R(2S/ħ)`.** It holds exactly when, at every point,
`(∇S − eA) L − m L γ₀ = −ħ (∇L) iσ₃`. The **eikonal limit** drops the right side, of order `ħ`. -/
theorem wkb_iff {m ħ e : ℝ} (hħ : ħ ≠ 0) {L : Spacetime → STA} {S : Spacetime → ℝ}
    (A : Spacetime → Spacetime) (hL : Differentiable ℝ L) (hS : Differentiable ℝ S) :
    DiracHestenesA m ħ e A (wkbWave L S ħ) ↔ (∀ x, wkbWave L S ħ x ∈ even Q) ∧
      ∀ x, vec (kinMom e S A x) * L x - m • (L x * γ 0) =
        -(ħ • ((∑ μ, γup μ * fderiv ℝ L x (basis μ)) * B)) := by
  refine and_congr_right fun _ => forall_congr' fun x => ?_
  have hR : rotor (2 * S x / ħ) * rotor (-(2 * S x / ħ)) = 1 := by
    rw [rotor_add, add_neg_cancel, rotor_zero]
  constructor
  · rintro ⟨D, hD, heq⟩
    have hD' : D = fun μ => fderiv ℝ L x (basis μ) * rotor (2 * S x / ħ) -
        (fderiv ℝ S x (basis μ) / ħ) • (L x * rotor (2 * S x / ħ) * B) :=
      funext fun μ => (hD μ).unique (hasPartial_wkbWave hL hS x μ)
    rw [hD'] at heq
    have h0 := wkb_residual (m := m) (e := e) hħ (L := L) (S := S) A x
    rw [heq, sub_self] at h0
    have h1 := congrArg (· * rotor (-(2 * S x / ħ))) h0
    simp only [zero_mul, mul_assoc, hR, mul_one] at h1
    rw [eq_neg_iff_add_eq_zero]
    convert h1.symm using 1
    abel
  · intro h
    refine ⟨_, fun μ => hasPartial_wkbWave hL hS x μ, ?_⟩
    have h0 := wkb_residual (m := m) (e := e) hħ (L := L) (S := S) A x
    rw [← sub_eq_zero, h0]
    rw [show ħ • ((∑ μ, γup μ * fderiv ℝ L x (basis μ)) * B) + vec (kinMom e S A x) * L x -
        m • (L x * γ 0) = 0 by rw [add_sub_assoc, h]; abel, zero_mul]

/-- **The eikonal equation implies Hamilton–Jacobi.** If `(∇S − eA) L = m L γ₀` with `L ≠ 0`,
then `(∇S − eA)² = m²`. -/
theorem eikonal_hamiltonJacobi {m e : ℝ} {S : Spacetime → ℝ} {A : Spacetime → Spacetime}
    {L : STA} {x : Spacetime} (hL : L ≠ 0) (h : vec (kinMom e S A x) * L = m • (L * γ 0)) :
    Q (kinMom e S A x) = m ^ 2 :=
  massShell hL h

/-- The Hamilton–Jacobi equation is a real condition: with `S = 0` and `A = 0`, `p² = 0`, not
`m²` for `m ≠ 0`. -/
theorem shell_not_automatic (e : ℝ) (x : Spacetime) :
    Q (kinMom e (fun _ => 0) (fun _ => 0) x) = 0 := by
  simp [kinMom, gradOf, grad, Q_apply]

/-! ## Non-vacuity: a crossed field -/

/-- A null crossed field: `A = (0, x⁰ − x³, 0, 0)`. -/
def crossedA (x : Spacetime) : Spacetime := ![0, x 0 - x 3, 0, 0]

/-- Its Hamilton–Jacobi phase `S = m x⁰ + e²(x⁰ − x³)³/6m`. -/
def crossedS (m e : ℝ) (x : Spacetime) : ℝ := m * x 0 + e ^ 2 * (x 0 - x 3) ^ 3 / (6 * m)

theorem crossedS_contDiff (m e : ℝ) : ContDiff ℝ 2 (crossedS m e) := by
  unfold crossedS; fun_prop

theorem crossedA_differentiable : Differentiable ℝ crossedA := by
  rw [differentiable_pi]
  intro i
  fin_cases i <;> simp only [crossedA, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero,
      differentiable_const, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val]
  fun_prop

theorem line_coord (y c : Spacetime) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => (y + t • c) i) (c i) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (c i)).const_add (y i)

theorem crossedS_line {m : ℝ} (hm : m ≠ 0) (e : ℝ) (y c : Spacetime) :
    HasDerivAt (fun t : ℝ => crossedS m e (y + t • c))
      (m * c 0 + e ^ 2 * (y 0 - y 3) ^ 2 * (c 0 - c 3) / (2 * m)) 0 := by
  have h := ((line_coord y c 0).const_mul m).add
    ((((line_coord y c 0).sub (line_coord y c 3)).pow 3).const_mul (e ^ 2) |>.div_const (6 * m))
  convert h using 1
  · funext t
    simp only [crossedS, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
  · simp only [Pi.sub_apply, zero_smul, add_zero]
    norm_num
    field_simp
    ring

theorem crossedS_fderiv {m : ℝ} (hm : m ≠ 0) (e : ℝ) (y c : Spacetime) :
    fderiv ℝ (crossedS m e) y c = m * c 0 + e ^ 2 * (y 0 - y 3) ^ 2 * (c 0 - c 3) / (2 * m) := by
  have hl : HasDerivAt (fun t : ℝ => y + t • c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const c).const_add y
  have h := ((crossedS_contDiff m e).differentiable (by norm_num) y).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  exact h.unique (crossedS_line hm e y c)

/-- The crossed field solves the Hamilton–Jacobi equation `(∇S − eA)² = m²` everywhere. -/
theorem crossed_shell {m : ℝ} (hm : m ≠ 0) (e : ℝ) (y : Spacetime) :
    Q (kinMom e (crossedS m e) crossedA y) = m ^ 2 := by
  rw [Q_apply]
  simp [kinMom, gradOf, grad, crossedS_fderiv hm, crossedA, η, basis]
  field_simp
  ring

/-- Its field `F = ∇∧A = γ₀∧γ₁ + γ₃∧γ₁` is not zero. -/
theorem crossed_field (y : Spacetime) :
    HasCurl crossedA y (γ 0 * γ 1 + γ 3 * γ 1) ∧ γ 0 * γ 1 + γ 3 * γ 1 ≠ 0 := by
  refine ⟨⟨fun μ => ![0, basis μ 0 - basis μ 3, 0, 0], fun μ => ?_, ?_⟩, ?_⟩
  · rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [crossedA] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [crossedA, Pi.sub_def] using (line_coord y (basis μ) 0).sub (line_coord y (basis μ) 3)
    · simpa [crossedA] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [crossedA] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simp only [curl, Fin.sum_univ_four, γup, wedge, vec_eq, η, basis]
    simp only [Fin.isValue, one_div, Matrix.cons_val_zero, one_smul, Pi.single_eq_same, ne_eq,
        Fin.reduceEq, not_false_eq_true, Pi.single_eq_of_ne, sub_zero, zero_smul,
        Matrix.cons_val_one, zero_add, Matrix.cons_val, add_zero, neg_smul, zero_ne_one, sub_self,
        mul_zero, mul_neg, zero_mul, neg_zero, smul_zero, zero_sub, neg_mul, neg_neg]
    sta_norm
    module
  · intro h
    have : (-1 / 2 : ℝ) • ((γ 0 * γ 1 + γ 3 * γ 1) * (γ 1 * γ 0) +
        γ 1 * γ 0 * (γ 0 * γ 1 + γ 3 * γ 1)) = 1 := by
      sta_norm
      module
    rw [h, zero_mul, mul_zero, add_zero, smul_zero] at this
    exact zero_ne_one this

/-- **Non-vacuity of `eikonal_lorentz`.** In the crossed field, along any curve tangent to
`v = (∇S − eA)/m`, `v̇ = (e/m) F·v` with `F = γ₀∧γ₁ + γ₃∧γ₁ ≠ 0`. -/
theorem crossed_lorentz {m : ℝ} (hm : m ≠ 0) (e : ℝ) {X : ℝ → Spacetime} {τ : ℝ}
    (hX : HasDerivAt X ((1 / m) • kinMom e (crossedS m e) crossedA (X τ)) τ) :
    ∃ v', HasDerivAt (fun t => (1 / m) • kinMom e (crossedS m e) crossedA (X t)) v' τ ∧
      vec v' = (e / m) • dotV (γ 0 * γ 1 + γ 3 * γ 1)
        (vec ((1 / m) • kinMom e (crossedS m e) crossedA (X τ))) := by
  obtain ⟨F, hF, h⟩ := eikonal_lorentz (crossedS_contDiff m e) crossedA_differentiable
    (crossed_shell hm e) hX
  rwa [hF.unique (crossed_field (X τ)).1] at h

end Zitter
