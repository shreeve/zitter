/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Gordon

/-!
# The field strength, and P4 from the coupled Dirac equation

**The field `F = ∇∧A`** (`curl`, `HasCurl`). A local gauge change `A ↦ A + c ∇χ` leaves `F`
unchanged when `χ` is twice continuously differentiable (`hasCurl_gauge`), because the second
derivatives of `χ` are symmetric (`curl_grad`). With `diracHestenesA_gauge` (Coupling.lean) this
gives the full statement: the gauge change maps solutions to solutions and keeps the field
(`gauge_keeps_field`). A constant potential has no field (`hasCurl_const`), so the potential that
absorbs the zitter rotation in `zitter_gauged_away` is a pure gauge. A linear potential gives the
uniform magnetic field `b iσ₃` used with P4 in `zitterInField_magnetic` (`hasCurl_magnetic`).

**P4 along a plane wave** (`planeWave_P4_iff`). Take a plane wave `ψ = S R(2p·x/ħ)` solving the
coupled equation in a constant potential `A₀`, so its field is `F = 0`, and restrict it to the
worldline `x = τ v` of its current, `v = S γ₀ S̃`. The frame rotor `R(τ) = ψ(τ v)` obeys P4 with
P2's frequency `ω = 2m/ħ` exactly when `e A₀·v = 0`. For every `A₀` it obeys the covariant form,
with `ω` replaced by `2(m + e A₀·v)/ħ` (`planeWave_P4_covariant`). So P4 holds only in a gauge
fixed along the worldline: when `e ≠ 0`, a potential with no field already breaks it
(`planeWave_P4_fails`). The reason is general: P4 involves `F` only, but a gauge change turns the
frame by an extra rotor and so shifts `ω` (`zitterInField_rephase`, `ZitterInField.freq_unique`).

**A free solution that violates P4** (`mixedWave_not_P4`). The free solution
`ψ = R(2m x⁰/ħ) (cosh α + sinh α γ₂γ₀)` (`mixedWave_solves`) has `ψψ̃ = 1`, so `ρ = 1` and
`β = 0` (`mixedWave_norm`). It is a superposition of a positive- and a negative-frequency plane
wave (`mixedWave_split`), and its current itself circulates (`mixedWave_current`). Its value along
any curve with `x⁰ = λτ` has the form `R(κτ) V`; for `α ≠ 0` no curve of that form obeys P4 in
zero field with `ω ≠ 0`, whatever `κ`. This includes the streamlines of its current: the current
is a unit vector with time component `cosh 2α`, so along a streamline `x⁰ = cosh(2α) τ` in proper
time `τ` (the streamline itself is not constructed here).

**What deriving P4 needs.** From these results, P4 follows from the coupled equation only under
assumptions the equation does not supply:

1. a choice of worldline, the streamline of the current;
2. a gauge with `e A·v = 0` along it, since P4 is written with `F` alone;
3. a single positive-frequency component: `β = 0` and `ρ = 1` are not enough
   (`mixedWave_not_P4`);
4. for `F ≠ 0`, an approximation that neglects derivatives of the amplitude (an eikonal or
   WKB limit). That case is treated in `Eikonal.lean`.
-/

noncomputable section

namespace Zitter

open CliffordAlgebra Real

/-! ## The field `F = ∇∧A` -/

/-- The curl `∇∧A = γ^μ ∧ ∂_μA`, from the partial derivatives `dA μ = ∂_μA`. -/
def curl (dA : Fin 4 → Spacetime) : STA := ∑ μ, wedge (γup μ) (vec (dA μ))

/-- `F` is the field `∇∧A` of the potential `A` at `x`. -/
def HasCurl (A : Spacetime → Spacetime) (x : Spacetime) (F : STA) : Prop :=
  ∃ dA : Fin 4 → Spacetime,
    (∀ μ, HasDerivAt (fun t : ℝ => A (x + t • basis μ)) (dA μ) 0) ∧ F = curl dA

/-- The field of a potential is unique. -/
theorem HasCurl.unique {A : Spacetime → Spacetime} {x : Spacetime} {F F' : STA}
    (h : HasCurl A x F) (h' : HasCurl A x F') : F = F' := by
  obtain ⟨d, hd, rfl⟩ := h
  obtain ⟨d', hd', rfl⟩ := h'
  rw [show d = d' from funext fun μ => (hd μ).unique (hd' μ)]

theorem curl_add (a b : Fin 4 → Spacetime) : curl (a + b) = curl a + curl b := by
  simp only [curl, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [Pi.add_apply, map_add, wedge, mul_add, add_mul]
  module

theorem curl_sub (a b : Fin 4 → Spacetime) : curl (a - b) = curl a - curl b := by
  simp only [curl, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [Pi.sub_apply, map_sub, wedge, mul_sub, sub_mul]
  module

theorem curl_smul (c : ℝ) (a : Fin 4 → Spacetime) : curl (c • a) = c • curl a := by
  simp only [curl, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [Pi.smul_apply, map_smul, wedge, mul_smul_comm, smul_mul_assoc]
  module

/-- **A gradient has no curl.** If `H μ ν = ∂_μ∂_νχ` is symmetric, `∇∧∇χ = 0`. -/
theorem curl_grad (H : Fin 4 → Fin 4 → ℝ) (hH : ∀ μ ν, H μ ν = H ν μ) :
    curl (fun μ => grad (H μ)) = 0 := by
  simp only [curl, Fin.sum_univ_four, γup, grad, vec_eq, wedge, η, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [hH 1 0, hH 2 0, hH 3 0, hH 2 1, hH 3 1, hH 3 2]
  sta_norm
  match_scalars <;> ring

/-- Without symmetry the curl need not vanish: the antisymmetric `H` below has curl `−2γ₀γ₁`. So
`curl_grad` uses its hypothesis. -/
theorem curl_grad_antisymm :
    curl (fun μ => grad (![![0, 1, 0, 0], ![-1, 0, 0, 0], 0, 0] μ)) = (-2 : ℝ) • (γ 0 * γ 1) := by
  simp only [curl, Fin.sum_univ_four, γup, grad, vec_eq, wedge, η, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
  sta_norm
  match_scalars <;> ring

/-- The gradient `∇χ` of a differentiable scalar, from its derivative. -/
def gradOf (χ : Spacetime → ℝ) (x : Spacetime) : Spacetime :=
  grad fun ν => fderiv ℝ χ x (basis ν)

theorem hasDerivAt_line (x : Spacetime) (μ : Fin 4) :
    HasDerivAt (fun t : ℝ => x + t • basis μ) (basis μ) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basis μ)).const_add x

/-- The partial derivative of a differentiable map `f` along `basis μ` is
`fderiv ℝ f x (basis μ)`. -/
theorem hasDerivAt_partial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Spacetime → F} {x : Spacetime} (hf : DifferentiableAt ℝ f x) (μ : Fin 4) :
    HasDerivAt (fun t : ℝ => f (x + t • basis μ)) (fderiv ℝ f x (basis μ)) 0 :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line x μ) (by simp)

/-- The partial derivatives of a differentiable `χ` are the components of its derivative. -/
theorem hasDerivAt_partial_fderiv {χ : Spacetime → ℝ} (hχ : Differentiable ℝ χ) (x : Spacetime)
    (μ : Fin 4) :
    HasDerivAt (fun t : ℝ => χ (x + t • basis μ)) (fderiv ℝ χ x (basis μ)) 0 :=
  hasDerivAt_partial (hχ x) μ

/-- The derivative of `gradOf χ` along a curve `X` with velocity `w`. -/
theorem hasDerivAt_gradOf_comp {χ : Spacetime → ℝ} (hχ : ContDiff ℝ 2 χ) {X : ℝ → Spacetime}
    {w : Spacetime} {τ : ℝ} (hX : HasDerivAt X w τ) :
    HasDerivAt (fun t => gradOf χ (X t))
      (grad fun ν => fderiv ℝ (fderiv ℝ χ) (X τ) w (basis ν)) τ := by
  have hd : Differentiable ℝ (fderiv ℝ χ) :=
    (hχ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg : HasDerivAt (fun t => fderiv ℝ χ (X t)) (fderiv ℝ (fderiv ℝ χ) (X τ) w) τ :=
    (hd (X τ)).hasFDerivAt.comp_hasDerivAt τ hX
  rw [hasDerivAt_pi]
  intro ν
  have := (hg.clm_apply (hasDerivAt_const τ (basis ν))).const_mul (η ν)
  simpa [gradOf, grad] using this

theorem hasDerivAt_gradOf {χ : Spacetime → ℝ} (hχ : ContDiff ℝ 2 χ) (x : Spacetime) (μ : Fin 4) :
    HasDerivAt (fun t : ℝ => gradOf χ (x + t • basis μ))
      (grad fun ν => fderiv ℝ (fderiv ℝ χ) x (basis μ) (basis ν)) 0 := by
  simpa using hasDerivAt_gradOf_comp hχ (hasDerivAt_line x μ)

/-- Adding a potential whose curl vanishes leaves the field unchanged. -/
theorem hasCurl_add {A G : Spacetime → Spacetime} {x : Spacetime} {dG : Fin 4 → Spacetime}
    (hG : ∀ μ, HasDerivAt (fun t : ℝ => G (x + t • basis μ)) (dG μ) 0) (h0 : curl dG = 0)
    {F : STA} : HasCurl (fun y => A y + G y) x F ↔ HasCurl A x F := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨d - dG, fun μ => ?_, ?_⟩
    · convert (hd μ).sub (hG μ) using 1
      funext t; simp
    rw [curl_sub, h0, sub_zero]
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d + dG, fun μ => (hd μ).add (hG μ), by rw [curl_add, h0, add_zero]⟩

/-- **A local gauge change leaves the field unchanged**: for twice continuously differentiable
`χ`, `A + c∇χ` and `A` have the same field `F = ∇∧A`. -/
theorem hasCurl_gauge {A : Spacetime → Spacetime} {χ : Spacetime → ℝ} (hχ : ContDiff ℝ 2 χ)
    (c : ℝ) (x : Spacetime) (F : STA) :
    HasCurl (fun y => A y + c • gradOf χ y) x F ↔ HasCurl A x F := by
  refine hasCurl_add (fun μ => (hasDerivAt_gradOf hχ x μ).const_smul c) ?_
  have hs := (hχ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  change curl (c • fun μ => grad fun ν => fderiv ℝ (fderiv ℝ χ) x (basis μ) (basis ν)) = 0
  rw [curl_smul, curl_grad _ fun μ ν => hs _ _, smul_zero]

/-- **Gauge covariance, complete.** For twice continuously differentiable `χ`, the change
`ψ ↦ ψ R(χ)`, `A ↦ A + (ħ/2e)∇χ` maps solutions of the coupled equation to solutions and back, and
leaves the field `F = ∇∧A` unchanged at every point. -/
theorem gauge_keeps_field {m ħ e : ℝ} (he : e ≠ 0) {A : Spacetime → Spacetime}
    {ψ : Spacetime → STA} {χ : Spacetime → ℝ} (hχ : ContDiff ℝ 2 χ) :
    (DiracHestenesA m ħ e (fun x => A x + (ħ / (2 * e)) • gradOf χ x)
        (fun x => ψ x * rotor (χ x)) ↔ DiracHestenesA m ħ e A ψ) ∧
      ∀ x F, HasCurl (fun y => A y + (ħ / (2 * e)) • gradOf χ y) x F ↔ HasCurl A x F :=
  ⟨diracHestenesA_gauge he (hasDerivAt_partial_fderiv (hχ.differentiable (by norm_num))),
    hasCurl_gauge hχ _⟩

/-- A constant potential has no field. -/
theorem hasCurl_const (A₀ x : Spacetime) : HasCurl (fun _ => A₀) x 0 :=
  ⟨fun _ => 0, fun _ => hasDerivAt_const _ _, by simp [curl, wedge]⟩

/-- The potential `A = (b/2)(x¹ γ₂ − x² γ₁)` of a uniform magnetic field. -/
def magneticPotential (b : ℝ) (x : Spacetime) : Spacetime := ![0, -(b / 2) * x 2, (b / 2) * x 1, 0]

theorem magneticPotential_add_smul (b : ℝ) (x y : Spacetime) (t : ℝ) :
    magneticPotential b (x + t • y) = magneticPotential b x + t • magneticPotential b y := by
  ext ν; fin_cases ν <;> simp [magneticPotential] <;> ring

/-- **The uniform magnetic field** `F = b iσ₃` (the field of `zitterInField_magnetic`) is the curl
of `magneticPotential b`. -/
theorem hasCurl_magnetic (b : ℝ) (x : Spacetime) : HasCurl (magneticPotential b) x (b • B) := by
  refine ⟨fun μ => magneticPotential b (basis μ), fun μ => ?_, ?_⟩
  · simp only [magneticPotential_add_smul]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (magneticPotential b (basis μ))).const_add
      (magneticPotential b x)
  · simp only [curl, Fin.sum_univ_four, magneticPotential, basis, γup, vec_eq, wedge, η, B,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.single_apply]
    simp only [Fin.isValue, one_div, one_smul, zero_smul, Fin.reduceEq, ↓reduceIte, mul_zero,
        add_zero, one_ne_zero, zero_mul, sub_self, smul_zero, neg_smul, mul_one, zero_add,
        Algebra.mul_smul_comm, neg_mul, smul_neg, mul_neg, Algebra.smul_mul_assoc, sub_neg_eq_add,
        smul_add, neg_neg, neg_zero]
    sta_norm
    match_scalars
    ring

/-- The field is not identically zero: for `b ≠ 0` the magnetic potential has a nonzero field. -/
theorem hasCurl_magnetic_ne_zero {b : ℝ} (hb : b ≠ 0) (x : Spacetime) :
    ¬ HasCurl (magneticPotential b) x 0 := fun h => by
  have := (hasCurl_magnetic b x).unique h
  rcases smul_eq_zero.mp this with h | h
  · exact hb h
  · exact B_ne_zero h

/-! ## P4 is not gauge invariant -/

/-- Turning the frame by an extra rotor `R(κτ)` shifts P4's frequency from `ω` to `ω + κ`. -/
theorem zitterInField_rephase {e m ω κ : ℝ} {F R : ℝ → STA} (h : ZitterInField e m ω F R) :
    ZitterInField e m (ω + κ) F (fun τ => R τ * rotor (κ * τ)) := by
  intro τ
  convert HasDerivAt.sta_mul (h τ) (hasDerivAt_rotor_lin κ τ) using 1
  simp only [smul_mul_assoc, sub_mul, mul_assoc, rotor_comm_B, mul_smul_comm]
  module

/-- P4 fixes the frequency: a frame that is invertible at some time obeys it for one `ω` only. -/
theorem ZitterInField.freq_unique {e m ω ω' : ℝ} {F R : ℝ → STA} (h : ZitterInField e m ω F R)
    (h' : ZitterInField e m ω' F R) {τ : ℝ} {L : STA} (hL : L * R τ = 1) : ω = ω' := by
  have h1 := (h τ).unique (h' τ)
  have h2 : ((ω' - ω) / 2) • B = 0 := by
    have := congrArg (L * ·) (sub_eq_zero.mpr h1)
    simp only [mul_sub, mul_smul_comm, ← mul_assoc, hL, one_mul, mul_zero] at this
    rw [← this]; module
  rcases smul_eq_zero.mp h2 with h | h
  · linarith
  · exact absurd h B_ne_zero

/-- For a constant spin `S`, `S R(κτ)` obeys P4 in zero field exactly when `κ = ω`. -/
theorem zitterInField_spin_rotor {S : STA} (hS : S ∈ spinGroup Q) (e m : ℝ) {ω κ : ℝ} :
    ZitterInField e m ω (fun _ => 0) (fun τ => S * rotor (κ * τ)) ↔ κ = ω := by
  have hfree : ZitterInField e m κ (fun _ => 0) (fun τ => S * rotor (κ * τ)) := by
    intro τ
    convert HasDerivAt.sta_mul (hasDerivAt_const τ S) (hasDerivAt_rotor_lin κ τ) using 1
    simp only [zero_mul, smul_zero, zero_sub, mul_assoc, neg_smul, add_zero, mul_neg,
      mul_smul_comm]
  constructor
  · intro h
    refine hfree.freq_unique h (τ := 0) (L := reverse S) ?_
    rw [mul_zero, rotor_zero, mul_one, spin_reverse_mul hS]
  · rintro rfl; exact hfree

/-! ## P4 along a plane wave -/

theorem mdot_sub_left (p q x : Spacetime) : mdot (p - q) x = mdot p x - mdot q x := by
  simp only [mdot, Pi.sub_apply]; ring

/-- Along the line `x = τ v`, a plane wave is `S R(κτ)` with `κ = 2p·v/ħ`. -/
theorem planeWave_line (S : STA) (p v : Spacetime) (ħ τ : ℝ) :
    planeWave S p ħ (τ • v) = S * rotor (2 * mdot p v / ħ * τ) := by
  rw [planeWave, mdot_smul_right, show 2 * (τ * mdot p v) / ħ = 2 * mdot p v / ħ * τ by ring]

/-- Along its worldline, a plane wave in a constant potential turns at `2(m + eA₀·v)/ħ`. -/
theorem planeWave_rate {S : STA} (hS : S ∈ spinGroup Q) {m ħ e : ℝ} (hħ : ħ ≠ 0)
    {p A₀ : Spacetime} (h : DiracHestenesA m ħ e (fun _ => A₀) (planeWave S p ħ)) :
    2 * mdot p (lorentz hS (basis 0)) / ħ =
      2 * (m + e * mdot A₀ (lorentz hS (basis 0))) / ħ := by
  have hc := covariant_frequency hS hħ h
  rw [mdot_sub_left, mdot_smul_left] at hc
  field_simp at hc ⊢
  linarith

/-- **The covariant form of P4 holds.** The frame rotor of a plane wave in a constant potential
obeys P4 with `F = 0` and frequency `2(m + eA₀·v)/ħ`. -/
theorem planeWave_P4_covariant {S : STA} (hS : S ∈ spinGroup Q) {m ħ e : ℝ} (hħ : ħ ≠ 0)
    {p A₀ : Spacetime} (h : DiracHestenesA m ħ e (fun _ => A₀) (planeWave S p ħ)) :
    ZitterInField e m (2 * (m + e * mdot A₀ (lorentz hS (basis 0))) / ħ) (fun _ => 0)
      (fun τ => planeWave S p ħ (τ • lorentz hS (basis 0))) := by
  simp only [planeWave_line]
  exact (zitterInField_spin_rotor hS e m).mpr (planeWave_rate hS hħ h)

/-- **P4 along a plane wave.** Let `ψ = S R(2p·x/ħ)` solve the coupled equation in a constant
potential `A₀` (field `F = 0`), with worldline `x = τv`, `v = Sγ₀S̃`. Its frame rotor `ψ(τv)` obeys
P4 with `F = 0` and P2's frequency `2m/ħ` exactly when `e A₀·v = 0`. -/
theorem planeWave_P4_iff {S : STA} (hS : S ∈ spinGroup Q) {m ħ e : ℝ} (hħ : ħ ≠ 0)
    {p A₀ : Spacetime} (h : DiracHestenesA m ħ e (fun _ => A₀) (planeWave S p ħ)) :
    ZitterInField e m (2 * m / ħ) (fun _ => 0)
        (fun τ => planeWave S p ħ (τ • lorentz hS (basis 0))) ↔
      e * mdot A₀ (lorentz hS (basis 0)) = 0 := by
  simp only [planeWave_line]
  rw [zitterInField_spin_rotor hS e m, planeWave_rate hS hħ h]
  constructor
  · intro h'; field_simp at h'; linarith
  · intro h'; rw [h', add_zero]

/-- **A potential with no field breaks P4.** For `e ≠ 0` there is a constant potential (field
zero) and a plane wave solving the coupled equation in it whose frame rotor fails P4 with `F = 0`
and `ω = 2m/ħ`. -/
theorem planeWave_P4_fails {m ħ e : ℝ} (hħ : ħ ≠ 0) (he : e ≠ 0) :
    ∃ p A₀ : Spacetime, DiracHestenesA m ħ e (fun _ => A₀) (planeWave 1 p ħ) ∧
      (∀ x, HasCurl (fun _ => A₀) x 0) ∧
      ¬ ZitterInField e m (2 * m / ħ) (fun _ => 0) (fun τ => planeWave 1 p ħ (τ • basis 0)) := by
  refine ⟨(m + e) • basis 0, basis 0, ?_, hasCurl_const _, ?_⟩
  · rw [coupledWave_iff hħ]
    refine ⟨one_mem _, ?_⟩
    rw [show (m + e) • basis 0 - e • basis 0 = m • basis 0 by module, map_smul]
    simp [γ]
  · simp only [planeWave_line]
    rw [zitterInField_spin_rotor (one_mem _) e m]
    intro h
    field_simp at h
    simp [mdot, basis] at h
    exact he (by linarith)

/-! ## A free solution with `ρ = 1`, `β = 0` that violates P4 -/

/-- The boost `cosh α + sinh α γ₂γ₀`. -/
def mixAmp (α : ℝ) : STA := cosh α • 1 + sinh α • (γ 2 * γ 0)

/-- `ψ = R(2m x⁰/ħ) (cosh α + sinh α γ₂γ₀)`. -/
def mixedWave (m ħ α : ℝ) (x : Spacetime) : STA := rotor (2 * m * x 0 / ħ) * mixAmp α

theorem mixAmp_mem_even (α : ℝ) : mixAmp α ∈ even Q := by
  exact add_mem (Subalgebra.smul_mem _ (one_mem _) _)
    (Subalgebra.smul_mem _ (vec_mul_vec_mem_even _ _) _)

/-- It is a superposition of a positive- and a negative-frequency plane wave. -/
theorem mixedWave_split (θ α : ℝ) :
    rotor θ * mixAmp α = cosh α • rotor θ + sinh α • (γ 2 * γ 0 * rotor (-θ)) := by
  simp only [mixAmp, rotor, B, neg_div, cos_neg, sin_neg]
  sta_norm
  match_scalars <;> ring

/-- `ψψ̃ = 1`: the density is `ρ = 1` and the Takabayasi angle is `β = 0`. -/
theorem mixedWave_norm (m ħ α : ℝ) (x : Spacetime) :
    mixedWave m ħ α x * reverse (mixedWave m ħ α x) = 1 := by
  have hV : mixAmp α * reverse (mixAmp α) = 1 := by
    simp only [mixAmp, map_add, map_smul, reverse.map_one, reverse.map_mul, reverse_γ]
    sta_norm
    match_scalars <;> first | ring1 | linear_combination Real.cosh_sq_sub_sinh_sq α
  rw [mixedWave, reverse.map_mul, mul_assoc, ← mul_assoc (mixAmp α), hV, one_mul,
    rotor_mul_reverse]

/-- The current `ψγ₀ψ̃ = cosh 2α γ₀ + sinh 2α (cos θ γ₂ − sin θ γ₁)`, `θ = 2m x⁰/ħ`, circulates. -/
theorem mixedWave_current (m ħ α : ℝ) (x : Spacetime) :
    mixedWave m ħ α x * γ 0 * reverse (mixedWave m ħ α x) =
      cosh (2 * α) • γ 0 + sinh (2 * α) •
        (cos (2 * m * x 0 / ħ) • γ 2 - sin (2 * m * x 0 / ħ) • γ 1) := by
  have hV : mixAmp α * γ 0 * reverse (mixAmp α) = cosh (2 * α) • γ 0 + sinh (2 * α) • γ 2 := by
    simp only [mixAmp, map_add, map_smul, reverse.map_one, reverse.map_mul, reverse_γ, cosh_two_mul,
      sinh_two_mul]
    sta_norm
    match_scalars <;> ring
  have : mixedWave m ħ α x * γ 0 * reverse (mixedWave m ħ α x) =
      rotor (2 * m * x 0 / ħ) * (mixAmp α * γ 0 * reverse (mixAmp α)) *
        reverse (rotor (2 * m * x 0 / ħ)) := by
    simp only [mixedWave, reverse.map_mul, mul_assoc]
  rw [this, hV, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    rotor_γ0, rotor_γ2]

theorem mixAmp_anticomm_B (α : ℝ) : B * mixAmp α = mixAmp (-α) * B := by
  simp only [mixAmp, B, cosh_neg, sinh_neg]
  sta_norm
  match_scalars <;> ring

/-- **The free equation is satisfied.** -/
theorem mixedWave_solves {m ħ : ℝ} (hħ : ħ ≠ 0) (α : ℝ) : DiracHestenes m ħ (mixedWave m ħ α) := by
  refine ⟨fun x => mul_mem (rotor_mem_even _) (mixAmp_mem_even α), fun x => ?_⟩
  set θ := 2 * m * x 0 / ħ
  refine ⟨fun μ => (-(m * basis μ 0 / ħ) • (rotor θ * B)) * mixAmp α, fun μ => ?_, ?_⟩
  · rw [hasPartial_iff]
    have hf : HasDerivAt (fun t : ℝ => 2 * m * (x + t • basis μ) 0 / ħ)
        (2 * m * basis μ 0 / ħ) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const (basis μ 0)).const_add (x 0)).const_mul (2 * m)
      simpa [add_mul, mul_add] using this.div_const ħ
    have := HasDerivAt.sta_mul (HasDerivAt.rotor_comp hf) (hasDerivAt_const (0 : ℝ) (mixAmp α))
    convert this using 1
    · simp [mixedWave]
    · simp only [mul_zero, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basis]
      simp [θ, mul_div_assoc]
      congr 1; ring
  · simp only [Fin.sum_univ_four, γup, η, basis, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.single_apply]
    simp only [Fin.reduceEq, ite_false, ite_true, zero_div, neg_zero,
      zero_smul, zero_mul, mul_zero, add_zero, one_smul, mul_one]
    have key : γ 0 * (rotor θ * B * mixAmp α) * B = -(rotor θ * mixAmp α * γ 0) := by
      simp only [rotor, mixAmp, B]; sta_norm; match_scalars <;> ring
    simp only [smul_mul_assoc, mul_smul_comm]
    rw [key, smul_smul, smul_neg, show ħ * -(m / ħ) = -m by field_simp, neg_smul, neg_neg]
    rfl

theorem γ20_ne_zero : γ 2 * γ 0 ≠ 0 := by
  intro h
  have : γ 2 * γ 0 * (γ 2 * γ 0) = 1 := by sta_norm
  rw [h, zero_mul] at this
  exact zero_ne_one this

/-- **P4 fails for this solution.** For `α ≠ 0` and `ω ≠ 0`, no curve
`R(κτ)(cosh α + sinh α γ₂γ₀)` obeys P4 in zero field, whatever the rate `κ`. -/
theorem mixedWave_not_P4 {α : ℝ} (hα : α ≠ 0) (e m : ℝ) {ω : ℝ} (hω : ω ≠ 0) (κ : ℝ) :
    ¬ ZitterInField e m ω (fun _ => 0) (fun τ => rotor (κ * τ) * mixAmp α) := by
  intro h
  have h0 := (h 0).unique
    (HasDerivAt.sta_mul (hasDerivAt_rotor_lin κ 0) (hasDerivAt_const (0 : ℝ) (mixAmp α)))
  simp only [mul_zero, rotor_zero, one_mul, zero_mul, smul_zero, zero_sub, zero_add] at h0
  have hX : (ω / 2) • (mixAmp α * B) = (κ / 2) • (B * mixAmp α) := by
    rw [← neg_inj, h0, neg_smul, neg_mul, smul_mul_assoc]
  have k1 : B * (mixAmp α * B) + mixAmp α * B * B = (-2 * cosh α) • (1 : STA) := by
    simp only [mixAmp, B]; sta_norm; match_scalars <;> ring
  have k2 : B * (B * mixAmp α) + B * mixAmp α * B = (-2 * cosh α) • (1 : STA) := by
    simp only [mixAmp, B]; sta_norm; match_scalars <;> ring
  have k3 : B * (mixAmp α * B) - mixAmp α * B * B = (2 * sinh α) • (γ 2 * γ 0) := by
    simp only [mixAmp, B]; sta_norm; match_scalars <;> ring
  have k4 : B * (B * mixAmp α) - B * mixAmp α * B = (-2 * sinh α) • (γ 2 * γ 0) := by
    simp only [mixAmp, B]; sta_norm; match_scalars <;> ring
  have hf := congrArg (fun Y => B * Y + Y * B) hX
  have hg := congrArg (fun Y => B * Y - Y * B) hX
  simp only [mul_smul_comm, smul_mul_assoc, ← smul_add, ← smul_sub] at hf hg
  rw [k1, k2, smul_smul, smul_smul] at hf
  rw [k3, k4, smul_smul, smul_smul] at hg
  have hc := smul_left_injective ℝ one_ne_zero hf
  have hs := smul_left_injective ℝ γ20_ne_zero hg
  have hcosh := cosh_pos α
  have hsinh : sinh α ≠ 0 := fun h => hα (Real.sinh_eq_zero.mp h)
  have e1 : ω = κ := by
    have : (ω - κ) * cosh α = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have e2 : ω = -κ := by
    have : (ω + κ) * sinh α = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hsinh
  exact hω (by linarith)

end Zitter
