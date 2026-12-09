/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Transport

/-!
# The Belinfante term, derived from the Dirac equation

The Belinfante momentum `½∇×s` is derived from the Tetrode tensor `T_ν` and the coupled
Dirac–Hestenes equation, at every point.

**The antisymmetric part is the curl of the spin** (`tetrode_skew`). For a solution,
`Σ γ^ν ∧ T_ν = I(∇∧s)`, with `s = (ħ/2)ψγ₃ψ̃` the spin vector. For a vector-valued tensor this
bivector is its antisymmetric part: `T_ν + ½(Σ γ^λ ∧ T_λ)·γ_ν = ½(T_ν + T̄_ν)` (`tensor_split`).
The `eA` terms cancel, so the result holds in any field.

**The Belinfante tensor** (`belinfanteT`). `T_B(γ_ν) = T_ν + ½ (I∇∧s)·γ_ν`:

* it is the symmetric part `½(T + T̄)` of the Tetrode tensor (`belinfante_split`), hence
  symmetric (`belinfante_symmetric`);
* the added term is a divergence `Σ_λ ∂_λ K(γ^λ, γ_ν)` of the superpotential
  `K(a, b) = −½(a·S)·b` of the spin trivector `S = Is` (`improvement_eq_div`), antisymmetric in
  `a, b` (`superpot_antisymm`): Belinfante's form, with Dirac's totally antisymmetric spin
  current;
* its momentum density is the Tetrode one plus `½∇×s` (`belinfante_momentum`), with the spatial
  curl of the spin vector.

`belinfante_derived` collects these for a solution. On a time slice, `belinfante_slice` writes
the flow as `½ curl3 s⃗`, the field of `belinfante_angular_momentum`, whose orbital angular
momentum is `∫ s⃗`.

**Non-vacuity** (`tetrode_not_symmetric`). A rest wave plus a wave moving along `x¹`, both of
positive energy, has `∇×s = (0, 0, 75m/32, 0)` at a point; there the Tetrode tensor is not
symmetric and the Belinfante flow is not zero.

The input from standard theory is that `tetrode` is Dirac's canonical tensor.
-/

noncomputable section

namespace Zitter

open CliffordAlgebra Real

/-! ## Spin vector, its derivatives, and vector parts -/

/-- `Σ γ^ν ∧ X_ν`. -/
def wedgeSum (X : Fin 4 → STA) : STA := ∑ ν, wedge (γup ν) (X ν)

/-- The spin vector `s = (ħ/2) ψ γ₃ ψ̃`. -/
def spinVec (ħ : ℝ) (ψx : STA) : STA := (ħ / 2) • (ψx * γ 3 * reverse ψx)

/-- The partial derivative `∂_μ s = (ħ/2)(∂_μψ γ₃ ψ̃ + ψ γ₃ ∂_μψ~)`. -/
def dspin (ħ : ℝ) (ψx D : STA) : STA := (ħ / 2) • (D * γ 3 * reverse ψx + ψx * γ 3 * reverse D)

theorem hasPartial_spinVec {ψ : Spacetime → STA} {μ : Fin 4} {x : Spacetime} {D : STA}
    (hD : HasPartial ψ μ x D) (ħ : ℝ) :
    HasPartial (fun y => spinVec ħ (ψ y)) μ x (dspin ħ (ψ x) D) := by
  rw [hasPartial_iff] at hD ⊢
  have hψγ := HasDerivAt.sta_mul hD (hasDerivAt_const (0 : ℝ) (γ 3))
  have h := (HasDerivAt.sta_mul hψγ (HasDerivAt.sta_reverse hD)).const_smul (ħ / 2)
  convert h using 1
  · funext t; simp [spinVec]
  · simp only [dspin, mul_zero, zero_add, zero_smul, add_zero]
    module

/-- Partial derivatives of an even field are even. -/
theorem HasPartial.mem_even {ψ : Spacetime → STA} {μ : Fin 4} {x : Spacetime} {D : STA}
    (hψ : ∀ y, ψ y ∈ even Q) (hD : HasPartial ψ μ x D) : D ∈ even Q := by
  by_contra hn
  obtain ⟨φ, hφD, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := Subalgebra.toSubmodule (even Q)) hn inferInstance
  have h0 : ∀ y, φ (ψ y) = 0 := fun y => by
    have : φ (ψ y) ∈ (Subalgebra.toSubmodule (even Q)).map φ := ⟨ψ y, hψ y, rfl⟩
    rw [hφ] at this; exact this
  have hd := hD φ
  simp only [h0] at hd
  exact hφD ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).unique hd).symm

/-- `y γₖ z̃ + z γₖ ỹ` is a vector for even `y`, `z` and `k ∈ {0, 3}`. -/
theorem polar_vec {y z : STA} (hy : y ∈ even Q) (hz : z ∈ even Q) :
    (∃ v, y * γ 0 * reverse z + z * γ 0 * reverse y = vec v) ∧
      ∃ v, y * γ 3 * reverse z + z * γ 3 * reverse y = vec v := by
  obtain ⟨c, rfl⟩ := exists_spinorOf hy
  obtain ⟨d, rfl⟩ := exists_spinorOf hz
  have hsum : spinorOf c + spinorOf d = spinorOf (c + d) := by
    simp only [spinorOf, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have key : ∀ k, spinorOf c * γ k * reverse (spinorOf d) + spinorOf d * γ k * reverse (spinorOf c)
      = spinorOf (c + d) * γ k * reverse (spinorOf (c + d)) -
        spinorOf c * γ k * reverse (spinorOf c) - spinorOf d * γ k * reverse (spinorOf d) := by
    intro k
    rw [← hsum, map_add]
    noncomm_ring
  refine ⟨⟨currentOf (c + d) - currentOf c - currentOf d, ?_⟩,
    ⟨spinOf (c + d) - spinOf c - spinOf d, ?_⟩⟩
  · rw [key, spinorOf_current, spinorOf_current, spinorOf_current, map_sub, map_sub]
  · rw [key, spinorOf_spin, spinorOf_spin, spinorOf_spin, map_sub, map_sub]

/-! ## The antisymmetric part of the Tetrode tensor -/

theorem γup_mul_I (ν : Fin 4) (X : STA) : γup ν * (I * X) = -(I * (γup ν * X)) := by
  simp only [γup, smul_mul_assoc, mul_smul_comm, ← mul_assoc, γ_mul_I, neg_mul, smul_neg]

theorem sum_η_γup (a : Spacetime) : ∑ ν, (η ν * a ν) • γup ν = vec a := by
  rw [vec_eq]
  simp only [Fin.sum_univ_four, γup, smul_smul]
  simp [η]

/-- The algebra behind `tetrode_skew`, with `W_ν = ∂_νψ γ₃ ψ̃`, `W̃_ν`, `J` and `ψψ̃` as atoms. -/
theorem skew_core {m ħ e : ℝ} (a : Spacetime) (W Wr : Fin 4 → STA) (J Ω : STA)
    (hZ : ħ • ∑ ν, γup ν * W ν = m • (I * Ω) + e • (I * (vec a * J)))
    (hZr : ħ • ∑ ν, Wr ν * γup ν = m • (I * Ω) + e • (I * (J * vec a))) :
    wedgeSum (fun ν => (ħ / 2) • (I * (W ν - Wr ν)) - (e * (η ν * a ν)) • J) =
      I * wedgeSum (fun ν => (ħ / 2) • (W ν + Wr ν)) := by
  have step : wedgeSum (fun ν => (ħ / 2) • (I * (W ν - Wr ν)) - (e * (η ν * a ν)) • J) =
      I * wedgeSum (fun ν => (ħ / 2) • (W ν + Wr ν)) +
        ((-(1 / 2 : ℝ)) • (I * (ħ • ∑ ν, γup ν * W ν - ħ • ∑ ν, Wr ν * γup ν)) -
          (e / 2) • ((∑ ν, (η ν * a ν) • γup ν) * J - J * ∑ ν, (η ν * a ν) • γup ν)) := by
    simp only [wedgeSum, wedge, Fin.sum_univ_four, mul_add, mul_sub, add_mul, sub_mul,
      smul_mul_assoc, mul_smul_comm, mul_assoc, γup_mul_I, smul_add, smul_sub, smul_neg]
    module
  rw [step, hZ, hZr, sum_η_γup]
  simp only [mul_sub, mul_add, mul_smul_comm, ← mul_assoc, I_mul_I, neg_mul, one_mul,
    smul_neg]
  module

theorem B_γ0_mul (X : STA) : B * (γ 0 * X) = I * (γ 3 * X) := by
  rw [← mul_assoc, ← mul_assoc]; congr 1; simp only [B, I]; sta_norm

theorem B_γ3_mul (X : STA) : B * (γ 3 * X) = I * (γ 0 * X) := by
  rw [← mul_assoc, ← mul_assoc]; congr 1; simp only [B, I]; sta_norm

/-- Moving `I` to the left past an element that commutes with it. -/
theorem comm_I_mul {y : STA} (hy : y ∈ even Q) (X : STA) : y * (I * X) = I * (y * X) := by
  rw [← mul_assoc, ← mul_assoc, (commute_I_even hy).eq]

theorem vec_I_mul (v : Spacetime) (X : STA) : vec v * (I * X) = -(I * (vec v * X)) := by
  rw [← mul_assoc, vec_mul_I, neg_mul, mul_assoc]

theorem γ_I_mul (k : Fin 4) (X : STA) : γ k * (I * X) = -(I * (γ k * X)) := by
  rw [← mul_assoc, γ_mul_I, neg_mul, mul_assoc]

/-- **The antisymmetric part of the Tetrode tensor is the curl of the spin.** At a point where
`ψ` satisfies the coupled Dirac–Hestenes equation, `Σ γ^ν ∧ T_ν = I (∇∧s)`, with
`s = (ħ/2) ψγ₃ψ̃` and `∂_μ s` given by `dspin`. -/
theorem tetrode_skew {m ħ e : ℝ} (a : Spacetime) {ψx : STA} {D : Fin 4 → STA}
    (hψ : ψx ∈ even Q) (hD : ∀ μ, D μ ∈ even Q)
    (heq : ħ • ((∑ μ, γup μ * D μ) * B) - e • (vec a * ψx) = m • (ψx * γ 0)) :
    wedgeSum (tetrode ħ e a ψx D) = I * wedgeSum (fun μ => dspin ħ ψx (D μ)) := by
  have hψr := reverse_mem_even hψ
  have hDr : ∀ μ, reverse (D μ) ∈ even Q := fun μ => reverse_mem_even (hD μ)
  have hT : ∀ ν, tetrode ħ e a ψx D ν =
      (ħ / 2) • (I * (D ν * (γ 3 * reverse ψx) - ψx * (γ 3 * reverse (D ν)))) -
        (e * (η ν * a ν)) • (ψx * (γ 0 * reverse ψx)) := by
    intro ν
    simp only [tetrode, reverse.map_mul, reverse_reverse, reverse_γ, reverse_I, mul_assoc,
      B_γ0_mul, comm_I_mul (hD ν), (commute_I_even (hDr ν)).eq.symm, γ_I_mul, mul_neg,
      comm_I_mul hψ]
    rw [mul_sub]; module
  have hS : ħ • (∑ μ, γup μ * D μ) = -((m • (ψx * γ 0) + e • (vec a * ψx)) * B) := by
    rw [← sub_eq_iff_eq_add.mp heq]
    simp only [smul_mul_assoc, mul_assoc, B_mul_B, mul_neg, mul_one, smul_neg, neg_neg]
  have hZ : ħ • ∑ ν, γup ν * (D ν * (γ 3 * reverse ψx)) =
      m • (I * (ψx * reverse ψx)) + e • (I * (vec a * (ψx * (γ 0 * reverse ψx)))) := by
    have : ∑ ν, γup ν * (D ν * (γ 3 * reverse ψx)) = (∑ μ, γup μ * D μ) * (γ 3 * reverse ψx) := by
      simp only [Finset.sum_mul, mul_assoc]
    rw [this, ← smul_mul_assoc, hS]
    simp only [add_mul, neg_mul, smul_mul_assoc, mul_assoc, B_γ3_mul, γ_I_mul, γ0_mul_γ0_mul,
      comm_I_mul hψ, vec_I_mul, mul_neg]
    module
  have hZr : ħ • ∑ ν, ψx * (γ 3 * reverse (D ν)) * γup ν =
      m • (I * (ψx * reverse ψx)) + e • (I * (ψx * (γ 0 * reverse ψx) * vec a)) := by
    have hr := congrArg reverse hZ
    simp only [map_smul, map_sum, map_add, reverse.map_mul, reverse_reverse, reverse_γ,
      reverse_γup, reverse_I, reverse_ι, mul_assoc] at hr
    have hιI : ∀ v, (ι Q v : STA) * I = -(I * vec v) := vec_mul_I
    simp only [mul_assoc, hr, (commute_I_even hψr).eq.symm, hιI, mul_neg, comm_I_mul hψr,
      γ_I_mul, comm_I_mul hψ, neg_neg]
  have h1 : tetrode ħ e a ψx D = fun ν =>
      (ħ / 2) • (I * (D ν * (γ 3 * reverse ψx) - ψx * (γ 3 * reverse (D ν)))) -
        (e * (η ν * a ν)) • (ψx * (γ 0 * reverse ψx)) := funext hT
  have h2 : (fun μ => dspin ħ ψx (D μ)) = fun ν =>
      (ħ / 2) • (D ν * (γ 3 * reverse ψx) + ψx * (γ 3 * reverse (D ν))) := by
    funext ν; simp only [dspin, mul_assoc]
  rw [h1, h2]
  exact skew_core a _ _ _ _ hZ hZr

/-! ## Symmetric tensors -/

/-- The adjoint `T̄(γ_ν) = Σ_λ (γ_ν·T_λ) γ^λ` of `T(γ_ν) = T_ν`, with
`γ_ν·T_λ = ½(γ_ν T_λ + T_λ γ_ν)`. -/
def adjoint (T : Fin 4 → STA) (ν : Fin 4) : STA :=
  ∑ l, ((1 / 2 : ℝ) • (γ ν * T l + T l * γ ν)) * γup l

/-- `T` is symmetric: `γ_μ·T_ν = γ_ν·T_μ`, that is `T_{μν} = T_{νμ}`. -/
def IsSymmetric (T : Fin 4 → STA) : Prop :=
  ∀ μ ν, γ μ * T ν + T ν * γ μ = γ ν * T μ + T μ * γ ν

/-- For a vector-valued `T`, the bivector `Σ γ^λ ∧ T_λ` measures the antisymmetric part:
`T_ν + ½ (Σ γ^λ ∧ T_λ)·γ_ν = ½ (T_ν + T̄_ν)`. -/
theorem tensor_split (t : Fin 4 → Spacetime) (ν : Fin 4) :
    vec (t ν) + (1 / 2 : ℝ) • dotV (wedgeSum fun l => vec (t l)) (γ ν) =
      (1 / 2 : ℝ) • (vec (t ν) + adjoint (fun l => vec (t l)) ν) := by
  fin_cases ν <;>
  · simp only [wedgeSum, wedge, adjoint, dotV, Fin.sum_univ_four, vec_eq, γup, η,
      Fin.reduceFinMk, Fin.isValue]
    simp only [Fin.isValue, one_div, Matrix.cons_val_zero, one_smul, Matrix.cons_val_one, neg_smul,
        neg_mul, mul_neg, sub_neg_eq_add, smul_add, smul_neg, Matrix.cons_val]
    sta_norm
    match_scalars <;> ring

/-- `γ_μ·T̄_ν = γ_ν·T_μ` for a vector-valued `T`. -/
theorem adjoint_comp (t : Fin 4 → Spacetime) (μ ν : Fin 4) :
    γ μ * adjoint (fun l => vec (t l)) ν + adjoint (fun l => vec (t l)) ν * γ μ =
      γ ν * vec (t μ) + vec (t μ) * γ ν := by
  fin_cases μ <;> fin_cases ν <;>
  · simp only [adjoint, Fin.sum_univ_four, vec_eq, γup, η, Fin.reduceFinMk, Fin.isValue]
    simp only [Fin.isValue, one_div, smul_add, Matrix.cons_val_zero, one_smul, Matrix.cons_val_one,
        neg_smul, mul_neg, Matrix.cons_val]
    sta_norm
    match_scalars <;> ring

/-- `T + T̄` is symmetric. -/
theorem isSymmetric_add_adjoint (t : Fin 4 → Spacetime) :
    IsSymmetric fun ν => vec (t ν) + adjoint (fun l => vec (t l)) ν := by
  intro μ ν
  have h1 := adjoint_comp t μ ν
  have h2 := adjoint_comp t ν μ
  simp only [mul_add, add_mul]
  rw [add_add_add_comm, h1, add_add_add_comm (γ ν * vec (t μ)), h2]
  abel

theorem adjoint_add (T M : Fin 4 → STA) (ν : Fin 4) :
    adjoint (fun l => T l + M l) ν = adjoint T ν + adjoint M ν := by
  simp only [adjoint, mul_add, add_mul, smul_add, Finset.sum_add_distrib]
  abel

/-! ## The Belinfante improvement -/

/-- The spatial curl `(0, ∂₂s³ − ∂₃s², ∂₃s¹ − ∂₁s³, ∂₁s² − ∂₂s¹)` of `s`, from the partial
derivatives `v μ = ∂_μ s` (contravariant components, `∂_j = ∂/∂xʲ`). -/
def spatialCurl (v : Fin 4 → Spacetime) : Spacetime :=
  ![0, v 2 3 - v 3 2, v 3 1 - v 1 3, v 1 2 - v 2 1]

/-- The improvement `M_ν = −½ γ_ν·Ω = ½ Ω·γ_ν` added to the Tetrode tensor; for the Belinfante
tensor `Ω = I(∇∧s)`. -/
def improvement (Ω : STA) (ν : Fin 4) : STA := (1 / 2 : ℝ) • dotV Ω (γ ν)

/-- **The improvement carries momentum `½∇×s`.** Its momentum density `M̄(γ₀)` is half the
spatial curl of `s`. -/
theorem improvement_momentum (v : Fin 4 → Spacetime) :
    adjoint (improvement (I * wedgeSum fun μ => vec (v μ))) 0 =
      (1 / 2 : ℝ) • vec (spatialCurl v) := by
  simp only [adjoint, improvement, wedgeSum, wedge, dotV, Fin.sum_univ_four, vec_eq, γup, η,
    spatialCurl, I]
  simp only [one_div, Fin.isValue, Matrix.cons_val_zero, one_smul, Matrix.cons_val_one, neg_smul,
      neg_mul, mul_neg, sub_neg_eq_add, smul_add, smul_neg, Matrix.cons_val, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, zero_smul, zero_add]
  sta_norm
  match_scalars <;> ring

/-- The dot product `a·S = ½(aS + Sa)` of a vector with a trivector. -/
def dotT (a S : STA) : STA := (1 / 2 : ℝ) • (a * S + S * a)

/-- The Belinfante superpotential `K(a, b) = −½ (a·S)·b` of the spin trivector `S = Is`. -/
def superpot (S a b : STA) : STA := -(1 / 2 : ℝ) • dotV (dotT a S) b

theorem superpot_add_left (S a a' b : STA) :
    superpot S (a + a') b = superpot S a b + superpot S a' b := by
  simp only [superpot, dotT, dotV, mul_add, add_mul, smul_add, smul_sub]
  module

theorem superpot_smul_left (S : STA) (c : ℝ) (a b : STA) :
    superpot S (c • a) b = c • superpot S a b := by
  simp only [superpot, dotT, dotV, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, smul_add,
    smul_sub]
  module

theorem superpot_add_right (S a b b' : STA) :
    superpot S a (b + b') = superpot S a b + superpot S a b' := by
  simp only [superpot, dotV, mul_add, add_mul, smul_add, smul_sub]
  module

theorem superpot_smul_right (S : STA) (c : ℝ) (a b : STA) :
    superpot S a (c • b) = c • superpot S a b := by
  simp only [superpot, dotV, smul_mul_assoc, mul_smul_comm, smul_sub]
  module

/-- The superpotential is antisymmetric in its two vector slots. -/
theorem superpot_antisymm (s a b : Spacetime) :
    superpot (I * vec s) (vec a) (vec b) = -superpot (I * vec s) (vec b) (vec a) := by
  have basis_case : ∀ i j : Fin 4, superpot (I * vec s) (γ i) (γ j) =
      -superpot (I * vec s) (γ j) (γ i) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [superpot, dotT, dotV, vec_eq, I] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> sta_norm <;>
      match_scalars <;> ring
  have key : ∀ (a : Spacetime) (j : Fin 4), superpot (I * vec s) (vec a) (γ j) =
      -superpot (I * vec s) (γ j) (vec a) := by
    intro a j
    rw [vec_eq a]
    simp only [superpot_add_left, superpot_smul_left, superpot_add_right, superpot_smul_right,
      basis_case _ j, neg_add, smul_neg]
  rw [vec_eq b]
  simp only [superpot_add_right, superpot_smul_right, superpot_add_left, superpot_smul_left,
    key a, neg_add, smul_neg]

/-- **The improvement is a divergence.** `M_ν = Σ_λ ∂_λ K(γ^λ, γ_ν)` with `K` the superpotential
of `S = Is`, since `∂_λ (Is) = I ∂_λ s`. -/
theorem improvement_eq_div (v : Fin 4 → Spacetime) (ν : Fin 4) :
    improvement (I * wedgeSum fun μ => vec (v μ)) ν =
      ∑ l, superpot (I * vec (v l)) (γup l) (γ ν) := by
  fin_cases ν <;>
  · simp only [improvement, superpot, dotT, wedgeSum, wedge, dotV, Fin.sum_univ_four, vec_eq,
      γup, η, I, Fin.reduceFinMk, Fin.isValue]
    simp only [one_div, Fin.isValue, Matrix.cons_val_zero, one_smul, Matrix.cons_val_one, neg_smul,
        neg_mul, mul_neg, sub_neg_eq_add, smul_add, smul_neg, Matrix.cons_val]
    sta_norm
    match_scalars <;> ring

/-- A vector is the sum of its components along the frame: `Σ_λ (γ_λ·u) γ^λ = u`. -/
theorem frame_expand (u : Spacetime) :
    ∑ l, ((1 / 2 : ℝ) • (γ l * vec u + vec u * γ l)) * γup l = vec u := by
  simp only [Fin.sum_univ_four, vec_eq, γup, η]
  simp only [one_div, Fin.isValue, smul_add, Matrix.cons_val_zero, one_smul, Matrix.cons_val_one,
      neg_smul, mul_neg, Matrix.cons_val]
  sta_norm
  match_scalars <;> ring

/-- A symmetric vector-valued tensor is its own adjoint. -/
theorem adjoint_of_symmetric {t : Fin 4 → Spacetime} (h : IsSymmetric fun l => vec (t l))
    (ν : Fin 4) : adjoint (fun l => vec (t l)) ν = vec (t ν) := by
  simp only [adjoint]
  conv_lhs => arg 2; ext l; rw [h ν l]
  exact frame_expand (t ν)

/-! ## The Belinfante tensor of a solution -/

/-- The Belinfante tensor `T_B(γ_ν) = T_ν + ½ (I ∇∧s)·γ_ν`. -/
def belinfanteT (ħ e : ℝ) (a : Spacetime) (ψx : STA) (D : Fin 4 → STA) (ν : Fin 4) : STA :=
  tetrode ħ e a ψx D ν + improvement (I * wedgeSum fun μ => dspin ħ ψx (D μ)) ν

theorem B_mem_even : B ∈ even Q := vec_mul_vec_mem_even (basis 2) (basis 1)

/-- The Tetrode tensor of even `ψ`, `∂ψ` is vector-valued. -/
theorem tetrode_vec {ħ e : ℝ} (a : Spacetime) {ψx : STA} {D : Fin 4 → STA} (hψ : ψx ∈ even Q)
    (hD : ∀ μ, D μ ∈ even Q) : ∃ t : Fin 4 → Spacetime, ∀ ν, tetrode ħ e a ψx D ν = vec (t ν) := by
  have hv : ∀ ν, ∃ w, tetrode ħ e a ψx D ν = vec w := by
    intro ν
    obtain ⟨u, hu⟩ := (polar_vec (mul_mem (hD ν) B_mem_even) hψ).1
    obtain ⟨j, hj⟩ := (polar_vec hψ hψ).1
    refine ⟨(ħ / 2) • u - (e * (η ν * a ν) / 2) • j, ?_⟩
    have hr : reverse (D ν * B * γ 0 * reverse ψx) = ψx * γ 0 * reverse (D ν * B) := by
      simp only [reverse.map_mul, reverse_reverse, reverse_γ, mul_assoc]
    rw [tetrode, hr, hu, map_sub, map_smul, map_smul, ← hj]
    module
  choose t ht using hv
  exact ⟨t, ht⟩

/-- `∂_μ s` is a vector for even `ψ`, `∂ψ`. -/
theorem dspin_vec (ħ : ℝ) {ψx : STA} {D : Fin 4 → STA} (hψ : ψx ∈ even Q)
    (hD : ∀ μ, D μ ∈ even Q) : ∃ v : Fin 4 → Spacetime, ∀ μ, dspin ħ ψx (D μ) = vec (v μ) := by
  have hv : ∀ μ, ∃ w, dspin ħ ψx (D μ) = vec w := by
    intro μ
    obtain ⟨u, hu⟩ := (polar_vec (hD μ) hψ).2
    exact ⟨(ħ / 2) • u, by rw [dspin, hu, map_smul]⟩
  choose v hv using hv
  exact ⟨v, hv⟩

/-- **The Belinfante tensor is the symmetric part of the Tetrode tensor**, `T_B = ½(T + T̄)`,
at a point where the coupled Dirac–Hestenes equation holds. -/
theorem belinfante_split {m ħ e : ℝ} (a : Spacetime) {ψx : STA} {D : Fin 4 → STA}
    (hψ : ψx ∈ even Q) (hD : ∀ μ, D μ ∈ even Q)
    (heq : ħ • ((∑ μ, γup μ * D μ) * B) - e • (vec a * ψx) = m • (ψx * γ 0)) (ν : Fin 4) :
    belinfanteT ħ e a ψx D ν =
      (1 / 2 : ℝ) • (tetrode ħ e a ψx D ν + adjoint (tetrode ħ e a ψx D) ν) := by
  obtain ⟨t, ht⟩ := tetrode_vec (ħ := ħ) (e := e) a hψ hD
  have hT : tetrode ħ e a ψx D = fun l => vec (t l) := funext ht
  rw [belinfanteT, ← tetrode_skew a hψ hD heq, hT]
  exact tensor_split t ν

/-- **The Belinfante tensor is symmetric**, `T_B^{μν} = T_B^{νμ}`. -/
theorem belinfante_symmetric {m ħ e : ℝ} (a : Spacetime) {ψx : STA} {D : Fin 4 → STA}
    (hψ : ψx ∈ even Q) (hD : ∀ μ, D μ ∈ even Q)
    (heq : ħ • ((∑ μ, γup μ * D μ) * B) - e • (vec a * ψx) = m • (ψx * γ 0)) :
    IsSymmetric (belinfanteT ħ e a ψx D) := by
  obtain ⟨t, ht⟩ := tetrode_vec (ħ := ħ) (e := e) a hψ hD
  have hT : tetrode ħ e a ψx D = fun l => vec (t l) := funext ht
  intro μ ν
  rw [belinfante_split a hψ hD heq μ, belinfante_split a hψ hD heq ν, hT]
  have h := isSymmetric_add_adjoint t μ ν
  simp only [mul_smul_comm, smul_mul_assoc, ← smul_add]
  rw [h]

/-- **The Belinfante momentum density is the Tetrode momentum density plus `½∇×s`**:
`T̄_B(γ₀) = T̄(γ₀) + ½ ∇×s`, with `v μ = ∂_μ s`. -/
theorem belinfante_momentum {ħ e : ℝ} (a : Spacetime) (ψx : STA) (D : Fin 4 → STA)
    {v : Fin 4 → Spacetime} (hv : ∀ μ, dspin ħ ψx (D μ) = vec (v μ)) :
    adjoint (belinfanteT ħ e a ψx D) 0 =
      adjoint (tetrode ħ e a ψx D) 0 + (1 / 2 : ℝ) • vec (spatialCurl v) := by
  have : (fun μ => dspin ħ ψx (D μ)) = fun μ => vec (v μ) := funext hv
  have hB : belinfanteT ħ e a ψx D = fun ν => tetrode ħ e a ψx D ν +
      improvement (I * wedgeSum fun μ => vec (v μ)) ν := by
    funext ν; rw [belinfanteT, this]
  rw [hB, adjoint_add, improvement_momentum]

/-- **The Belinfante term, derived.** For a solution of the coupled Dirac–Hestenes equation, at
every point: the antisymmetric part of the Tetrode tensor is `I(∇∧s)`; the Belinfante tensor
`T_B = T + ∂_λ K(γ^λ, ·)`, with `K` the antisymmetric superpotential of the spin trivector `Is`,
is symmetric; and its momentum density is Tetrode's plus `½∇×s`. -/
theorem belinfante_derived {m ħ e : ℝ} {A : Spacetime → Spacetime} {ψ : Spacetime → STA}
    (h : DiracHestenesA m ħ e A ψ) (x : Spacetime) :
    ∃ D : Fin 4 → STA, (∀ μ, HasPartial ψ μ x (D μ)) ∧
      ∃ v : Fin 4 → Spacetime, (∀ μ, HasPartial (fun y => spinVec ħ (ψ y)) μ x (vec (v μ))) ∧
        wedgeSum (tetrode ħ e (A x) (ψ x) D) = I * wedgeSum (fun μ => vec (v μ)) ∧
        (∀ ν, belinfanteT ħ e (A x) (ψ x) D ν =
          tetrode ħ e (A x) (ψ x) D ν + ∑ l, superpot (I * vec (v l)) (γup l) (γ ν)) ∧
        IsSymmetric (belinfanteT ħ e (A x) (ψ x) D) ∧
        adjoint (belinfanteT ħ e (A x) (ψ x) D) 0 =
          adjoint (tetrode ħ e (A x) (ψ x) D) 0 + (1 / 2 : ℝ) • vec (spatialCurl v) := by
  obtain ⟨D, hD, heq⟩ := h.2 x
  have hψ := h.1 x
  have hDe : ∀ μ, D μ ∈ even Q := fun μ => (hD μ).mem_even h.1
  obtain ⟨v, hv⟩ := dspin_vec ħ hψ hDe
  have hds : (fun μ => dspin ħ (ψ x) (D μ)) = fun μ => vec (v μ) := funext hv
  refine ⟨D, hD, v, fun μ => hv μ ▸ hasPartial_spinVec (hD μ) ħ, ?_, ?_,
    belinfante_symmetric _ hψ hDe heq, belinfante_momentum _ _ _ hv⟩
  · rw [tetrode_skew _ hψ hDe heq, hds]
  · intro ν
    rw [belinfanteT, hds, improvement_eq_div]

/-! ## Non-vacuity: a solution whose Tetrode tensor is not symmetric -/

/-- The boost `L = cosh(α/2) + sinh(α/2) γ₁γ₀` with `cosh α = 17/8`. -/
def boost1 : STA := (5 / 4 : ℝ) • (1 : STA) + (3 / 4 : ℝ) • (γ 1 * γ 0)

/-- The momentum `m L γ₀ L̃ = m (17/8, 15/8, 0, 0)`. -/
def boost1Mom (m : ℝ) : Spacetime := m • ![17 / 8, 15 / 8, 0, 0]

theorem boost1_mem_even : boost1 ∈ even Q :=
  add_mem (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)
    (Subalgebra.smul_mem _ (vec_mul_vec_mem_even (basis 1) (basis 0)) _)

theorem boost1_momentum (m : ℝ) : vec (boost1Mom m) * boost1 = m • (boost1 * γ 0) := by
  simp only [boost1Mom, boost1, vec_eq]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero,
      smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_smul, add_zero]
  sta_norm
  match_scalars <;> ring

/-- A rest wave plus a wave moving along `x¹`, both of positive energy. -/
def sideWave (m ħ : ℝ) (x : Spacetime) : STA :=
  planeWave 1 (m • basis 0) ħ x + planeWave boost1 (boost1Mom m) ħ x

theorem sideWave_solves {m ħ : ℝ} (hħ : ħ ≠ 0) : DiracHestenes m ħ (sideWave m ħ) :=
  (restFrame_solution hħ).add (planeWave_solves hħ boost1_mem_even (boost1_momentum m))

/-- The point `x¹ = 4πħ/15m`, where the moving wave has turned by `−π`. -/
def sidePoint (m ħ : ℝ) : Spacetime := ![0, 4 * π * ħ / (15 * m), 0, 0]

/-- **The Tetrode tensor is not symmetric in general**, and the Belinfante flow is not zero: for
the free solution `sideWave` at `sidePoint`, `∇×s = (0, 0, 75m/32, 0)`, and the Tetrode tensor is
not symmetric (for any charge `e`, here with `A = 0`). -/
theorem tetrode_not_symmetric {m ħ : ℝ} (hm : m ≠ 0) (hħ : ħ ≠ 0) (e : ℝ) :
    ∃ D : Fin 4 → STA, (∀ μ, HasPartial (sideWave m ħ) μ (sidePoint m ħ) (D μ)) ∧
      ∃ v : Fin 4 → Spacetime,
        (∀ μ, HasPartial (fun y => spinVec ħ (sideWave m ħ y)) μ (sidePoint m ħ) (vec (v μ))) ∧
        spatialCurl v = ![0, 0, 75 * m / 32, 0] ∧
        ¬ IsSymmetric (tetrode ħ e 0 (sideWave m ħ (sidePoint m ħ)) D) := by
  set x := sidePoint m ħ with hx
  have hp0 : planeWave 1 (m • basis 0) ħ x = 1 := by
    simp [hx, planeWave, mdot, basis, sidePoint, rotor_zero]
  have hp1 : planeWave boost1 (boost1Mom m) ħ x = boost1 * B := by
    have : 2 * mdot (boost1Mom m) x / ħ = -π := by
      simp only [hx, mdot, boost1Mom, sidePoint]
      simp
      field_simp
      ring
    simp only [planeWave, this, rotor]
    simp [neg_div, cos_pi_div_two, sin_pi_div_two]
  have hψx : sideWave m ħ x = 1 + boost1 * B := by rw [sideWave, hp0, hp1]
  obtain ⟨D, hDdef⟩ : ∃ D : Fin 4 → STA, D = fun μ =>
      (-(η μ * (m • basis 0) μ / ħ)) • (planeWave 1 (m • basis 0) ħ x * B) +
        (-(η μ * boost1Mom m μ / ħ)) • (planeWave boost1 (boost1Mom m) ħ x * B) := ⟨_, rfl⟩
  have hD : ∀ μ, HasPartial (sideWave m ħ) μ x (D μ) := fun μ => by
    rw [hDdef]
    exact (hasPartial_planeWave 1 _ hħ x μ).add (hasPartial_planeWave boost1 _ hħ x μ)
  have hsol := sideWave_solves (m := m) hħ
  have hDe : ∀ μ, D μ ∈ even Q := fun μ => (hD μ).mem_even hsol.1
  have hψe := hsol.1 x
  obtain ⟨D', hD', heq'⟩ := hsol.2 x
  have hDD : D' = D := funext fun μ => (hD' μ).unique (hD μ)
  rw [hDD] at heq'
  have heq : ħ • ((∑ μ, γup μ * D μ) * B) - e • (vec 0 * sideWave m ħ x) =
      m • (sideWave m ħ x * γ 0) := by
    rw [map_zero, zero_mul, smul_zero, sub_zero, heq']
  obtain ⟨v, hvdef⟩ : ∃ v : Fin 4 → Spacetime,
      v = ![![0, 0, 0, 45 * m / 32], ![0, 0, 0, -(75 * m / 32)], 0, 0] := ⟨_, rfl⟩
  have hv : ∀ μ, dspin ħ (sideWave m ħ x) (D μ) = vec (v μ) := by
    intro μ
    rw [hψx, hDdef, hp0, hp1, hvdef]
    fin_cases μ
    iterate 2
      · simp only [dspin, boost1, boost1Mom, η, basis, B, vec_eq, Fin.reduceFinMk, Fin.isValue]
        simp only [Fin.isValue, Matrix.cons_val_zero, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
            mul_one, one_mul, neg_smul, Nat.succ_eq_add_one, Nat.reduceAdd, map_add,
            reverse.map_one, reverse.map_mul, reverse_γ, map_smul, map_neg, smul_add,
            Matrix.cons_val', Pi.zero_apply, Matrix.cons_val_fin_one, zero_smul,
            Matrix.cons_val_one, add_zero, Matrix.cons_val, zero_add, ne_eq, one_ne_zero,
            not_false_eq_true, Pi.single_eq_of_ne, mul_zero, zero_div, neg_zero, neg_mul,
            Algebra.smul_mul_assoc, mul_neg, Algebra.mul_smul_comm, smul_neg]
        sta_norm
        match_scalars <;> field_simp <;> ring
    iterate 2
      · simp [dspin, boost1Mom, basis]
  refine ⟨D, hD, v, fun μ => hv μ ▸ hasPartial_spinVec (hD μ) ħ, ?_, ?_⟩
  · rw [hvdef]; ext i; fin_cases i <;> simp [spatialCurl]
  · intro hsym
    obtain ⟨t, ht⟩ := tetrode_vec (ħ := ħ) (e := e) 0 hψe hDe
    have hT : tetrode ħ e 0 (sideWave m ħ x) D = fun l => vec (t l) := funext ht
    have hadj : ∀ ν, adjoint (tetrode ħ e 0 (sideWave m ħ x) D) ν =
        tetrode ħ e 0 (sideWave m ħ x) D ν := by
      rw [hT] at hsym ⊢; exact adjoint_of_symmetric hsym
    have hBT : belinfanteT ħ e 0 (sideWave m ħ x) D = tetrode ħ e 0 (sideWave m ħ x) D := by
      funext ν; rw [belinfante_split 0 hψe hDe heq ν, hadj]; module
    have hmom := belinfante_momentum (e := e) 0 (sideWave m ħ x) D hv
    rw [hBT, left_eq_add, smul_eq_zero] at hmom
    have hc : spatialCurl v 2 = 75 * m / 32 := by rw [hvdef]; simp [spatialCurl]
    rcases hmom with h | h
    · norm_num at h
    · rw [← map_zero vec] at h
      have := congrFun (vec_injective h) 2
      rw [hc] at this
      simp only [Pi.zero_apply, div_eq_zero_iff, mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
          or_false] at this
      exact hm this

/-! ## The flow `½∇×s` on a time slice -/

/-- The time slice `y ↦ (t, y)`. -/
def slice (t : ℝ) (y : Space) : Spacetime := ![t, y 0, y 1, y 2]

theorem slice_add_smul (t : ℝ) (y : Space) (j : Fin 3) (r : ℝ) :
    slice t (y + r • Pi.single j 1) = slice t y + r • basis j.succ := by
  ext i; fin_cases i <;> fin_cases j <;> simp [slice, basis]

theorem differentiable_slice (t : ℝ) : Differentiable ℝ (slice t) := by
  intro y
  rw [differentiableAt_pi]
  intro i
  fin_cases i
  · exact differentiableAt_const t
  · exact differentiableAt_apply (0 : Fin 3) y
  · exact differentiableAt_apply (1 : Fin 3) y
  · exact differentiableAt_apply (2 : Fin 3) y

/-- Spatial partial derivatives on a slice are components of the spacetime derivative. -/
theorem pd_slice {χ : Spacetime → ℝ} (hχ : Differentiable ℝ χ) (t : ℝ) (y : Space) (j : Fin 3) :
    pd (fun y' => χ (slice t y')) j y = fderiv ℝ χ (slice t y) (basis j.succ) := by
  have hdiff : DifferentiableAt ℝ (fun y' => χ (slice t y')) y :=
    (hχ _).comp y (differentiable_slice t y)
  have hl : HasDerivAt (fun r : ℝ => y + r • (Pi.single j 1 : Space)) (Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : Space)).const_add y
  have h1 : HasDerivAt (fun r : ℝ => χ (slice t (y + r • Pi.single j 1)))
      (pd (fun y' => χ (slice t y')) j y) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  simp only [slice_add_smul] at h1
  exact h1.unique (hasDerivAt_partial_fderiv hχ _ _)

/-- A differentiable vector field has the partial derivatives of its components. -/
theorem hasPartial_vec {σ : Spacetime → Spacetime} (hσ : ∀ k, Differentiable ℝ fun z => σ z k)
    (x : Spacetime) (μ : Fin 4) :
    HasPartial (fun z => vec (σ z)) μ x (vec fun k => fderiv ℝ (fun z => σ z k) x (basis μ)) := by
  rw [hasPartial_iff]
  apply HasDerivAt.sta_vec
  rw [hasDerivAt_pi]
  exact fun k => hasDerivAt_partial_fderiv (hσ k) x μ

/-- The spatial part `s⃗(y) = (s¹, s², s³)` of a spacetime vector field on the slice `t`. -/
def spatial (σ : Spacetime → Spacetime) (t : ℝ) (y : Space) : Space :=
  ![σ (slice t y) 1, σ (slice t y) 2, σ (slice t y) 3]

theorem spatialCurl_slice {σ : Spacetime → Spacetime} (hσ : ∀ k, Differentiable ℝ fun z => σ z k)
    (t : ℝ) (y : Space) :
    spatialCurl (fun μ k => fderiv ℝ (fun z => σ z k) (slice t y) (basis μ)) =
      ![0, curl3 (spatial σ t) y 0, curl3 (spatial σ t) y 1, curl3 (spatial σ t) y 2] := by
  have e : ∀ (k : Fin 4) (i : Fin 3),
      ((fun y' => spatial σ t y' i) = fun y' => σ (slice t y') k) →
      ∀ j, pd (fun y' => spatial σ t y' i) j y = fderiv ℝ (fun z => σ z k) (slice t y)
        (basis j.succ) := fun k i h j => by rw [h]; exact pd_slice (hσ k) t y j
  have e1 := e 1 0 rfl
  have e2 := e 2 1 rfl
  have e3 := e 3 2 rfl
  ext i
  fin_cases i <;> simp [spatialCurl, curl3, e1, e2, e3]

/-- **The Belinfante flow on a time slice.** If the spin vector of a solution is a differentiable
field `s = σ`, then on the slice `x⁰ = t` the Belinfante momentum density is the Tetrode one plus
`½∇×s⃗`, with `∇×` the curl `curl3` of `Tetrode.lean`; there `belinfante_angular_momentum` gives
`∫ x × ½∇×s⃗ = ∫ s⃗`. -/
theorem belinfante_slice {m ħ e : ℝ} {A : Spacetime → Spacetime} {ψ : Spacetime → STA}
    (h : DiracHestenesA m ħ e A ψ) {σ : Spacetime → Spacetime}
    (hs : ∀ z, spinVec ħ (ψ z) = vec (σ z)) (hσ : ∀ k, Differentiable ℝ fun z => σ z k)
    (t : ℝ) (y : Space) :
    ∃ D : Fin 4 → STA, (∀ μ, HasPartial ψ μ (slice t y) (D μ)) ∧
      IsSymmetric (belinfanteT ħ e (A (slice t y)) (ψ (slice t y)) D) ∧
      adjoint (belinfanteT ħ e (A (slice t y)) (ψ (slice t y)) D) 0 =
        adjoint (tetrode ħ e (A (slice t y)) (ψ (slice t y)) D) 0 + (1 / 2 : ℝ) •
          vec ![0, curl3 (spatial σ t) y 0, curl3 (spatial σ t) y 1, curl3 (spatial σ t) y 2] := by
  obtain ⟨D, hD, v, hv, -, -, hsym, hmom⟩ := belinfante_derived h (slice t y)
  refine ⟨D, hD, hsym, ?_⟩
  have hfun : (fun z => spinVec ħ (ψ z)) = fun z => vec (σ z) := funext hs
  have hvv : v = fun μ k => fderiv ℝ (fun z => σ z k) (slice t y) (basis μ) := by
    funext μ
    have h1 := hv μ
    rw [hfun] at h1
    exact vec_injective (h1.unique (hasPartial_vec hσ _ μ))
  rw [hmom, hvv, spatialCurl_slice hσ]

end Zitter
