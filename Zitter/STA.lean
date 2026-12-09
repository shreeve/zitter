/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Mathlib

/-!
# The spacetime algebra

The real Clifford algebra of Minkowski space `ℝ^{1,3}` with signature `(+,−,−,−)`, in the
conventions of Hestenes: `γ₀² = 1`, `γₖ² = −1` for `k = 1, 2, 3`, and the unit pseudoscalar
`I = γ₀γ₁γ₂γ₃`.

Units: `c = 1` throughout the project.
-/

noncomputable section

namespace Zitter

open CliffordAlgebra

/-- Minkowski signature weights `η = (1, −1, −1, −1)`. -/
def η : Fin 4 → ℝ := ![1, -1, -1, -1]

/-- Minkowski space `ℝ^{1,3}`; coordinate `0` is time. -/
abbrev Spacetime := Fin 4 → ℝ

/-- The Minkowski quadratic form `Q(x) = x₀² − x₁² − x₂² − x₃²`. -/
def Q : QuadraticForm ℝ Spacetime := QuadraticMap.weightedSumSquares ℝ η

theorem Q_apply (x : Spacetime) : Q x = x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2 := by
  simp [Q, η, Fin.sum_univ_four]; ring

/-- The spacetime algebra `Cl(1,3)`. -/
abbrev STA := CliffordAlgebra Q

/-- Embedding of spacetime vectors into the algebra. -/
abbrev vec : Spacetime →ₗ[ℝ] STA := ι Q

/-- The standard basis vector `e_μ` of `ℝ^{1,3}`. -/
def basis (μ : Fin 4) : Spacetime := Pi.single μ 1

/-- The frame vectors `γ_μ` of the spacetime algebra. -/
def γ (μ : Fin 4) : STA := vec (basis μ)

/-! ## Non-degeneracy: the algebra is not trivial -/

/-- Vectors embed faithfully: distinct spacetime vectors are distinct in the algebra. -/
theorem vec_injective : Function.Injective vec := by
  intro x y h
  have := congrArg (equivExterior Q) h
  simp only [equivExterior, changeFormEquiv_apply, changeForm_ι] at this
  exact (ExteriorAlgebra.ι_inj ℝ x y).mp this

/-- Scalars embed faithfully. -/
theorem algebraMap_injective : Function.Injective (algebraMap ℝ STA) := by
  intro a b h
  have := congrArg (equivExterior Q) h
  simp only [equivExterior, changeFormEquiv_apply, changeForm_algebraMap] at this
  exact (ExteriorAlgebra.algebraMap_leftInverse Spacetime).injective this

theorem γ_ne_zero (μ : Fin 4) : γ μ ≠ 0 := by
  intro h
  have : basis μ = 0 := vec_injective (by simpa [γ] using h)
  simpa [basis] using congrFun this μ

/-! ## Expansion of a vector in the frame -/

theorem vec_eq (x : Spacetime) :
    vec x = x 0 • γ 0 + x 1 • γ 1 + x 2 • γ 2 + x 3 • γ 3 := by
  have hx : x = x 0 • basis 0 + x 1 • basis 1 + x 2 • basis 2 + x 3 • basis 3 := by
    ext i; fin_cases i <;> simp [basis]
  conv_lhs => rw [hx]
  simp [γ]

/-! ## The defining relations -/

theorem Q_basis (μ : Fin 4) : Q (basis μ) = η μ := by
  fin_cases μ <;> simp [Q_apply, basis, η]

theorem γ_mul_self (μ : Fin 4) : γ μ * γ μ = algebraMap ℝ STA (η μ) := by
  rw [γ, ι_sq_scalar, Q_basis]

@[simp] theorem γ0_mul_γ0 : γ 0 * γ 0 = 1 := by simp [γ_mul_self, η]
@[simp] theorem γ1_mul_γ1 : γ 1 * γ 1 = -1 := by simp [γ_mul_self, η]
@[simp] theorem γ2_mul_γ2 : γ 2 * γ 2 = -1 := by simp [γ_mul_self, η]
@[simp] theorem γ3_mul_γ3 : γ 3 * γ 3 = -1 := by simp [γ_mul_self, η]

/-- Distinct frame vectors anticommute: `γ_μ γ_ν = −γ_ν γ_μ` for `μ ≠ ν`. -/
theorem γ_anticomm {μ ν : Fin 4} (h : μ ≠ ν) : γ μ * γ ν = -(γ ν * γ μ) := by
  have ho : Q.IsOrtho (basis μ) (basis ν) := by
    rw [QuadraticMap.isOrtho_def]
    fin_cases μ <;> fin_cases ν <;> simp_all [Q_apply, basis] <;> norm_num
  exact eq_neg_of_add_eq_zero_left (ι_mul_ι_add_swap_of_isOrtho ho)

/-- The Dirac–Clifford relation `γ_μ γ_ν + γ_ν γ_μ = 2 η_{μν}`. -/
theorem γ_clifford (μ ν : Fin 4) :
    γ μ * γ ν + γ ν * γ μ = algebraMap ℝ STA (if μ = ν then 2 * η μ else 0) := by
  split_ifs with h
  · subst h; rw [γ_mul_self, ← map_add]; ring_nf
  · rw [γ_anticomm h]; simp

@[simp] theorem reverse_γ (μ : Fin 4) : reverse (γ μ) = γ μ := reverse_ι _

/-! ## A normal form for products of frame vectors

The lemmas below, used right-associated, sort any product of `γ`s into increasing index order
and cancel squares. They drive the `sta_norm` tactic. -/

section NormalForm

theorem swap (x : STA) {μ ν : Fin 4} (h : μ ≠ ν) : γ μ * (γ ν * x) = -(γ ν * (γ μ * x)) := by
  rw [← mul_assoc, γ_anticomm h, neg_mul, mul_assoc]

theorem γ10 : γ 1 * γ 0 = -(γ 0 * γ 1) := γ_anticomm (by decide)
theorem γ20 : γ 2 * γ 0 = -(γ 0 * γ 2) := γ_anticomm (by decide)
theorem γ30 : γ 3 * γ 0 = -(γ 0 * γ 3) := γ_anticomm (by decide)
theorem γ21 : γ 2 * γ 1 = -(γ 1 * γ 2) := γ_anticomm (by decide)
theorem γ31 : γ 3 * γ 1 = -(γ 1 * γ 3) := γ_anticomm (by decide)
theorem γ32 : γ 3 * γ 2 = -(γ 2 * γ 3) := γ_anticomm (by decide)
theorem γ10x (x : STA) : γ 1 * (γ 0 * x) = -(γ 0 * (γ 1 * x)) := swap x (by decide)
theorem γ20x (x : STA) : γ 2 * (γ 0 * x) = -(γ 0 * (γ 2 * x)) := swap x (by decide)
theorem γ30x (x : STA) : γ 3 * (γ 0 * x) = -(γ 0 * (γ 3 * x)) := swap x (by decide)
theorem γ21x (x : STA) : γ 2 * (γ 1 * x) = -(γ 1 * (γ 2 * x)) := swap x (by decide)
theorem γ31x (x : STA) : γ 3 * (γ 1 * x) = -(γ 1 * (γ 3 * x)) := swap x (by decide)
theorem γ32x (x : STA) : γ 3 * (γ 2 * x) = -(γ 2 * (γ 3 * x)) := swap x (by decide)
theorem γ00x (x : STA) : γ 0 * (γ 0 * x) = x := by rw [← mul_assoc]; simp
theorem γ11x (x : STA) : γ 1 * (γ 1 * x) = -x := by rw [← mul_assoc]; simp
theorem γ22x (x : STA) : γ 2 * (γ 2 * x) = -x := by rw [← mul_assoc]; simp
theorem γ33x (x : STA) : γ 3 * (γ 3 * x) = -x := by rw [← mul_assoc]; simp

end NormalForm

/-- Sort products of frame vectors into a canonical form and expand. -/
macro "sta_norm" : tactic =>
  `(tactic| simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, neg_neg,
    smul_mul_assoc, mul_smul_comm, smul_neg, neg_smul, smul_add, smul_sub, smul_smul, one_mul,
    mul_one, γ0_mul_γ0, γ1_mul_γ1, γ2_mul_γ2, γ3_mul_γ3, γ10, γ20, γ30, γ21, γ31, γ32,
    γ10x, γ20x, γ30x, γ21x, γ31x, γ32x, γ00x, γ11x, γ22x, γ33x])

/-! ## The pseudoscalar -/

/-- The unit pseudoscalar `I = γ₀γ₁γ₂γ₃`. -/
def I : STA := γ 0 * γ 1 * γ 2 * γ 3

/-- `I² = −1`: the pseudoscalar plays the role of the unit imaginary. -/
theorem I_mul_I : I * I = -1 := by
  simp only [I]; sta_norm

/-- `I` anticommutes with every vector. -/
theorem γ_mul_I (μ : Fin 4) : γ μ * I = -(I * γ μ) := by
  have h0 : γ 0 * I = -(I * γ 0) := by simp only [I]; sta_norm
  have h1 : γ 1 * I = -(I * γ 1) := by simp only [I]; sta_norm
  have h2 : γ 2 * I = -(I * γ 2) := by simp only [I]; sta_norm
  have h3 : γ 3 * I = -(I * γ 3) := by simp only [I]; sta_norm
  fin_cases μ
  exacts [h0, h1, h2, h3]

theorem vec_mul_I (x : Spacetime) : vec x * I = -(I * vec x) := by
  simp only [vec_eq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, γ_mul_I, smul_neg]
  abel

/-- `I` commutes with every bivector `γ_μ γ_ν`. -/
theorem γγ_mul_I (μ ν : Fin 4) : γ μ * γ ν * I = I * (γ μ * γ ν) := by
  rw [mul_assoc, γ_mul_I, mul_neg, ← mul_assoc, γ_mul_I, neg_mul, neg_neg, mul_assoc]

/-- The reverse of the pseudoscalar is itself. -/
theorem reverse_I : reverse I = I := by
  simp only [I, reverse.map_mul, reverse_γ]; sta_norm

end Zitter
