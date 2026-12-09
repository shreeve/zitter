/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Dirac

/-!
# Lorentz rotors

A Lorentz rotor is an element of Mathlib's `spinGroup Q`: an even product of invertible vectors
with `R R̃ = R̃ R = 1`. Conjugation `v ↦ R v R̃` then maps vectors to vectors (Mathlib's
`spinGroup.conjAct_smul_ι_mem_range_ι`) and, as proved here, preserves the Minkowski form: it is
a Lorentz transformation `lorentz hR` of spacetime.

Concrete rotors: the spin-plane rotation `rotor θ` and the boost `boost α` along `γ₁` both lie
in the spin group, because each is a product of two vectors `a b` with `Q a · Q b = 1`.
-/

noncomputable section

namespace Zitter

open CliffordAlgebra Real

/-! ## Products of two vectors -/

theorem vec_mul_self (a : Spacetime) : vec a * vec a = Q a • (1 : STA) := by
  rw [ι_sq_scalar, Algebra.algebraMap_eq_smul_one]

/-- A vector `a` with `Q a ≠ 0` is a unit, with inverse `a / Q a`. -/
def vecUnit (a : Spacetime) (ha : Q a ≠ 0) : STAˣ where
  val := vec a
  inv := (Q a)⁻¹ • vec a
  val_inv := by rw [mul_smul_comm, vec_mul_self, smul_smul, inv_mul_cancel₀ ha, one_smul]
  inv_val := by rw [smul_mul_assoc, vec_mul_self, smul_smul, inv_mul_cancel₀ ha, one_smul]

/-- A product of two vectors `a b` with `Q a · Q b = 1` is a Lorentz rotor. -/
theorem vec_mul_vec_mem_spin {a b : Spacetime} (h : Q a * Q b = 1) :
    vec a * vec b ∈ spinGroup Q := by
  have ha : Q a ≠ 0 := left_ne_zero_of_mul_eq_one h
  have hb : Q b ≠ 0 := right_ne_zero_of_mul_eq_one h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ⟨vecUnit a ha * vecUnit b hb, ?_, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨a, rfl⟩)
      (Subgroup.subset_closure ⟨b, rfl⟩)
  · rw [SetLike.mem_coe, Unitary.mem_iff, star_mul, star_ι, star_ι, neg_mul_neg]
    constructor
    · rw [mul_assoc, ← mul_assoc (vec a), vec_mul_self, smul_mul_assoc, one_mul, mul_smul_comm,
        vec_mul_self, smul_smul, h, one_smul]
    · rw [mul_assoc, ← mul_assoc (vec b), vec_mul_self, smul_mul_assoc, one_mul, mul_smul_comm,
        vec_mul_self, smul_smul, mul_comm (Q b), h, one_smul]
  · change _ ∈ Subalgebra.toSubmodule (even Q)
    rw [even_toSubmodule]
    exact ι_mul_ι_mem_evenOdd_zero Q a b

/-! ## Rotors -/

variable {R : STA}

theorem reverse_eq_star (hR : R ∈ spinGroup Q) : reverse R = star R := by
  rw [star_def, spinGroup.involute_eq hR]

theorem spin_mul_reverse (hR : R ∈ spinGroup Q) : R * reverse R = 1 := by
  rw [reverse_eq_star hR]; exact spinGroup.mul_star_self_of_mem hR

theorem spin_reverse_mul (hR : R ∈ spinGroup Q) : reverse R * R = 1 := by
  rw [reverse_eq_star hR]; exact spinGroup.star_mul_self_of_mem hR

/-- Conjugation by a rotor is multiplicative: `(R a R̃)(R b R̃) = R (a b) R̃`. -/
theorem conj_mul (hR : R ∈ spinGroup Q) (a b : STA) :
    R * a * reverse R * (R * b * reverse R) = R * (a * b) * reverse R := by
  simp only [mul_assoc]
  rw [← mul_assoc (reverse R) R, spin_reverse_mul hR, one_mul]

theorem spin_mul_mem (hR : R ∈ spinGroup Q) {S : STA} (hS : S ∈ spinGroup Q) :
    R * S ∈ spinGroup Q := Submonoid.mul_mem _ hR hS

/-- Rotors map vectors to vectors. -/
theorem exists_conj_vec (hR : R ∈ spinGroup Q) (v : Spacetime) :
    ∃ w, vec w = R * vec v * reverse R := by
  let u : STAˣ := ⟨R, star R, spinGroup.mul_star_self_of_mem hR,
    spinGroup.star_mul_self_of_mem hR⟩
  obtain ⟨w, hw⟩ := spinGroup.conjAct_smul_ι_mem_range_ι (x := u) hR v
  refine ⟨w, ?_⟩
  rw [hw, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, reverse_eq_star hR]
  rfl

/-- The Lorentz transformation `v ↦ R v R̃` of a rotor `R`. -/
def lorentz (hR : R ∈ spinGroup Q) : Spacetime →ₗ[ℝ] Spacetime where
  toFun v := (exists_conj_vec hR v).choose
  map_add' a b := vec_injective <| by
    rw [(exists_conj_vec hR (a + b)).choose_spec, map_add, map_add,
      (exists_conj_vec hR a).choose_spec, (exists_conj_vec hR b).choose_spec, mul_add, add_mul]
  map_smul' c a := vec_injective <| by
    rw [(exists_conj_vec hR (c • a)).choose_spec, map_smul, map_smul,
      (exists_conj_vec hR a).choose_spec, mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

theorem vec_lorentz (hR : R ∈ spinGroup Q) (v : Spacetime) :
    vec (lorentz hR v) = R * vec v * reverse R := (exists_conj_vec hR v).choose_spec

/-- Lorentz transformations preserve the Minkowski form. -/
theorem Q_lorentz (hR : R ∈ spinGroup Q) (v : Spacetime) : Q (lorentz hR v) = Q v := by
  apply algebraMap_injective
  rw [← ι_sq_scalar, vec_lorentz, conj_mul hR, ι_sq_scalar, ← Algebra.commutes, mul_assoc,
    spin_mul_reverse hR, mul_one]

theorem two_mdot (p x : Spacetime) : 2 * mdot p x = Q (p + x) - Q p - Q x := by
  simp [mdot, Q_apply]; ring

theorem mdot_self (p : Spacetime) : mdot p p = Q p := by simp [mdot, Q_apply]; ring

theorem mdot_smul_right (p x : Spacetime) (t : ℝ) : mdot p (t • x) = t * mdot p x := by
  simp [mdot]; ring

/-- Lorentz transformations preserve the Minkowski inner product. -/
theorem mdot_lorentz (hR : R ∈ spinGroup Q) (p x : Spacetime) :
    mdot (lorentz hR p) (lorentz hR x) = mdot p x := by
  have h := two_mdot (lorentz hR p) (lorentz hR x)
  rw [← map_add, Q_lorentz, Q_lorentz, Q_lorentz, ← two_mdot] at h
  linarith

theorem hasDerivAt_lorentz (hR : R ∈ spinGroup Q) {f : ℝ → Spacetime} {f' : Spacetime} {τ : ℝ}
    (h : HasDerivAt f f' τ) : HasDerivAt (fun t => lorentz hR (f t)) (lorentz hR f') τ :=
  (LinearMap.toContinuousLinearMap (lorentz hR)).hasFDerivAt.comp_hasDerivAt τ h

/-! ## The spin-plane rotation and the boost are Lorentz rotors -/

theorem rotor_eq_vec_mul_vec (θ : ℝ) :
    rotor θ = vec (basis 1) * vec (sin (θ / 2) • basis 2 - cos (θ / 2) • basis 1) := by
  simp only [rotor, B, map_sub, map_smul, ← γ.eq_1]
  sta_norm
  abel

theorem rotor_mem_spin (θ : ℝ) : rotor θ ∈ spinGroup Q := by
  rw [rotor_eq_vec_mul_vec]
  apply vec_mul_vec_mem_spin
  simp [Q_apply, basis]

/-- The boost of rapidity `α` along `γ₁`: `Λ(α) = cosh(α/2) + γ₁γ₀ sinh(α/2)`. -/
def boost (α : ℝ) : STA := cosh (α / 2) • 1 + sinh (α / 2) • (γ 1 * γ 0)

theorem boost_eq_vec_mul_vec (α : ℝ) :
    boost α = vec (basis 0) * vec (cosh (α / 2) • basis 0 - sinh (α / 2) • basis 1) := by
  simp only [boost, map_sub, map_smul, ← γ.eq_1]
  sta_norm
  abel

theorem boost_mem_spin (α : ℝ) : boost α ∈ spinGroup Q := by
  rw [boost_eq_vec_mul_vec]
  apply vec_mul_vec_mem_spin
  simp [Q_apply, basis]

/-- The boost sends the rest velocity `γ₀` to `cosh α γ₀ + sinh α γ₁`. -/
theorem boost_γ0 (α : ℝ) :
    boost α * γ 0 * reverse (boost α) = cosh α • γ 0 + sinh α • γ 1 := by
  have hc : cosh α = cosh (α / 2) * cosh (α / 2) + sinh (α / 2) * sinh (α / 2) := by
    rw [← cosh_add]; ring_nf
  have hs : sinh α = 2 * (sinh (α / 2) * cosh (α / 2)) := by
    rw [show α = 2 * (α / 2) by ring, sinh_two_mul]; ring_nf
  rw [hc, hs]
  simp only [boost, map_add, map_smul, reverse.map_mul, reverse_γ, reverse.map_one]
  sta_norm
  match_scalars <;> ring

end Zitter
