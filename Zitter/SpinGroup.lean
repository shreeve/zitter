/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Singular

/-!
# Mathlib's spin group is the group of unit even elements

Earlier files use two notions of rotor: elements of Mathlib's `spinGroup Q` (products of an even
number of invertible vectors with `R R̃ = 1`), and even elements with `R R̃ = 1` (the canonical form
of `Canonical.lean`, the spatial rotors of `Singular.lean`). They are the same
(`mem_spinGroup_iff`), and every such rotor is orthochronous: it keeps the future time direction
in the future (`spin_orthochronous`).

The proof writes a unit even `R` as `R = L U`:

* `L = (γ₀ + v)γ₀ / |γ₀ + v|` is a product of two vectors, the boost taking `γ₀` to
  `v = Rγ₀R̃` (`boost_to`). It exists because `v⁰ ≥ 1`, which holds for every nonzero spinor
  (`current_future`).
* `U = L̃R` fixes `γ₀`, so it commutes with `γ₀` and is a unit quaternion
  (`quaternion_of_comm_γ0`). Every unit quaternion is a product of two unit spatial vectors
  (`spatialRotor_mem_spin`).

So the canonical form's `R` is a proper orthochronous Lorentz rotor (`canonical_form_spin`), and
so are the two rotors of the singular factorization (`singular_factor_spin`).
-/

noncomputable section

namespace Zitter

open CliffordAlgebra Real

/-! ## Unit quaternions -/

/-- **A unit spatial rotor is in the spin group**: it is a product of two unit spatial
vectors. -/
theorem spatialRotor_mem_spin {d : Fin 4 → ℝ} (hd : d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 = 1) :
    spatialRotor d ∈ spinGroup Q := by
  by_cases h : d 2 ^ 2 + d 3 ^ 2 = 0
  · have h2 : d 2 = 0 := by nlinarith [sq_nonneg (d 2), sq_nonneg (d 3)]
    have h3 : d 3 = 0 := by nlinarith [sq_nonneg (d 2), sq_nonneg (d 3)]
    have e : spatialRotor d = vec ![0, d 0, -d 1, 0] * vec ![0, -1, 0, 0] := by
      simp only [spatialRotor, h2, h3, vec_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      sta_norm
      match_scalars <;> ring
    rw [e]
    apply vec_mul_vec_mem_spin
    simp only [Q_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [hd]
  · set m := d 2 ^ 2 + d 3 ^ 2
    have hm : 0 < m := lt_of_le_of_ne (by positivity) (Ne.symm h)
    have e : spatialRotor d =
        vec ((1 / m) • ![0, d 0 * d 3 + d 1 * d 2, d 0 * d 2 - d 1 * d 3, -m]) *
          vec ![0, -d 3, -d 2, 0] := by
      have key : vec ![0, d 0 * d 3 + d 1 * d 2, d 0 * d 2 - d 1 * d 3, -m] *
          vec ![0, -d 3, -d 2, 0] = m • spatialRotor d := by
        simp only [spatialRotor, m, vec_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        sta_norm
        match_scalars <;> ring
      rw [map_smul, smul_mul_assoc, key, smul_smul, one_div, inv_mul_cancel₀ hm.ne', one_smul]
    rw [e]
    apply vec_mul_vec_mem_spin
    simp only [Q_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp
    rw [show m = d 2 ^ 2 + d 3 ^ 2 from rfl]
    linear_combination (d 2 ^ 2 + d 3 ^ 2) ^ 2 * hd

/-- An even element that commutes with `γ₀` is a quaternion. -/
theorem quaternion_of_comm_γ0 {ψ : STA} (hψ : ψ ∈ even Q) (h : ψ * γ 0 = γ 0 * ψ) :
    ∃ d : Fin 4 → ℝ, ψ = spatialRotor d := by
  obtain ⟨c, rfl⟩ := exists_spinorOf hψ
  set c' : Fin 8 → ℝ := ![0, 0, 0, 0, c 4, c 5, c 6, c 7]
  have e : spinorOf c * γ 0 - γ 0 * spinorOf c = (2 : ℝ) • (spinorOf c' * γ 0) := by
    simp only [spinorOf, c', Fin.sum_univ_eight, spinorElt, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    sta_norm
    match_scalars <;> ring
  have h0 : spinorOf c' = 0 := by
    rw [sub_eq_zero.mpr h] at e
    have e2 := congrArg (· * γ 0) e.symm
    simp only [smul_mul_assoc, mul_assoc, γ0_mul_γ0, mul_one, zero_mul] at e2
    rcases smul_eq_zero.mp e2 with h2 | h2
    · norm_num at h2
    · exact h2
  have hc' : currentOf c' 0 = 0 := by
    have := spinorOf_current c'
    rw [h0, zero_mul, zero_mul] at this
    have := congrFun (vec_injective (this.symm.trans (map_zero vec).symm)) 0
    simpa using this
  simp only [currentOf, c', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc'
  have h4 : c 4 = 0 := by
    nlinarith [sq_nonneg (c 4), sq_nonneg (c 5), sq_nonneg (c 6), sq_nonneg (c 7)]
  have h5 : c 5 = 0 := by
    nlinarith [sq_nonneg (c 4), sq_nonneg (c 5), sq_nonneg (c 6), sq_nonneg (c 7)]
  have h6 : c 6 = 0 := by
    nlinarith [sq_nonneg (c 4), sq_nonneg (c 5), sq_nonneg (c 6), sq_nonneg (c 7)]
  have h7 : c 7 = 0 := by
    nlinarith [sq_nonneg (c 4), sq_nonneg (c 5), sq_nonneg (c 6), sq_nonneg (c 7)]
  refine ⟨![c 0, c 1, c 2, c 3], ?_⟩
  simp only [spinorOf, Fin.sum_univ_eight, spinorElt, spatialRotor, h4, h5, h6, h7,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul, add_zero]

/-! ## Boosts -/

theorem vec_γ0_vec (a : Spacetime) :
    vec a * γ 0 * vec a = (2 * a 0) • vec a - Q a • γ 0 := by
  rw [Q_apply, vec_eq]
  sta_norm
  match_scalars <;> ring

/-- **The boost to a future unit vector.** For `v² = 1` with `v⁰ > 0`, the product of vectors
`L = (γ₀ + v)γ₀/|γ₀ + v|` is in the spin group and takes `γ₀` to `v`. -/
theorem boost_to {v : Spacetime} (hv : Q v = 1) (hv0 : 0 < v 0) :
    ∃ L ∈ spinGroup Q, L * γ 0 * reverse L = vec v := by
  set N := Real.sqrt (2 * (1 + v 0))
  have hN2 : N ^ 2 = 2 * (1 + v 0) := Real.sq_sqrt (by linarith)
  have hN : 0 < N := Real.sqrt_pos.mpr (by linarith)
  set a : Spacetime := (1 / N) • (basis 0 + v)
  have hQa : Q a = 1 := by
    simp only [a, Q_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, basis] at hv ⊢
    simp only [Pi.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    field_simp
    nlinarith [hN2, hv]
  refine ⟨vec a * γ 0, vec_mul_vec_mem_spin (by rw [hQa, Q_basis]; simp [η]), ?_⟩
  have ha0 : a 0 = (1 + v 0) / N := by
    simp only [a, Pi.smul_apply, Pi.add_apply, smul_eq_mul, basis, Pi.single_apply]
    simp; ring
  rw [reverse.map_mul, reverse_γ, reverse_ι]
  have : vec a * γ 0 * γ 0 * (γ 0 * vec a) = vec a * γ 0 * vec a := by
    rw [mul_assoc (vec a * γ 0), ← mul_assoc (γ 0), γ0_mul_γ0, one_mul]
  rw [this, vec_γ0_vec, hQa, one_smul, ha0]
  have hva : vec a = (1 / N) • (γ 0 + vec v) := by
    simp only [a, map_smul, map_add, γ]
  rw [hva, smul_smul]
  have hc : 2 * ((1 + v 0) / N) * (1 / N) = 1 := by
    field_simp; rw [hN2]
  rw [hc, one_smul]; abel

/-! ## The spin group -/

/-- **Mathlib's spin group is the group of unit even elements**: `R ∈ spinGroup Q` exactly when
`R` is even with `R R̃ = 1`. -/
theorem mem_spinGroup_iff {R : STA} : R ∈ spinGroup Q ↔ R ∈ even Q ∧ R * reverse R = 1 := by
  refine ⟨fun h => ⟨spinGroup.mem_even h, spin_mul_reverse h⟩, ?_⟩
  rintro ⟨hRe, hR⟩
  have hR0 : R ≠ 0 := by
    rintro rfl; rw [zero_mul] at hR; exact zero_ne_one hR
  obtain ⟨v, hv, hQ⟩ := canonical_rotor hRe hR (basis 0)
  obtain ⟨j, hj, -, hpos⟩ := current_future hRe
  have hjv : j = v := vec_injective (hj.symm.trans (by rw [γ]; exact hv))
  subst hjv
  have hv1 : Q j = 1 := by rw [hQ, Q_basis]; rfl
  obtain ⟨L, hL, hLv⟩ := boost_to hv1 (hpos hR0)
  set U := reverse L * R
  have hLe : reverse L ∈ even Q := by
    rw [reverse_eq_star hL]; exact spinGroup.mem_even (spinGroup.star_mem hL)
  have hUe : U ∈ even Q := mul_mem hLe hRe
  have hUU : U * reverse U = 1 := by
    simp only [U, reverse.map_mul, reverse_reverse]
    rw [mul_assoc, ← mul_assoc R, hR, one_mul, spin_reverse_mul hL]
  have hUγ : U * γ 0 * reverse U = γ 0 := by
    have : U * γ 0 * reverse U = reverse L * (R * γ 0 * reverse R) * L := by
      simp only [U, reverse.map_mul, reverse_reverse, mul_assoc]
    rw [this, hj, ← hLv]
    simp only [← mul_assoc]
    rw [spin_reverse_mul hL, one_mul, mul_assoc, spin_reverse_mul hL, mul_one]
  have hUc : U * γ 0 = γ 0 * U := by
    have hUU' : reverse U * U = 1 := by rw [← mulRev_eq_revMul hUe, hUU]
    calc U * γ 0 = U * γ 0 * (reverse U * U) := by rw [hUU', mul_one]
      _ = (U * γ 0 * reverse U) * U := by simp only [mul_assoc]
      _ = γ 0 * U := by rw [hUγ]
  obtain ⟨d, hd⟩ := quaternion_of_comm_γ0 hUe hUc
  have hd1 : d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 = 1 := by
    have := hUU
    rw [hd, spatialRotor_mul_reverse] at this
    exact smul_left_injective ℝ one_ne_zero (this.trans (one_smul ℝ 1).symm)
  have hRLU : R = L * U := by
    simp only [U]; rw [← mul_assoc, spin_mul_reverse hL, one_mul]
  rw [hRLU, hd]
  exact mul_mem hL (spatialRotor_mem_spin hd1)

/-- **Every rotor is orthochronous**: `Rγ₀R̃` points to the future. -/
theorem spin_orthochronous {R : STA} (hR : R ∈ spinGroup Q) : 0 < lorentz hR (basis 0) 0 := by
  obtain ⟨j, hj, -, hpos⟩ := current_future (spinGroup.mem_even hR)
  have hR0 : R ≠ 0 := by
    rintro rfl; have := spin_mul_reverse hR; rw [zero_mul] at this; exact zero_ne_one this
  have : lorentz hR (basis 0) = j := vec_injective (by rw [vec_lorentz, ← hj]; rfl)
  rw [this]; exact hpos hR0

/-- **The canonical form, with a spin-group rotor.** A spinor with `ψψ̃ ≠ 0` is
`(ρ e^{Iβ})^{1/2} R` with `R` a proper orthochronous Lorentz rotor. -/
theorem canonical_form_spin {ψ : STA} (hψ : ψ ∈ even Q) (h : ψ * reverse ψ ≠ 0) :
    ∃ ρ β : ℝ, ∃ R : STA, ∃ hR : R ∈ spinGroup Q, 0 < ρ ∧ 0 < lorentz hR (basis 0) 0 ∧
      ψ = Real.sqrt ρ • (expI (β / 2) * R) := by
  obtain ⟨ρ, β, R, hρ, hRe, hR, -, hψR⟩ := canonical_form hψ h
  have hRs := mem_spinGroup_iff.mpr ⟨hRe, hR⟩
  exact ⟨ρ, β, R, hRs, hρ, spin_orthochronous hRs, hψR⟩

/-- **The singular factorization, with spin-group rotors.** -/
theorem singular_factor_spin {ψ : STA} (hψ : ψ ∈ even Q) :
    ψ * reverse ψ = 0 ↔
      ∃ (l : ℝ) (V W : STA), 0 ≤ l ∧ V ∈ spinGroup Q ∧ W ∈ spinGroup Q ∧
        V * γ 0 = γ 0 * V ∧ W * γ 0 = γ 0 * W ∧ ψ = l • (V * Pplus * reverse W) := by
  constructor
  · intro h0
    obtain ⟨l, a, b, hl, ha, hb, rfl⟩ := (singular_factor hψ).mp h0
    exact ⟨l, _, _, hl, spatialRotor_mem_spin ha, spatialRotor_mem_spin hb,
      spatialRotor_comm_γ0 a, spatialRotor_comm_γ0 b, rfl⟩
  · rintro ⟨l, V, W, -, hV, hW, -, -, rfl⟩
    have hWW := spin_reverse_mul hW
    have : V * Pplus * reverse W * reverse (V * Pplus * reverse W) =
        V * (Pplus * (reverse W * W) * reverse Pplus) * reverse V := by
      simp only [reverse.map_mul, reverse_reverse, mul_assoc]
    rw [map_smul, smul_mul_smul_comm, this, hWW, mul_one, Pplus_mul_reverse, mul_zero, zero_mul,
      smul_zero]

/-- Not every element with `R R̃ = ±1` is a rotor: `I` is even with `I Ĩ = −1`, and `γ₀` has
`γ₀ γ̃₀ = 1` but is odd. Neither is in the spin group. -/
theorem I_not_spin : I ∉ spinGroup Q := fun h => by
  have e : I * reverse I = -1 := by
    simp only [I, reverse.map_mul, reverse_γ]
    sta_norm
  have h1 : (-1 : STA) = 1 := e.symm.trans (spin_mul_reverse h)
  have h2 : (2 : ℝ) • (1 : STA) = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h1]; exact neg_add_cancel 1
  rcases smul_eq_zero.mp h2 with h3 | h3
  · norm_num at h3
  · exact one_ne_zero h3

theorem γ0_not_spin : γ 0 ∉ spinGroup Q := fun h =>
  vec_not_mem_even (v := basis 0) (by simp [basis]) (spinGroup.mem_even h)

end Zitter
