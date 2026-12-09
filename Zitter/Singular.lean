/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Tetrode

/-!
# Spinors with `ψψ̃ = 0`

A spinor with `ψψ̃ = 0` has no canonical form `(ρe^{Iβ})^{1/2} R` (`singular_no_canonical`). This
file gives the form it does have.

**An idempotent fixes it** (`singular_iff`). For an even `ψ`, `ψψ̃ = 0` exactly when `ψ n = ψ` for
some unit relative vector `n = n₁σ₁ + n₂σ₂ + n₃σ₃`: `ψ` lies in the left ideal of the idempotent
`½(1 + n)`. For `ψ ≠ 0` the vector `n` is
`ψ†ψ/J⁰ − 1`, with `ψ† = γ₀ψ̃γ₀`; the proof uses `ψψ†ψ = 2J⁰ψ`, a Cayley–Hamilton identity of the
even subalgebra.

**The factorization** (`singular_factor`). `ψψ̃ = 0` exactly when

  `ψ = λ V ½(1 + σ₃) W̃`,  `λ ≥ 0`,

with `V` and `W` spatial rotors (unit quaternions `d₀ + d₁ γ₂γ₁ + d₂ γ₃γ₂ + d₃ γ₃γ₁`, which commute
with `γ₀`). The idempotent `½(1 + σ₃)` takes the place of `e^{Iβ}` in the canonical form, and the
two rotors take the place of `R`. The current is `ψγ₀ψ̃ = (λ²/2)(γ₀ + Vγ₃Ṽ)`
(`singular_factor_current`): lightlike, along `γ₀` plus a spatial unit vector.

The parameters count `1 + 3 + 3 = 7`, one more than the six dimensions of the set `ψψ̃ = 0`: a
rotation `e^{−iσ₃α/2}` applied to both `V` and `W` commutes with `½(1 + σ₃)` and changes nothing.
-/

noncomputable section

namespace Zitter

open CliffordAlgebra Real

/-! ## Relative vectors and spatial rotors -/

/-- The relative vector `n₁σ₁ + n₂σ₂ + n₃σ₃`, `σₖ = γₖγ₀`. -/
def relVec (n : Fin 3 → ℝ) : STA := n 0 • (γ 1 * γ 0) + n 1 • (γ 2 * γ 0) + n 2 • (γ 3 * γ 0)

theorem reverse_relVec (n : Fin 3 → ℝ) : reverse (relVec n) = -relVec n := by
  simp only [relVec, map_add, map_smul, reverse.map_mul, reverse_γ]
  sta_norm
  match_scalars <;> ring

theorem relVec_sq (n : Fin 3 → ℝ) :
    relVec n * relVec n = (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) • (1 : STA) := by
  simp only [relVec]
  sta_norm
  match_scalars <;> ring

theorem relVec_smul (t : ℝ) (n : Fin 3 → ℝ) : relVec (t • n) = t • relVec n := by
  simp only [relVec, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]

/-- A spatial rotor (a quaternion) `d₀ + d₁ γ₂γ₁ + d₂ γ₃γ₂ + d₃ γ₃γ₁`. -/
def spatialRotor (d : Fin 4 → ℝ) : STA :=
  d 0 • 1 + d 1 • (γ 2 * γ 1) + d 2 • (γ 3 * γ 2) + d 3 • (γ 3 * γ 1)

theorem spatialRotor_mem_even (d : Fin 4 → ℝ) : spatialRotor d ∈ even Q := by
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;>
    exact Subalgebra.smul_mem _ (by first | exact one_mem _ | exact vec_mul_vec_mem_even _ _) _

theorem spatialRotor_mul_reverse (d : Fin 4 → ℝ) :
    spatialRotor d * reverse (spatialRotor d) =
      (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2) • (1 : STA) := by
  simp only [spatialRotor, map_add, map_smul, reverse.map_one, reverse.map_mul, reverse_γ]
  sta_norm
  match_scalars <;> ring

theorem reverse_spatialRotor_mul (d : Fin 4 → ℝ) :
    reverse (spatialRotor d) * spatialRotor d =
      (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2) • (1 : STA) := by
  simp only [spatialRotor, map_add, map_smul, reverse.map_one, reverse.map_mul, reverse_γ]
  sta_norm
  match_scalars <;> ring

theorem spatialRotor_comm_γ0 (d : Fin 4 → ℝ) : spatialRotor d * γ 0 = γ 0 * spatialRotor d := by
  simp only [spatialRotor]
  sta_norm

theorem spatialRotor_smul (t : ℝ) (d : Fin 4 → ℝ) : spatialRotor (t • d) = t • spatialRotor d := by
  simp only [spatialRotor, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]

/-- A spatial rotor turns `σ₃` into the relative vector of its rotation matrix's third column. -/
theorem spatialRotor_conj_σ3 (d : Fin 4 → ℝ) :
    spatialRotor d * (γ 3 * γ 0) * reverse (spatialRotor d) =
      relVec ![2 * (d 0 * d 3 + d 1 * d 2), 2 * (d 0 * d 2 - d 1 * d 3),
        d 0 ^ 2 + d 1 ^ 2 - d 2 ^ 2 - d 3 ^ 2] := by
  simp only [spatialRotor, relVec, map_add, map_smul, reverse.map_one, reverse.map_mul, reverse_γ,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  sta_norm
  match_scalars <;> ring

/-- Every unit relative vector is `Wσ₃W̃` for a unit spatial rotor `W`. -/
theorem exists_spatialRotor_to {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    ∃ b : Fin 4 → ℝ, b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2 = 1 ∧
      spatialRotor b * (γ 3 * γ 0) * reverse (spatialRotor b) = relVec n := by
  by_cases h : n 2 = -1
  · have h0 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    have h1 : n 1 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    refine ⟨![0, 0, 1, 0], by simp, ?_⟩
    rw [spatialRotor_conj_σ3]
    congr 1
    ext i; fin_cases i <;> simp [h, h0, h1]
  · have hpos : 0 < 1 + n 2 := by
      have : n 2 ≥ -1 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2 + 1)]
      exact lt_of_le_of_ne (by linarith) (fun h' => h (by linarith))
    set s := Real.sqrt (2 * (1 + n 2)) with hs
    have hs2 : s ^ 2 = 2 * (1 + n 2) := Real.sq_sqrt (by linarith)
    have hs0 : s ≠ 0 := by positivity
    have hss : 1 / s * (1 / s) = 1 / (2 * (1 + n 2)) := by
      rw [← hs2]; field_simp
    refine ⟨(1 / s) • ![1 + n 2, 0, n 1, n 0], ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_pow]
      rw [← mul_add, ← mul_add, ← mul_add, div_pow, one_pow, hs2]
      field_simp
      linear_combination hn
    · rw [spatialRotor_smul, map_smul]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [hss, spatialRotor_conj_σ3, ← relVec_smul]
      congr 1
      ext i
      fin_cases i <;> simp <;> field_simp
      linear_combination (-1 : ℝ) * hn

/-! ## The idempotent characterization -/

theorem spinorOf_revMul (c : Fin 8 → ℝ) :
    reverse (spinorOf c) * spinorOf c = bilinA c • (1 : STA) + bilinB c • I := by
  simp only [spinorOf, Fin.sum_univ_eight, spinorElt, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, map_add, map_smul, reverse.map_one, reverse.map_mul, reverse_γ, bilinA, bilinB,
    I]
  sta_norm
  match_scalars <;> ring

/-- `ψψ̃ = ψ̃ψ` for every spinor. -/
theorem mulRev_eq_revMul {ψ : STA} (hψ : ψ ∈ even Q) : ψ * reverse ψ = reverse ψ * ψ := by
  obtain ⟨c, rfl⟩ := exists_spinorOf hψ
  rw [spinorOf_mulRev, spinorOf_revMul]

/-- The relative-vector part of `ψ†ψ = γ₀ψ̃γ₀ψ`. -/
def hermVec (c : Fin 8 → ℝ) : Fin 3 → ℝ :=
  ![-2 * (c 0 * c 7 - c 1 * c 6 + c 2 * c 5 - c 3 * c 4),
    -2 * (c 0 * c 6 + c 1 * c 7 - c 2 * c 4 - c 3 * c 5),
    -2 * (c 0 * c 4 + c 1 * c 5 + c 2 * c 6 + c 3 * c 7)]

/-- `ψ†ψ = J⁰ + h·σ`: a scalar plus a relative vector. -/
theorem spinorOf_herm (c : Fin 8 → ℝ) :
    γ 0 * reverse (spinorOf c) * γ 0 * spinorOf c =
      currentOf c 0 • (1 : STA) + relVec (hermVec c) := by
  simp only [spinorOf, Fin.sum_univ_eight, spinorElt, hermVec, currentOf, relVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_smul,
    reverse.map_one, reverse.map_mul, reverse_γ]
  sta_norm
  match_scalars <;> ring

theorem vec_γ0_anticomm (j : Spacetime) : vec j * γ 0 + γ 0 * vec j = (2 * j 0) • (1 : STA) := by
  rw [vec_eq]
  sta_norm
  match_scalars <;> ring

/-- **Cayley–Hamilton for a singular spinor**: `ψψ̃ = 0` gives `ψ ψ† ψ = 2J⁰ ψ`. -/
theorem singular_cayley {c : Fin 8 → ℝ} (h0 : spinorOf c * reverse (spinorOf c) = 0) :
    spinorOf c * (γ 0 * reverse (spinorOf c) * γ 0 * spinorOf c) =
      (2 * currentOf c 0) • spinorOf c := by
  set ψ := spinorOf c
  have hrev : reverse ψ * ψ = 0 := by rw [spinorOf_revMul, ← spinorOf_mulRev]; exact h0
  have hj := spinorOf_current c
  have e1 : ψ * (γ 0 * reverse ψ * γ 0 * ψ) = (ψ * γ 0 * reverse ψ) * γ 0 * ψ := by
    simp only [mul_assoc]
  have e2 : vec (currentOf c) * γ 0 =
      (2 * currentOf c 0) • (1 : STA) - γ 0 * vec (currentOf c) := by
    rw [← vec_γ0_anticomm]; abel
  have e3 : γ 0 * (ψ * γ 0 * reverse ψ) * ψ = γ 0 * ψ * γ 0 * (reverse ψ * ψ) := by
    simp only [mul_assoc]
  rw [e1, hj, e2, sub_mul, ← hj, e3, hrev, mul_zero, sub_zero, smul_mul_assoc,
    one_mul]

/-- **Singular spinors are fixed by an idempotent.** For an even `ψ`, `ψψ̃ = 0` exactly when
`ψ n = ψ` for some unit relative vector `n`. -/
theorem singular_iff {ψ : STA} (hψ : ψ ∈ even Q) :
    ψ * reverse ψ = 0 ↔
      ∃ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 ∧ ψ * relVec n = ψ := by
  constructor
  · intro h0
    obtain ⟨c, rfl⟩ := exists_spinorOf hψ
    by_cases hz : spinorOf c = 0
    · exact ⟨![0, 0, 1], by simp, by rw [hz, zero_mul]⟩
    obtain ⟨j, hj, -, hpos⟩ := current_future hψ
    have hjc : j = currentOf c := vec_injective (hj.symm.trans (spinorOf_current c))
    subst hjc
    have hj0 := hpos hz
    set J0 := currentOf c 0
    set K := γ 0 * reverse (spinorOf c) * γ 0 * spinorOf c with hK
    have hψK := singular_cayley h0
    have hKK : K * K = (2 * J0) • K := by
      have : K * K = γ 0 * reverse (spinorOf c) * γ 0 * (spinorOf c * K) := by
        simp only [hK, mul_assoc]
      rw [this, hψK, mul_smul_comm]
    have hKf : K = J0 • (1 : STA) + relVec (hermVec c) := spinorOf_herm c
    set h := hermVec c
    have hsq : (J0 ^ 2 + (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2)) • (1 : STA) = (2 * J0 ^ 2) • (1 : STA) := by
      have e := hKK
      rw [hKf] at e
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, relVec_sq,
        smul_smul, smul_add] at e
      linear_combination (norm := module) e
    have hn2 := smul_left_injective ℝ one_ne_zero hsq
    refine ⟨(1 / J0) • h, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      linarith
    · have hR : spinorOf c * relVec h = J0 • spinorOf c := by
        have e : spinorOf c * K = J0 • spinorOf c + spinorOf c * relVec h := by
          rw [hKf, mul_add, mul_smul_comm, mul_one]
        rw [hψK] at e
        have : spinorOf c * relVec h = (2 * J0) • spinorOf c - J0 • spinorOf c := by
          rw [e]; abel
        rw [this]; module
      rw [relVec_smul, mul_smul_comm, hR, smul_smul, one_div, inv_mul_cancel₀ hj0.ne', one_smul]
  · rintro ⟨n, -, hn⟩
    have h1 : relVec n * reverse ψ = -reverse ψ := by
      have := congrArg reverse hn
      rw [reverse.map_mul, reverse_relVec, neg_mul] at this
      exact neg_eq_iff_eq_neg.mp this
    have h2 : ψ * reverse ψ = -(ψ * reverse ψ) :=
      calc ψ * reverse ψ = ψ * relVec n * reverse ψ := by rw [hn]
        _ = ψ * (relVec n * reverse ψ) := mul_assoc _ _ _
        _ = -(ψ * reverse ψ) := by rw [h1, mul_neg]
    have h3 : (2 : ℝ) • (ψ * reverse ψ) = 0 := by
      rw [two_smul]; nth_rewrite 1 [h2]; exact neg_add_cancel _
    rcases smul_eq_zero.mp h3 with h | h
    · norm_num at h
    · exact h

/-! ## The factorization -/

/-- The idempotent `½(1 + σ₃)`. -/
def Pplus : STA := (1 / 2 : ℝ) • (1 + γ 3 * γ 0)

/-- The idempotent `½(1 + σ₃)` is itself a singular spinor (`P P̃ = 0`). -/
theorem Pplus_mul_reverse : Pplus * reverse Pplus = 0 := by
  simp only [Pplus, map_smul, map_add, reverse.map_one, reverse.map_mul, reverse_γ]
  sta_norm
  match_scalars <;> ring

theorem Pplus_mul_Pplus : Pplus * Pplus = Pplus := by
  simp only [Pplus]
  sta_norm
  match_scalars <;> ring

/-- `½(1 + σ₃)` absorbs the odd half of a spinor: `ψ P = q P` with `q` the quaternion with
coordinates `cₖ − cₖ₊₄`. -/
theorem spinorOf_mul_Pplus (c : Fin 8 → ℝ) :
    spinorOf c * Pplus = spatialRotor ![c 0 - c 4, c 1 - c 5, c 2 - c 6, c 3 - c 7] * Pplus := by
  simp only [spinorOf, Fin.sum_univ_eight, spinorElt, spatialRotor, Pplus, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  sta_norm
  match_scalars <;> ring

/-- `W P W̃ = ½(1 + Wσ₃W̃)` for a unit spatial rotor. -/
theorem conj_Pplus {b : Fin 4 → ℝ} (hb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2 = 1) :
    spatialRotor b * Pplus * reverse (spatialRotor b) =
      (1 / 2 : ℝ) • (1 + spatialRotor b * (γ 3 * γ 0) * reverse (spatialRotor b)) := by
  simp only [Pplus, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one,
    spatialRotor_mul_reverse, hb, one_smul]

/-- **The factorization of singular spinors.** For an even `ψ`, `ψψ̃ = 0` exactly when
`ψ = λ V ½(1 + σ₃) W̃` with `λ ≥ 0` and unit spatial rotors `V`, `W`. -/
theorem singular_factor {ψ : STA} (hψ : ψ ∈ even Q) :
    ψ * reverse ψ = 0 ↔
      ∃ (l : ℝ) (a b : Fin 4 → ℝ), 0 ≤ l ∧ a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 = 1 ∧
        b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2 = 1 ∧
        ψ = l • (spatialRotor a * Pplus * reverse (spatialRotor b)) := by
  constructor
  · intro h0
    obtain ⟨n, hn, hψn⟩ := (singular_iff hψ).mp h0
    obtain ⟨b, hb, hbn⟩ := exists_spatialRotor_to hn
    set W := spatialRotor b
    have hfix : ψ = ψ * W * Pplus * reverse W := by
      rw [show ψ * W * Pplus * reverse W = ψ * (W * Pplus * reverse W) by simp only [mul_assoc],
        conj_Pplus hb, hbn, mul_smul_comm, mul_add, mul_one, hψn]
      module
    obtain ⟨c, hc⟩ := exists_spinorOf (mul_mem hψ (spatialRotor_mem_even b))
    set d : Fin 4 → ℝ := ![c 0 - c 4, c 1 - c 5, c 2 - c 6, c 3 - c 7]
    have hψd : ψ = spatialRotor d * Pplus * reverse W := by
      rw [hfix, hc, spinorOf_mul_Pplus]
    set D := d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2
    by_cases hD : D = 0
    · have hd : d = 0 := by
        have h0' : d 0 = 0 := by
          nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2), sq_nonneg (d 3)]
        have h1' : d 1 = 0 := by
          nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2), sq_nonneg (d 3)]
        have h2' : d 2 = 0 := by
          nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2), sq_nonneg (d 3)]
        have h3' : d 3 = 0 := by
          nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2), sq_nonneg (d 3)]
        ext i; fin_cases i <;> simp [h0', h1', h2', h3']
      refine ⟨0, ![1, 0, 0, 0], b, le_rfl, by simp, hb, ?_⟩
      rw [hψd, hd, zero_smul]
      simp [spatialRotor]
    · have hDpos : 0 < D := lt_of_le_of_ne (by positivity) (Ne.symm hD)
      set l := Real.sqrt D
      have hl : 0 < l := Real.sqrt_pos.mpr hDpos
      have hl2 : l ^ 2 = D := Real.sq_sqrt hDpos.le
      refine ⟨l, (1 / l) • d, b, hl.le, ?_, hb, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
        linarith
      · rw [hψd, spatialRotor_smul, smul_mul_assoc, smul_mul_assoc, smul_smul,
          mul_one_div_cancel hl.ne', one_smul]
  · rintro ⟨l, a, b, -, -, hb, rfl⟩
    have hWW : reverse (spatialRotor b) * spatialRotor b = 1 := by
      rw [reverse_spatialRotor_mul, hb, one_smul]
    have : spatialRotor a * Pplus * reverse (spatialRotor b) *
        reverse (spatialRotor a * Pplus * reverse (spatialRotor b)) =
        spatialRotor a * (Pplus * (reverse (spatialRotor b) * spatialRotor b) * reverse Pplus) *
          reverse (spatialRotor a) := by
      simp only [reverse.map_mul, reverse_reverse, mul_assoc]
    rw [map_smul, smul_mul_smul_comm, this, hWW, mul_one, Pplus_mul_reverse, mul_zero, zero_mul,
      smul_zero]

/-- **The current of a singular spinor** `λ V ½(1 + σ₃) W̃` is `(λ²/2)(γ₀ + Vγ₃Ṽ)`: lightlike. -/
theorem singular_factor_current (l : ℝ) {a b : Fin 4 → ℝ}
    (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 = 1)
    (hb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2 = 1) :
    (l • (spatialRotor a * Pplus * reverse (spatialRotor b))) * γ 0 *
        reverse (l • (spatialRotor a * Pplus * reverse (spatialRotor b))) =
      (l ^ 2 / 2) • (γ 0 + spatialRotor a * γ 3 * reverse (spatialRotor a)) := by
  have hWW : reverse (spatialRotor b) * spatialRotor b = 1 := by
    rw [reverse_spatialRotor_mul, hb, one_smul]
  have hVV : spatialRotor a * reverse (spatialRotor a) = 1 := by
    rw [spatialRotor_mul_reverse, ha, one_smul]
  have hW0 : reverse (spatialRotor b) * γ 0 * spatialRotor b = γ 0 := by
    have : reverse (spatialRotor b) * γ 0 = γ 0 * reverse (spatialRotor b) := by
      simp only [spatialRotor, map_add, map_smul, reverse.map_one, reverse.map_mul, reverse_γ]
      sta_norm
    rw [this, mul_assoc, hWW, mul_one]
  have hP : Pplus * γ 0 * reverse Pplus = (1 / 2 : ℝ) • (γ 0 + γ 3) := by
    simp only [Pplus, map_smul, map_add, reverse.map_one, reverse.map_mul, reverse_γ]
    sta_norm
    match_scalars <;> ring
  have e : spatialRotor a * Pplus * reverse (spatialRotor b) * γ 0 *
      reverse (spatialRotor a * Pplus * reverse (spatialRotor b)) =
      spatialRotor a * (Pplus * (reverse (spatialRotor b) * γ 0 * spatialRotor b) * reverse Pplus) *
        reverse (spatialRotor a) := by
    simp only [reverse.map_mul, reverse_reverse, mul_assoc]
  rw [map_smul, smul_mul_assoc, smul_mul_smul_comm, e, hW0, hP, mul_smul_comm, smul_mul_assoc,
    mul_add, add_mul, spatialRotor_comm_γ0, mul_assoc (γ 0), hVV, mul_one, smul_smul]
  congr 1; ring

/-! ## Examples -/

/-- A regular spinor is not: `1` is fixed by no unit relative vector. -/
theorem one_not_fixed (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    (1 : STA) * relVec n ≠ 1 := by
  intro h
  have := (singular_iff (one_mem (even Q))).mpr ⟨n, hn, h⟩
  rw [reverse.map_one, one_mul] at this
  exact one_ne_zero this

end Zitter
