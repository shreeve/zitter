/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Matrix

/-!
# The canonical form of a spinor

Every even multivector `ψ` with `ψψ̃ ≠ 0` factors as

  `ψ = (ρ e^{Iβ})^{1/2} R`,  `ρ > 0`,  `R R̃ = 1`,

so a Dirac spinor is a density `ρ`, an angle `β` and a rotor `R` (Hestenes' canonical form).

* `even_selfReverse` — `ψψ̃` is a scalar plus a pseudoscalar, `α + Iβ'`.
* `canonical_form` — the factorization, with `ψψ̃ = ρ e^{Iβ}`; `canonical_unique` — `ρ` and
  `e^{Iβ}` are fixed by `ψ`.
* `canonical_rotor` — `R` maps vectors to vectors of the same square: a Lorentz transformation.
* `canonical_vec` — `ψ a ψ̃ = ρ R a R̃`: `β` drops out, so the Dirac current `ψγ₀ψ̃` is `ρ` times
  the unit timelike vector `Rγ₀R̃` (`canonical_current`).
* `null_spinor` — the hypothesis `ψψ̃ ≠ 0` is needed: `1 + γ₀γ₃` is a nonzero spinor with
  `ψψ̃ = 0` and no canonical form.

The rotor `R` is proved to act as a Lorentz transformation; showing it lies in Mathlib's
`spinGroup` would need the Cartan–Dieudonné theorem, and is not claimed here.
-/

noncomputable section

namespace Zitter

open CliffordAlgebra

/-! ## `e^{Iβ}` -/

/-- `e^{Iβ} = cos β + I sin β`. -/
def expI (β : ℝ) : STA := Real.cos β • 1 + Real.sin β • I

theorem expI_mul (a b : ℝ) : expI a * expI b = expI (a + b) := by
  simp only [expI, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, I_mul_I,
    Real.cos_add, Real.sin_add]
  module

theorem expI_zero : expI 0 = 1 := by simp [expI]

theorem expI_ne_zero (β : ℝ) : expI β ≠ 0 := fun h => by
  have := expI_mul β (-β)
  rw [h, zero_mul, add_neg_cancel, expI_zero] at this
  exact zero_ne_one this

theorem reverse_expI (β : ℝ) : reverse (expI β) = expI β := by
  simp [expI, reverse_I]

theorem I_mem_even : I ∈ even Q := by
  rw [I, mul_assoc]
  exact mul_mem (vec_mul_vec_mem_even _ _) (vec_mul_vec_mem_even _ _)

theorem expI_mem_even (β : ℝ) : expI β ∈ even Q :=
  add_mem (Subalgebra.smul_mem _ (one_mem _) _) (Subalgebra.smul_mem _ I_mem_even _)

/-- `I` commutes with every even element. -/
theorem commute_I_even {y : STA} (hy : y ∈ even Q) : Commute I y := by
  have hpair : ∀ a b : Fin 4, Commute I (γ a * γ b) := fun a b => (γγ_mul_I a b).symm
  have hk : ∀ k, Commute I (spinorElt k) := by
    intro k
    fin_cases k
    exacts [Commute.one_right _, hpair _ _, hpair _ _, hpair _ _, hpair _ _,
      (hpair _ _).mul_right (hpair _ _), hpair _ _, hpair _ _]
  have key : ∀ x ∈ Spinors, Commute I x := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hk k
    | zero => exact Commute.zero_right _
    | add x y _ _ hx hy => exact hx.add_right hy
    | smul a x _ hx => exact hx.smul_right a
  exact key _ (mem_spinors_of_mem_even hy)

theorem commute_expI_even (β : ℝ) {y : STA} (hy : y ∈ even Q) : Commute (expI β) y :=
  ((Commute.one_left y).smul_left _).add_left ((commute_I_even hy).smul_left _)

theorem vec_mul_expI (a : Spacetime) (β : ℝ) : vec a * expI β = expI (-β) * vec a := by
  simp only [expI, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, vec_mul_I,
    Real.cos_neg, Real.sin_neg, neg_smul, smul_neg]
  simp only [neg_mul, smul_mul_assoc]

/-! ## `ψψ̃` is a scalar plus a pseudoscalar -/

theorem reverse_spinorElt_sum (c : Fin 8 → ℝ) :
    (∑ k, c k • spinorElt k) + reverse (∑ k, c k • spinorElt k) =
      (2 * c 0) • (1 : STA) + (-(2 * c 5)) • I := by
  simp only [Fin.sum_univ_eight, map_add, map_smul, spinorElt, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, reverse.map_one, reverse.map_mul, reverse_γ, I]
  sta_norm
  match_scalars <;> ring

/-- An even, self-reverse element is a scalar plus a pseudoscalar. -/
theorem even_selfReverse {y : STA} (hy : y ∈ even Q) (hr : reverse y = y) :
    ∃ a b : ℝ, y = a • (1 : STA) + b • I := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (mem_spinors_of_mem_even hy)
  refine ⟨c 0, -c 5, ?_⟩
  have h := reverse_spinorElt_sum c
  rw [hr] at h
  linear_combination (norm := module) (1 / 2 : ℝ) • h

theorem reverse_mem_even {y : STA} (hy : y ∈ even Q) : reverse y ∈ even Q := by
  change _ ∈ Subalgebra.toSubmodule (even Q)
  rw [even_toSubmodule, reverse_mem_evenOdd_iff, ← even_toSubmodule]
  exact hy

/-- For a spinor `ψ`, `ψψ̃ = α + Iβ'`. -/
theorem mul_reverse_eq {ψ : STA} (hψ : ψ ∈ even Q) :
    ∃ a b : ℝ, ψ * reverse ψ = a • (1 : STA) + b • I :=
  even_selfReverse (mul_mem hψ (reverse_mem_even hψ)) (by
    rw [reverse.map_mul, reverse_reverse])

/-! ## The canonical form -/

/-- `(√ρ e^{Iβ/2})² = ρ e^{Iβ}`: the factor is the square root `(ρe^{Iβ})^{1/2}`. -/
theorem sqrt_expI_sq {ρ : ℝ} (hρ : 0 ≤ ρ) (β : ℝ) :
    (Real.sqrt ρ • expI (β / 2)) * (Real.sqrt ρ • expI (β / 2)) = ρ • expI β := by
  rw [smul_mul_smul_comm, expI_mul, Real.mul_self_sqrt hρ, add_halves]

/-- If `ψ = √ρ e^{Iβ/2} R` with `RR̃ = 1`, then `ψψ̃ = ρ e^{Iβ}`. -/
theorem canonical_mul_reverse {ρ β : ℝ} {R : STA} (hρ : 0 ≤ ρ) (hR : R * reverse R = 1) :
    (Real.sqrt ρ • (expI (β / 2) * R)) * reverse (Real.sqrt ρ • (expI (β / 2) * R)) =
      ρ • expI β := by
  rw [map_smul, reverse.map_mul, reverse_expI, smul_mul_smul_comm, Real.mul_self_sqrt hρ,
    mul_assoc, ← mul_assoc R, hR, one_mul, expI_mul, add_halves]

/-- **The canonical form.** A spinor `ψ` with `ψψ̃ ≠ 0` is `ψ = (ρ e^{Iβ})^{1/2} R` with `ρ > 0`
and `R` an even element with `RR̃ = 1`; then `ψψ̃ = ρ e^{Iβ}`. -/
theorem canonical_form {ψ : STA} (hψ : ψ ∈ even Q) (h : ψ * reverse ψ ≠ 0) :
    ∃ ρ β : ℝ, ∃ R : STA, 0 < ρ ∧ R ∈ even Q ∧ R * reverse R = 1 ∧
      ψ * reverse ψ = ρ • expI β ∧ ψ = Real.sqrt ρ • (expI (β / 2) * R) := by
  obtain ⟨a, b, hab⟩ := mul_reverse_eq hψ
  set z : ℂ := ⟨a, b⟩ with hz
  have hz0 : z ≠ 0 := by
    rintro hz0
    have ha : a = 0 := congrArg Complex.re hz0
    have hb : b = 0 := congrArg Complex.im hz0
    exact h (by rw [hab, ha, hb, zero_smul, zero_smul, add_zero])
  have hρ : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hsq : 0 < Real.sqrt ‖z‖ := Real.sqrt_pos.mpr hρ
  have hpp : ψ * reverse ψ = ‖z‖ • expI (Complex.arg z) := by
    rw [hab, expI, smul_add, smul_smul, smul_smul, Complex.norm_mul_cos_arg,
      Complex.norm_mul_sin_arg]
  refine ⟨‖z‖, Complex.arg z, (Real.sqrt ‖z‖)⁻¹ • (expI (-(Complex.arg z / 2)) * ψ), hρ,
    Subalgebra.smul_mem _ (mul_mem (expI_mem_even _) hψ) _, ?_, hpp, ?_⟩
  · rw [map_smul, reverse.map_mul, reverse_expI, smul_mul_smul_comm, mul_assoc, ← mul_assoc ψ,
      hpp, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc, expI_mul, expI_mul]
    have : -(Complex.arg z / 2) + Complex.arg z + -(Complex.arg z / 2) = 0 := by ring
    rw [this, expI_zero, ← mul_inv, Real.mul_self_sqrt hρ.le, inv_mul_cancel₀ hρ.ne', one_smul]
  · rw [mul_smul_comm, smul_smul, mul_inv_cancel₀ hsq.ne', one_smul, ← mul_assoc, expI_mul,
      add_neg_cancel, expI_zero, one_mul]

/-- The density `ρ` and the phase `e^{Iβ}` are fixed by `ψ`. -/
theorem canonical_unique {ρ ρ' β β' : ℝ} {R R' : STA} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hR : R * reverse R = 1) (hR' : R' * reverse R' = 1)
    (h : Real.sqrt ρ • (expI (β / 2) * R) = Real.sqrt ρ' • (expI (β' / 2) * R')) :
    ρ = ρ' ∧ expI β = expI β' := by
  have hpp := canonical_mul_reverse (β := β) hρ.le hR
  rw [h, canonical_mul_reverse hρ'.le hR'] at hpp
  have hf := congrArg fromSTA hpp
  have h0 : fromSTA (1 : STA) = ![1, 0, 0, 0] := fromSTA_spinorElt.1
  have hI : fromSTA I = ![0, 0, -Complex.I, 0] := by
    have h5 : fromSTA (spinorElt 5) = ![0, 0, Complex.I, 0] := fromSTA_spinorElt.2.2.2.2.2.1
    have : I = -spinorElt 5 := by
      simp only [I, spinorElt]
      simp only [Fin.isValue, Matrix.cons_val]
      sta_norm
    rw [this, map_neg, h5]; funext k; fin_cases k <;> simp
  simp only [expI, map_add, map_smul, h0, hI] at hf
  have hc := congrArg (fun v => (v 0).re) hf
  have hs := congrArg (fun v => (v 2).im) hf
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.smul_cons, Complex.real_smul,
      Complex.ofReal_cos, mul_one, smul_zero, Matrix.smul_empty, smul_neg, Complex.ofReal_sin,
      Matrix.add_cons, Matrix.head_cons, add_zero, Matrix.tail_cons, zero_add,
      Matrix.empty_add_empty, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, Complex.mul_re,
      Complex.ofReal_re, Complex.cos_ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_im, mul_zero,
      sub_zero, Matrix.cons_val, Complex.neg_im, Complex.mul_im, Complex.sin_ofReal_re,
      Complex.I_im, Complex.sin_ofReal_im, Complex.I_re, sub_self, neg_inj] at hc hs
  have hcs : ρ ^ 2 = ρ' ^ 2 := by
    have e1 := Real.sin_sq_add_cos_sq β
    have e2 := Real.sin_sq_add_cos_sq β'
    linear_combination -ρ ^ 2 * e1 + ρ' ^ 2 * e2 - (ρ' * Real.cos β' + ρ * Real.cos β) * hc -
      (ρ' * Real.sin β' + ρ * Real.sin β) * hs
  have hρρ : ρ = ρ' := by nlinarith
  subst hρρ
  refine ⟨rfl, ?_⟩
  rw [expI, expI, mul_left_cancel₀ hρ.ne' hc, mul_left_cancel₀ hρ.ne' hs]

/-! ## `R` is a Lorentz transformation; the current -/

theorem reverse_mul_eq_one {R : STA} (hR : R * reverse R = 1) : reverse R * R = 1 := by
  have hinj : Function.Injective (LinearMap.mulLeft ℝ R) := by
    rw [LinearMap.injective_iff_surjective]
    intro y; exact ⟨reverse R * y, by simp [← mul_assoc, hR]⟩
  apply hinj
  simp only [LinearMap.mulLeft_apply, ← mul_assoc, hR, one_mul, mul_one]

/-- An odd, self-reverse element is a vector. -/
theorem odd_selfReverse {y : STA} (hy : y ∈ evenOdd Q 1) (hr : reverse y = y) :
    ∃ w, y = vec w := by
  have hy' : y ∈ V := V_eq_top ▸ Submodule.mem_top
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy'
  have hsplit : ∑ i, c i • mono i =
      (c 0 • mono 0 + c 5 • mono 5 + c 6 • mono 6 + c 7 • mono 7 + c 8 • mono 8 +
        c 9 • mono 9 + c 10 • mono 10 + c 15 • mono 15) +
      (c 1 • mono 1 + c 2 • mono 2 + c 3 • mono 3 + c 4 • mono 4 + c 11 • mono 11 +
        c 12 • mono 12 + c 13 • mono 13 + c 14 • mono 14) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc]
    abel
  have hev : c 0 • mono 0 + c 5 • mono 5 + c 6 • mono 6 + c 7 • mono 7 + c 8 • mono 8 +
      c 9 • mono 9 + c 10 • mono 10 + c 15 • mono 15 ∈ evenOdd Q 0 := by
    rw [← even_toSubmodule]
    have h2 : ∀ a b : Fin 4, γ a * γ b ∈ even Q := fun a b => vec_mul_vec_mem_even _ _
    have h4 : γ 0 * (γ 1 * (γ 2 * γ 3)) ∈ even Q := by
      rw [← mul_assoc]; exact mul_mem (h2 _ _) (h2 _ _)
    repeat' apply add_mem
    all_goals apply Subalgebra.smul_mem
    exacts [one_mem _, h2 _ _, h2 _ _, h2 _ _, h2 _ _, h2 _ _, h2 _ _, h4]
  have hod : c 1 • mono 1 + c 2 • mono 2 + c 3 • mono 3 + c 4 • mono 4 + c 11 • mono 11 +
      c 12 • mono 12 + c 13 • mono 13 + c 14 • mono 14 ∈ evenOdd Q 1 := by
    repeat' apply add_mem
    all_goals exact Submodule.smul_mem _ _ (mono_odd_mem _ (by decide))
  have hev0 : c 0 • mono 0 + c 5 • mono 5 + c 6 • mono 6 + c 7 • mono 7 + c 8 • mono 8 +
      c 9 • mono 9 + c 10 • mono 10 + c 15 • mono 15 = 0 := by
    refine Submodule.disjoint_def.mp (evenOdd_isCompl Q).disjoint _ hev ?_
    have := sub_mem hy hod
    rwa [hsplit, add_sub_cancel_right] at this
  rw [hsplit, hev0, zero_add] at hr ⊢
  refine ⟨![c 1, c 2, c 3, c 4], ?_⟩
  have hsum : ∀ x : STA, x = c 1 • mono 1 + c 2 • mono 2 + c 3 • mono 3 + c 4 • mono 4 +
      c 11 • mono 11 + c 12 • mono 12 + c 13 • mono 13 + c 14 • mono 14 →
      x + reverse x = (2 : ℝ) • vec ![c 1, c 2, c 3, c 4] := by
    rintro x rfl
    rw [vec_eq]
    simp only [map_add, map_smul, mono, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, reverse.map_mul, reverse_γ]
    sta_norm
    match_scalars <;> ring
  have h := hsum _ rfl
  rw [hr] at h
  linear_combination (norm := module) (1 / 2 : ℝ) • h

/-- An even `R` with `RR̃ = 1` maps every vector to a vector of the same square: `a ↦ RaR̃` is a
Lorentz transformation. -/
theorem canonical_rotor {R : STA} (hRe : R ∈ even Q) (hR : R * reverse R = 1) (v : Spacetime) :
    ∃ w, R * vec v * reverse R = vec w ∧ Q w = Q v := by
  have hRe' : R ∈ evenOdd Q 0 := by rw [← even_toSubmodule]; exact hRe
  have hodd : R * vec v * reverse R ∈ evenOdd Q 1 := by
    have := SetLike.mul_mem_graded (SetLike.mul_mem_graded hRe' (ι_mem_evenOdd_one Q v))
      (show reverse R ∈ evenOdd Q 0 by rw [← even_toSubmodule]; exact reverse_mem_even hRe)
    simpa using this
  obtain ⟨w, hw⟩ := odd_selfReverse hodd (by
    rw [reverse.map_mul, reverse.map_mul, reverse_reverse, reverse_ι, mul_assoc])
  refine ⟨w, hw, ?_⟩
  have hsq : vec w * vec w = R * (vec v * vec v) * reverse R := by
    rw [← hw]
    simp only [mul_assoc]
    rw [← mul_assoc (reverse R) R, reverse_mul_eq_one hR, one_mul]
  rw [vec_mul_self, vec_mul_self, mul_smul_comm, mul_one, smul_mul_assoc, hR] at hsq
  exact smul_left_injective ℝ one_ne_zero hsq

/-- `ψ a ψ̃ = ρ R a R̃`: the angle `β` drops out of every bilinear vector. -/
theorem canonical_vec {ρ β : ℝ} {R : STA} (hρ : 0 ≤ ρ) (hRe : R ∈ even Q) (a : Spacetime) :
    (Real.sqrt ρ • (expI (β / 2) * R)) * vec a * reverse (Real.sqrt ρ • (expI (β / 2) * R)) =
      ρ • (R * vec a * reverse R) := by
  have hE : expI (β / 2) * vec a * expI (β / 2) = vec a := by
    rw [show expI (β / 2) * vec a = vec a * expI (-(β / 2)) by rw [vec_mul_expI, neg_neg],
      mul_assoc, expI_mul, neg_add_cancel, expI_zero, mul_one]
  rw [map_smul, reverse.map_mul, reverse_expI, smul_mul_assoc, smul_mul_smul_comm,
    Real.mul_self_sqrt hρ, (commute_expI_even _ hRe).eq,
    ← (commute_expI_even _ (reverse_mem_even hRe)).eq]
  congr 1
  conv_rhs => rw [← hE]
  simp only [mul_assoc]

/-- The Dirac current `ψγ₀ψ̃` of a spinor with `ψψ̃ ≠ 0` is `ρ v`, with `v` a unit timelike
vector: `ρ > 0` is the density and `v` the velocity. -/
theorem canonical_current {ψ : STA} (hψ : ψ ∈ even Q) (h : ψ * reverse ψ ≠ 0) :
    ∃ ρ : ℝ, ∃ v : Spacetime, 0 < ρ ∧ Q v = 1 ∧ ψ * γ 0 * reverse ψ = ρ • vec v := by
  obtain ⟨ρ, β, R, hρ, hRe, hR, -, rfl⟩ := canonical_form hψ h
  obtain ⟨v, hv, hQ⟩ := canonical_rotor hRe hR (basis 0)
  refine ⟨ρ, v, hρ, by rw [hQ, Q_basis]; rfl, ?_⟩
  rw [γ, canonical_vec hρ.le hRe, hv]

/-! ## The hypothesis `ψψ̃ ≠ 0` is needed -/

/-- `1 + γ₀γ₃` is a nonzero spinor with `ψψ̃ = 0`, and it has no canonical form. -/
theorem null_spinor :
    (1 + γ 0 * γ 3) ∈ even Q ∧ (1 + γ 0 * γ 3) ≠ 0 ∧ (1 + γ 0 * γ 3) * reverse (1 + γ 0 * γ 3) = 0 ∧
      ¬ ∃ ρ β : ℝ, ∃ R : STA, 0 < ρ ∧ R * reverse R = 1 ∧
        (1 + γ 0 * γ 3) = Real.sqrt ρ • (expI (β / 2) * R) := by
  have hnull : (1 + γ 0 * γ 3) * reverse (1 + γ 0 * γ 3) = 0 := by
    simp only [map_add, reverse.map_one, reverse.map_mul, reverse_γ]; sta_norm; abel
  refine ⟨add_mem (one_mem _) (vec_mul_vec_mem_even _ _), fun h0 => ?_, hnull, ?_⟩
  · have h0' := congrArg fromSTA h0
    have e0 : fromSTA (1 : STA) = ![1, 0, 0, 0] := fromSTA_spinorElt.1
    have e4 : fromSTA (γ 0 * γ 3) = ![0, 0, 1, 0] := fromSTA_spinorElt.2.2.2.2.1
    rw [map_add, e0, e4, map_zero] at h0'
    simpa using congrFun h0' 0
  · rintro ⟨ρ, β, R, hρ, hR, heq⟩
    have := canonical_mul_reverse (β := β) hρ.le hR
    rw [← heq, hnull] at this
    exact smul_ne_zero hρ.ne' (expI_ne_zero β) this.symm

end Zitter
