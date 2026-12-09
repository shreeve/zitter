/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Gauge
import Zitter.Finite

/-!
# The matrix Dirac equation is the Dirac–Hestenes equation

The usual Dirac equation acts on column spinors `Ψ : ℝ^{1,3} → ℂ⁴` with the standard
(Dirac–Pauli) matrices `γ̂_μ`:

  `iħ γ̂^μ ∂_μ Ψ = m Ψ`.

This file proves it is the Dirac–Hestenes equation in another notation.

* `diracRep` — the matrices `γ̂_μ` satisfy the Clifford relations (`gammaMap_sq`), so
  `γ_μ ↦ γ̂_μ` extends to a representation `ρ : STA → M₄(ℂ)`.
* `toSTA : ℂ⁴ → STA⁺` — an explicit real-linear bijection onto the even subalgebra
  (`toSTA_mem_even`, `fromSTA_toSTA`, `toSTA_fromSTA`; `spinorEquiv`), under which the matrix
  operations become algebra operations: `γ̂_μ Ψ ↔ γ_μ ψ γ₀` (`toSTA_γhat`) and `iΨ ↔ ψ iσ₃`
  (`toSTA_I`).
* `diracMatrix_iff` — `Ψ` solves the matrix Dirac equation exactly when `toSTA ∘ Ψ` solves the
  Dirac–Hestenes equation; `diracHestenes_iff_matrix` — every Dirac–Hestenes solution arises so.
* `fromSTA_restWave`, `matrix_restSolution`, `matrix_wrongEnergy` — the rest spinor
  `(e^{−imt/ħ}, 0, 0, 0)` solves the matrix equation and the wrong energy does not.

The lower two components enter with the sign that makes the standard matrices match
(`ψ = φ − η σ₃` in Pauli-spinor terms); the overall convention is otherwise Doran–Lasenby's.
-/

noncomputable section

namespace Zitter

open CliffordAlgebra

/-! ## The Dirac matrices and the representation -/

/-- The standard Dirac–Pauli matrices `γ̂₀ = diag(1, 1, −1, −1)`, `γ̂ₖ = [[0, σₖ], [−σₖ, 0]]`. -/
def γhat : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1],
    !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0],
    !![0, 0, 0, -Complex.I; 0, 0, Complex.I, 0; 0, Complex.I, 0, 0; -Complex.I, 0, 0, 0],
    !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]]

def gammaMap : Spacetime →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
  (LinearMap.proj 0).smulRight (γhat 0) + (LinearMap.proj 1).smulRight (γhat 1) +
  (LinearMap.proj 2).smulRight (γhat 2) + (LinearMap.proj 3).smulRight (γhat 3)

theorem gammaMap_sq (v : Spacetime) :
    gammaMap v * gammaMap v = algebraMap ℝ (Matrix (Fin 4) (Fin 4) ℂ) (Q v) := by
  rw [Algebra.algebraMap_eq_smul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [gammaMap, Fin.isValue, γhat, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, LinearMap.add_apply, LinearMap.coe_smulRight, LinearMap.coe_proj,
        Function.eval, Matrix.smul_of, Matrix.smul_cons, Complex.real_smul, mul_one, smul_zero,
        Matrix.smul_empty, smul_neg, Matrix.of_add_of, Matrix.add_cons, Matrix.head_cons, add_zero,
        Matrix.tail_cons, zero_add, Matrix.empty_add_empty, Fin.zero_eta, Matrix.mul_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_four, mul_zero,
        mul_neg, Q_apply, pow_two, Matrix.smul_apply, Matrix.one_apply_eq, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ext_iff, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero, Complex.neg_re, Complex.I_re, Complex.I_im, sub_self, neg_zero,
        Complex.add_im, Complex.neg_im, Complex.mul_im, neg_mul, neg_neg, Complex.sub_re, zero_mul,
        Complex.sub_im, Fin.mk_one, Nat.reduceAdd, ne_eq, zero_ne_one, not_false_eq_true,
        Matrix.one_apply_ne, Complex.zero_re, Complex.zero_im, Fin.reduceFinMk, Fin.reduceEq,
        and_true, one_ne_zero] <;> (first | ring1 | (constructor <;> ring1))


/-- The Dirac representation `ρ : STA → M₄(ℂ)`, with `ρ(γ_μ) = γ̂_μ`. -/
def diracRep : STA →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ := lift Q ⟨gammaMap, gammaMap_sq⟩

theorem diracRep_γ (μ : Fin 4) : diracRep (γ μ) = γhat μ := by
  rw [γ, diracRep, lift_ι_apply]
  fin_cases μ <;> simp [gammaMap, basis]

/-- The spin-up rest spinor `(1, 0, 0, 0)`. -/
def spinUp : Fin 4 → ℂ := ![1, 0, 0, 0]

/-- From the algebra to column spinors: `ψ ↦ ρ(ψ) (1,0,0,0)`. -/
def fromSTA : STA →ₗ[ℝ] (Fin 4 → ℂ) where
  toFun ψ := (diracRep ψ).mulVec spinUp
  map_add' a b := by simp [Matrix.add_mulVec]
  map_smul' c a := by simp [Matrix.smul_mulVec]

/-- The eight real basis elements of the even subalgebra used for column spinors. -/
def spinorElt : Fin 8 → STA :=
  ![1, γ 2 * γ 1, γ 3 * γ 2, γ 3 * γ 1, γ 0 * γ 3, γ 2 * γ 1 * (γ 0 * γ 3), γ 0 * γ 2, γ 0 * γ 1]

/-- From column spinors to the even subalgebra. -/
def toSTA : (Fin 4 → ℂ) →ₗ[ℝ] STA :=
  (Complex.reLm.comp (LinearMap.proj 0)).smulRight (spinorElt 0) +
  (Complex.imLm.comp (LinearMap.proj 0)).smulRight (spinorElt 1) +
  (Complex.imLm.comp (LinearMap.proj 1)).smulRight (spinorElt 2) +
  (Complex.reLm.comp (LinearMap.proj 1)).smulRight (spinorElt 3) +
  (Complex.reLm.comp (LinearMap.proj 2)).smulRight (spinorElt 4) +
  (Complex.imLm.comp (LinearMap.proj 2)).smulRight (spinorElt 5) +
  (Complex.imLm.comp (LinearMap.proj 3)).smulRight (spinorElt 6) +
  (Complex.reLm.comp (LinearMap.proj 3)).smulRight (spinorElt 7)

theorem toSTA_apply (Ψ : Fin 4 → ℂ) : toSTA Ψ =
    (Ψ 0).re • (1 : STA) + (Ψ 0).im • (γ 2 * γ 1) + (Ψ 1).im • (γ 3 * γ 2) +
      (Ψ 1).re • (γ 3 * γ 1) + (Ψ 2).re • (γ 0 * γ 3) + (Ψ 2).im • (γ 2 * γ 1 * (γ 0 * γ 3)) +
      (Ψ 3).im • (γ 0 * γ 2) + (Ψ 3).re • (γ 0 * γ 1) := by
  simp [toSTA, spinorElt]

theorem fromSTA_apply (ψ : STA) : fromSTA ψ = (diracRep ψ).mulVec spinUp := rfl

/-- `fromSTA` on the eight basis elements: the standard basis of `ℂ⁴` and its multiples by `i`. -/
theorem fromSTA_spinorElt :
    fromSTA (spinorElt 0) = ![1, 0, 0, 0] ∧ fromSTA (spinorElt 1) = ![Complex.I, 0, 0, 0] ∧
    fromSTA (spinorElt 2) = ![0, Complex.I, 0, 0] ∧ fromSTA (spinorElt 3) = ![0, 1, 0, 0] ∧
    fromSTA (spinorElt 4) = ![0, 0, 1, 0] ∧ fromSTA (spinorElt 5) = ![0, 0, Complex.I, 0] ∧
    fromSTA (spinorElt 6) = ![0, 0, 0, Complex.I] ∧ fromSTA (spinorElt 7) = ![0, 0, 0, 1] := by
  simp only [spinorElt, fromSTA_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext k <;> fin_cases k <;>
    simp [diracRep_γ, γhat, spinUp, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_four]

theorem fromSTA_toSTA (Ψ : Fin 4 → ℂ) : fromSTA (toSTA Ψ) = Ψ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := fromSTA_spinorElt
  simp only [toSTA, LinearMap.add_apply, LinearMap.smulRight_apply, map_add, map_smul,
    h0, h1, h2, h3, h4, h5, h6, h7]
  funext k
  fin_cases k <;> simp [Complex.ext_iff]

theorem toSTA_injective : Function.Injective toSTA :=
  Function.LeftInverse.injective fromSTA_toSTA


theorem spinorElt_mem_even (k : Fin 8) : spinorElt k ∈ even Q := by
  fin_cases k
  · exact one_mem _
  · exact vec_mul_vec_mem_even _ _
  · exact vec_mul_vec_mem_even _ _
  · exact vec_mul_vec_mem_even _ _
  · exact vec_mul_vec_mem_even _ _
  · exact mul_mem (vec_mul_vec_mem_even _ _) (vec_mul_vec_mem_even _ _)
  · exact vec_mul_vec_mem_even _ _
  · exact vec_mul_vec_mem_even _ _

theorem toSTA_mem_even (Ψ : Fin 4 → ℂ) : toSTA Ψ ∈ even Q := by
  simp only [toSTA, LinearMap.add_apply, LinearMap.smulRight_apply]
  repeat' apply add_mem
  all_goals exact Subalgebra.smul_mem _ (spinorElt_mem_even _) _

/-! ## Matrix operations become algebra operations -/

theorem toSTA_γhat0 (Ψ : Fin 4 → ℂ) : toSTA ((γhat 0).mulVec Ψ) = γ 0 * toSTA Ψ * γ 0 := by
  simp only [toSTA_apply]
  simp only [Matrix.mulVec, dotProduct, γhat, Fin.isValue, Matrix.cons_val_zero, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_four, one_mul, Matrix.cons_val_one,
      zero_mul, add_zero, Matrix.cons_val, zero_add, neg_mul, Complex.neg_re, neg_smul,
      Complex.neg_im]
  sta_norm

theorem toSTA_γhat1 (Ψ : Fin 4 → ℂ) : toSTA ((γhat 1).mulVec Ψ) = γ 1 * toSTA Ψ * γ 0 := by
  simp only [toSTA_apply]
  simp only [Matrix.mulVec, dotProduct, γhat, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Fin.sum_univ_four, zero_mul, add_zero, Matrix.cons_val, one_mul, zero_add, neg_mul,
      Complex.neg_re, neg_smul, Complex.neg_im]
  sta_norm
  match_scalars <;> ring

theorem toSTA_γhat2 (Ψ : Fin 4 → ℂ) : toSTA ((γhat 2).mulVec Ψ) = γ 2 * toSTA Ψ * γ 0 := by
  simp only [toSTA_apply]
  simp only [Matrix.mulVec, dotProduct, γhat, Fin.isValue, Matrix.cons_val, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_four, zero_mul,
      Matrix.cons_val_one, add_zero, neg_mul, zero_add, Complex.neg_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, one_mul, zero_sub, neg_neg, Complex.neg_im, Complex.mul_im,
      neg_smul]
  sta_norm
  match_scalars <;> ring

theorem toSTA_γhat3 (Ψ : Fin 4 → ℂ) : toSTA ((γhat 3).mulVec Ψ) = γ 3 * toSTA Ψ * γ 0 := by
  simp only [toSTA_apply]
  simp only [Matrix.mulVec, dotProduct, γhat, Fin.isValue, Matrix.cons_val, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_four, zero_mul,
      Matrix.cons_val_one, add_zero, one_mul, zero_add, neg_mul, Complex.neg_im, neg_smul,
      Complex.neg_re]
  sta_norm
  match_scalars <;> ring

/-- `γ̂_μ Ψ ↔ γ_μ ψ γ₀`. -/
theorem toSTA_γhat (μ : Fin 4) (Ψ : Fin 4 → ℂ) :
    toSTA ((γhat μ).mulVec Ψ) = γ μ * toSTA Ψ * γ 0 := by
  fin_cases μ
  exacts [toSTA_γhat0 Ψ, toSTA_γhat1 Ψ, toSTA_γhat2 Ψ, toSTA_γhat3 Ψ]

/-- `iΨ ↔ ψ iσ₃`. -/
theorem toSTA_I (Ψ : Fin 4 → ℂ) : toSTA (Complex.I • Ψ) = toSTA Ψ * B := by
  simp only [toSTA_apply, B]
  simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, zero_sub, neg_smul, Complex.mul_im, zero_add]
  sta_norm
  match_scalars <;> ring

/-! ## `toSTA` is onto the even subalgebra -/

theorem toSTA_fromSTA_spinorElt (k : Fin 8) : toSTA (fromSTA (spinorElt k)) = spinorElt k := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := fromSTA_spinorElt
  fin_cases k
  · rw [show (⟨0, _⟩ : Fin 8) = 0 from rfl, h0, toSTA_apply]; simp [spinorElt]
  · rw [show (⟨1, _⟩ : Fin 8) = 1 from rfl, h1, toSTA_apply]; simp [spinorElt]
  · rw [show (⟨2, _⟩ : Fin 8) = 2 from rfl, h2, toSTA_apply]; simp [spinorElt]
  · rw [show (⟨3, _⟩ : Fin 8) = 3 from rfl, h3, toSTA_apply]; simp [spinorElt]
  · rw [show (⟨4, _⟩ : Fin 8) = 4 from rfl, h4, toSTA_apply]; simp [spinorElt]
  · rw [show (⟨5, _⟩ : Fin 8) = 5 from rfl, h5, toSTA_apply]; simp [spinorElt]
  · rw [show (⟨6, _⟩ : Fin 8) = 6 from rfl, h6, toSTA_apply]; simp [spinorElt]
  · rw [show (⟨7, _⟩ : Fin 8) = 7 from rfl, h7, toSTA_apply]; simp [spinorElt]

/-- The span of the eight spinor basis elements. -/
abbrev Spinors : Submodule ℝ STA := Submodule.span ℝ (Set.range spinorElt)

theorem toSTA_fromSTA_of_mem_span {y : STA} (hy : y ∈ Spinors) : toSTA (fromSTA y) = y := by
  induction hy using Submodule.span_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact toSTA_fromSTA_spinorElt k
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, map_smul, hx]

theorem spinors_le_even : Spinors ≤ Subalgebra.toSubmodule (even Q) :=
  Submodule.span_le.mpr (Set.range_subset_iff.mpr spinorElt_mem_even)

theorem mono_odd_mem (i : Fin 16) (hi : i ∈ ({1, 2, 3, 4, 11, 12, 13, 14} : Finset (Fin 16))) :
    mono i ∈ evenOdd Q 1 := by
  have h3 : ∀ a b c : Fin 4, γ a * (γ b * γ c) ∈ evenOdd Q 1 := fun a b c => by
    have := SetLike.mul_mem_graded (ι_mem_evenOdd_one Q (basis a))
      (SetLike.mul_mem_graded (ι_mem_evenOdd_one Q (basis b)) (ι_mem_evenOdd_one Q (basis c)))
    rwa [show (1 : ZMod 2) + (1 + 1) = 1 by decide] at this
  fin_cases i <;> simp at hi <;> first | exact ι_mem_evenOdd_one Q _ | exact h3 _ _ _

/-- Every even element is a real combination of the eight spinor basis elements. -/
theorem mem_spinors_of_mem_even {y : STA} (hy : y ∈ even Q) : y ∈ Spinors := by
  have hy' : y ∈ V := V_eq_top ▸ Submodule.mem_top
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy'
  set ev : STA := c 0 • mono 0 + c 5 • mono 5 + c 6 • mono 6 + c 7 • mono 7 + c 8 • mono 8 +
    c 9 • mono 9 + c 10 • mono 10 + c 15 • mono 15 with hev
  set od : STA := c 1 • mono 1 + c 2 • mono 2 + c 3 • mono 3 + c 4 • mono 4 + c 11 • mono 11 +
    c 12 • mono 12 + c 13 • mono 13 + c 14 • mono 14 with hod
  have hsum : ∀ x : STA, x = ev + od → x ∈ even Q → x ∈ Spinors := by
    intro x hx hxe
    have hev_sp : ev ∈ Spinors := by
      have m : ∀ k, spinorElt k ∈ Spinors := fun k => Submodule.subset_span ⟨k, rfl⟩
      have e5 : mono 5 = spinorElt 7 := rfl
      have e6 : mono 6 = spinorElt 6 := rfl
      have e7 : mono 7 = spinorElt 4 := rfl
      have e8 : mono 8 = -spinorElt 1 := by
        simp only [mono, spinorElt]
        simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero]
        sta_norm
      have e9 : mono 9 = -spinorElt 3 := by
        simp only [mono, spinorElt]
        simp only [Fin.isValue, Matrix.cons_val]
        sta_norm
      have e10 : mono 10 = -spinorElt 2 := by
        simp only [mono, spinorElt]
        simp only [Fin.isValue, Matrix.cons_val]
        sta_norm
      have e15 : mono 15 = -spinorElt 5 := by
        simp only [mono, spinorElt]
        simp only [Fin.isValue, Matrix.cons_val]
        sta_norm
      have e0 : mono 0 = spinorElt 0 := rfl
      rw [hev, e0, e5, e6, e7, e8, e9, e10, e15]
      repeat' apply add_mem
      all_goals first
        | exact Submodule.smul_mem _ _ (m _)
        | exact Submodule.smul_mem _ _ (neg_mem (m _))
    have hev_even : ev ∈ even Q := spinors_le_even hev_sp
    have hod_odd : od ∈ evenOdd Q 1 := by
      rw [hod]
      repeat' apply add_mem
      all_goals exact Submodule.smul_mem _ _ (mono_odd_mem _ (by decide))
    have hod_even : od ∈ evenOdd Q 0 := by
      rw [← even_toSubmodule]
      have : od = x - ev := by rw [hx]; abel
      rw [this]
      exact sub_mem hxe hev_even
    have hod0 : od = 0 :=
      Submodule.disjoint_def.mp (evenOdd_isCompl Q).disjoint _ hod_even hod_odd
    rw [hx, hod0, add_zero]
    exact hev_sp
  apply hsum _ _ hy
  rw [hev, hod]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc]
  abel

/-- `toSTA` is onto the even subalgebra, with inverse `fromSTA`. -/
theorem toSTA_fromSTA {y : STA} (hy : y ∈ even Q) : toSTA (fromSTA y) = y :=
  toSTA_fromSTA_of_mem_span (mem_spinors_of_mem_even hy)

/-- Column spinors and even multivectors are the same real vector space. -/
def spinorEquiv : (Fin 4 → ℂ) ≃ₗ[ℝ] even Q where
  toFun Ψ := ⟨toSTA Ψ, toSTA_mem_even Ψ⟩
  map_add' a b := Subtype.ext (map_add toSTA a b)
  map_smul' r a := Subtype.ext (map_smul toSTA r a)
  invFun y := fromSTA y
  left_inv Ψ := fromSTA_toSTA Ψ
  right_inv y := Subtype.ext (toSTA_fromSTA y.property)

/-! ## Derivatives -/

/-- In a finite-dimensional space, a derivative seen by every linear functional is a derivative. -/
theorem hasDerivAt_of_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ℝ → E} {d : E} {t : ℝ}
    (h : ∀ ℓ : Module.Dual ℝ E, HasDerivAt (fun s => ℓ (f s)) (ℓ d) t) : HasDerivAt f d t := by
  have key : HasDerivAt (fun s => ∑ i, (Module.finBasis ℝ E).coord i (f s) • Module.finBasis ℝ E i)
      (∑ i, (Module.finBasis ℝ E).coord i d • Module.finBasis ℝ E i) t :=
    HasDerivAt.fun_sum fun i _ => (h _).smul_const _
  simpa only [Module.Basis.coord_apply, Module.Basis.sum_repr] using key

theorem hasPartial_toSTA {Ψ : Spacetime → (Fin 4 → ℂ)} {μ : Fin 4} {x : Spacetime} {d : Fin 4 → ℂ}
    (h : HasDerivAt (fun t : ℝ => Ψ (x + t • basis μ)) d 0) :
    HasPartial (fun y => toSTA (Ψ y)) μ x (toSTA d) := fun φ =>
  (LinearMap.toContinuousLinearMap (φ ∘ₗ toSTA)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h

theorem hasDerivAt_of_hasPartial {Ψ : Spacetime → (Fin 4 → ℂ)} {μ : Fin 4} {x : Spacetime}
    {D : STA} (h : HasPartial (fun y => toSTA (Ψ y)) μ x D) :
    HasDerivAt (fun t : ℝ => Ψ (x + t • basis μ)) (fromSTA D) 0 :=
  hasDerivAt_of_dual fun ℓ => by
    simpa only [LinearMap.comp_apply, fromSTA_toSTA] using h (ℓ ∘ₗ fromSTA)

/-! ## The two equations -/

/-- The reciprocal matrices `γ̂^μ = η_μμ γ̂_μ`. -/
def γhatUp (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ := η μ • γhat μ

/-- The free matrix Dirac equation `iħ γ̂^μ ∂_μ Ψ = m Ψ` for a column spinor field `Ψ`. -/
def DiracMatrix (m ħ : ℝ) (Ψ : Spacetime → (Fin 4 → ℂ)) : Prop :=
  ∀ x, ∃ D : Fin 4 → (Fin 4 → ℂ), (∀ μ, HasDerivAt (fun t : ℝ => Ψ (x + t • basis μ)) (D μ) 0) ∧
    Complex.I • ħ • ∑ μ, (γhatUp μ).mulVec (D μ) = m • Ψ x

/-- The matrix operator `iħ γ̂^μ ∂_μ` becomes `ħ ∇ψ iσ₃ γ₀`. -/
theorem toSTA_diracOp (ħ : ℝ) (D : Fin 4 → (Fin 4 → ℂ)) :
    toSTA (Complex.I • ħ • ∑ μ, (γhatUp μ).mulVec (D μ)) =
      ħ • ((∑ μ, γup μ * toSTA (D μ)) * B) * γ 0 := by
  rw [toSTA_I, map_smul, map_sum]
  simp only [γhatUp, Matrix.smul_mulVec, map_smul, toSTA_γhat, γup, Finset.sum_mul, smul_mul_assoc,
    mul_assoc, B_comm_γ0]

/-- **The matrix Dirac equation is the Dirac–Hestenes equation**: `Ψ` solves
`iħ γ̂^μ ∂_μ Ψ = m Ψ` exactly when `ψ = toSTA ∘ Ψ` solves `∇ψ iσ₃ ħ = m ψ γ₀`. -/
theorem diracMatrix_iff (m ħ : ℝ) (Ψ : Spacetime → (Fin 4 → ℂ)) :
    DiracMatrix m ħ Ψ ↔ DiracHestenes m ħ (fun x => toSTA (Ψ x)) := by
  constructor
  · intro h
    refine ⟨fun x => toSTA_mem_even _, fun x => ?_⟩
    obtain ⟨D, hD, heq⟩ := h x
    refine ⟨fun μ => toSTA (D μ), fun μ => hasPartial_toSTA (hD μ), ?_⟩
    have := congrArg (· * γ 0) (congrArg toSTA heq)
    simp only [toSTA_diracOp, map_smul, smul_mul_assoc, mul_assoc, γ0_mul_γ0, mul_one] at this
    simpa only [smul_mul_assoc] using this
  · rintro ⟨-, h⟩ x
    obtain ⟨D, hD, heq⟩ := h x
    refine ⟨fun μ => fromSTA (D μ), fun μ => hasDerivAt_of_hasPartial (hD μ), ?_⟩
    have hD' : ∀ μ, toSTA (fromSTA (D μ)) = D μ := fun μ =>
      (hasPartial_toSTA (hasDerivAt_of_hasPartial (hD μ))).unique (hD μ)
    apply toSTA_injective
    rw [toSTA_diracOp, map_smul]
    simp only [hD', heq, smul_mul_assoc, mul_assoc, γ0_mul_γ0, mul_one]

/-- Conversely, every spinor field `ψ` (even-valued) solves the Dirac–Hestenes equation exactly
when its column spinor `fromSTA ∘ ψ` solves the matrix equation. -/
theorem diracHestenes_iff_matrix (m ħ : ℝ) {ψ : Spacetime → STA} (hψ : ∀ x, ψ x ∈ even Q) :
    DiracHestenes m ħ ψ ↔ DiracMatrix m ħ (fun x => fromSTA (ψ x)) := by
  rw [diracMatrix_iff]
  simp only [toSTA_fromSTA (hψ _)]

/-! ## The equation is not vacuous -/

/-- The rest-frame plane wave is the column spinor `(e^{−imx⁰/ħ}, 0, 0, 0)`. -/
theorem fromSTA_restWave (m ħ : ℝ) (x : Spacetime) :
    fromSTA (planeWave 1 (m • basis 0) ħ x) =
      ![Complex.exp (-(m * x 0 / ħ : ℝ) * Complex.I), 0, 0, 0] := by
  obtain ⟨h0, h1, -⟩ := fromSTA_spinorElt
  have hB : fromSTA B = ![Complex.I, 0, 0, 0] := h1
  have h1' : fromSTA 1 = ![1, 0, 0, 0] := h0
  have hθ : 2 * mdot (m • basis 0) x / ħ / 2 = m * x 0 / ħ := by simp [mdot, basis]; ring
  have hexp : Complex.exp (-(m * x 0 / ħ : ℝ) * Complex.I) =
      (Real.cos (m * x 0 / ħ) : ℂ) - Real.sin (m * x 0 / ħ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  simp only [planeWave, one_mul, rotor, hθ, map_sub, map_smul, hB, h1', hexp]
  funext k
  fin_cases k <;> simp

/-- The rest spinor `(e^{−imx⁰/ħ}, 0, 0, 0)` solves the matrix Dirac equation. -/
theorem matrix_restSolution {m ħ : ℝ} (hħ : ħ ≠ 0) :
    DiracMatrix m ħ (fun x => fromSTA (planeWave 1 (m • basis 0) ħ x)) :=
  (diracHestenes_iff_matrix m ħ (restFrame_solution hħ).1).mp (restFrame_solution hħ)

/-- The rest spinor with the wrong energy `2m` fails the matrix Dirac equation. -/
theorem matrix_wrongEnergy {m ħ : ℝ} (hm : 0 < m) (hħ : ħ ≠ 0) :
    ¬ DiracMatrix m ħ (fun x => fromSTA (planeWave 1 ((2 * m) • basis 0) ħ x)) := by
  rw [← diracHestenes_iff_matrix m ħ fun x =>
    show planeWave 1 _ ħ x ∈ even Q from mul_mem (one_mem _) (rotor_mem_even _)]
  exact wrongEnergy_not_solution hm hħ

end Zitter
