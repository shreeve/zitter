/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Mathlib

/-!
# A test of three generations from one affine momentum lattice

Append a common bulk mass as a fixed coordinate and read mass as
a norm. Count momentum vectors, including coincident masses, with
one family per allowed momentum. A common linear charge constraint
still admits reflection and integer steps between allowed points.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Reflection through the lightest point puts another allowed mode
within two electron masses of the muon. The lower ordering hypothesis
only concerns the third and higher modes. -/
theorem family_reflection {S : Set V} {p q : V} {t : ℝ} (hne : p ≠ q)
    (hr : (2 : ℝ) • p - q ∈ S)
    (ht : ∀ x ∈ S, x ≠ p → x ≠ q → t ≤ ‖x‖) :
    t ≤ ‖q‖ + 2 * ‖p‖ := by
  have e1 : (2 : ℝ) • p - q ≠ p := by
    intro he
    apply hne
    rw [two_smul, sub_eq_iff_eq_add] at he
    exact add_left_cancel he
  have e2 : (2 : ℝ) • p - q ≠ q := by
    intro he
    have he' : (2 : ℝ) • (p - q) = 0 := by
      rw [smul_sub, two_smul ℝ q, ← sub_sub, he, sub_self]
    exact hne (sub_eq_zero.mp ((smul_eq_zero.mp he').resolve_left (by norm_num)))
  have h := (ht _ hr e1 e2).trans (norm_sub_le _ _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  rwa [add_comm ‖q‖]

/-- Sharpness for the shifted integer line with first masses 1, R
and R+2. The last assertion excludes labeling a heavier mode third. -/
theorem reflection_sharp {R : ℝ} (hr : 1 ≤ R) :
    let f (i : ℤ) := -1 + (i : ℝ) * (R + 1)
    ‖f 0‖ = 1 ∧ ‖f 1‖ = R ∧ ‖f (-1)‖ = R + 2 ∧
      (∀ i, i ≠ 0 → i ≠ 1 → R + 2 ≤ ‖f i‖) ∧
      ¬ (∀ i, i ≠ 0 → i ≠ 1 → R + 3 ≤ ‖f i‖) := by
  intro f
  have h : ‖f (-1)‖ = R + 2 := by
    simp only [f, Real.norm_eq_abs, Int.cast_neg, Int.cast_one]
    rw [abs_of_nonpos (by linarith)]
    ring
  refine ⟨by simp [f], ?_, h, ?_, fun he => ?_⟩
  · simp [f, abs_of_pos (show 0 < R by linarith)]
  · intro i hi hi'
    rw [Real.norm_eq_abs]
    unfold f
    rcases show i ≤ -1 ∨ 2 ≤ i by omega with h1 | h2
    · have h1' : (i : ℝ) ≤ -1 := by exact_mod_cast h1
      exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right h1' (show 0 ≤ R + 1 by linarith)])
        (neg_le_abs _)
    · have h2' : 2 ≤ (i : ℝ) := by exact_mod_cast h2
      exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right h2' (show 0 ≤ R + 1 by linarith)])
        (le_abs_self _)
  · linarith [he (-1) (by decide) (by decide)]

/-- On an unfiltered affine line, thirty-three distinct momentum
vectors lie below the measured tau when the stated separation holds.
The map includes the electron and muon at indices 16 and 17. -/
theorem family_crowding {S : Set V} {p q : V} {t : ℝ} (hne : p ≠ q)
    (hs : ∀ i : ℤ, p + (i : ℝ) • (q - p) ∈ S)
    (ht : 17 * ‖p‖ + 16 * ‖q‖ < t) :
    ∃ f : Fin 33 → V, Function.Injective f ∧ f 16 = p ∧ f 17 = q ∧
      ∀ i, f i ∈ S ∧ ‖f i‖ < t := by
  let f (i : Fin 33) := p + ((i.val : ℝ) - 16) • (q - p)
  refine ⟨f, ?_, by norm_num [f], by norm_num [f], ?_⟩
  · intro i j h
    unfold f at h
    have e := add_left_cancel h
    have he : ((i.val : ℝ) - 16 - ((j.val : ℝ) - 16)) • (q - p) = 0 := by
      rw [sub_smul, e, sub_self]
    have he' := (smul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hne.symm)
    apply Fin.ext
    exact_mod_cast (show (i.val : ℝ) = j.val by linarith)
  · intro i
    constructor
    · simpa [f] using hs ((i.val : ℤ) - 16)
    have hi : |(i.val : ℝ) - 16| ≤ 16 := by
      rw [abs_le]
      have h0 : (i.val : ℝ) ≤ 32 := by exact_mod_cast (show i.val ≤ 32 by omega)
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_smul, Real.norm_eq_abs]
    linarith only [ht, mul_le_mul_of_nonneg_right hi (norm_nonneg (q - p)), norm_sub_le q p]

end Zitter.MassScale
