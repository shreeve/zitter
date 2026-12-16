/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LaunchSpectrum
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Counting the fibres cut out by a homogeneous form

The point at infinity costs one degree when it is a root.
The reversed polynomial also gives a regular local chart
around this fibre. Both facts are needed to count returns of
a track crossing the third axis.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

open Polynomial
variable {k n : ℕ} {p p' : Polynomial ℂ} {x y : Spacetime} {z ε : ℂ}
variable {γ δ : ℝ → Spacetime} {m r s u t T : ℝ}

theorem hopfForm_axis (h : hopfU x = 0) (k : ℕ) (p : Polynomial ℂ) :
    hopfForm k p x = p.coeff k * hopfV x ^ k := by
  rw [hopfForm,Finset.sum_range_succ]
  have z (i) (hi : i ∈ Finset.range k) :
      p.coeff i * hopfU x ^ (k-i) * hopfV x ^ i = 0 := by
    rw [h,zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)).ne',mul_zero,zero_mul]
  rw [Finset.sum_eq_zero z,zero_add,tsub_self,pow_zero,mul_one]

theorem hopfForm_reflect (hp : p.natDegree ≤ k) (h : hopfV x ≠ 0) :
    hopfForm k p x = hopfV x ^ k * (reflect k p).eval (hopfU x / hopfV x) := by
  have d : (reflect k p).natDegree ≤ k := natDegree_reflect_le.trans (max_le le_rfl hp)
  rw [hopfForm,← Finset.sum_range_reflect,eval_eq_sum_range' (Nat.lt_succ_of_le d),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have y : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [Nat.add_sub_cancel,tsub_tsub_cancel_of_le y,coeff_reflect,revAt_le y,
    div_pow,← mul_div_assoc,← mul_div_assoc,eq_div_iff (pow_ne_zero _ h)]
  rw [show hopfV x ^ k = hopfV x ^ (k-i) * hopfV x ^ i by rw [← pow_add,Nat.sub_add_cancel y]]
  ring

theorem hopfForm_sub (k : ℕ) (p p' : Polynomial ℂ) (x : Spacetime) :
    hopfForm k (p-p') x = hopfForm k p x - hopfForm k p' x := by
  simp only [hopfForm,coeff_sub,sub_mul,Finset.sum_sub_distrib]

theorem hopfForm_labels (hp : p.natDegree ≤ k) (hn : p ≠ 0) :
    ∃ S : Finset (Option ℂ), S.card ≤ k ∧
      ∀ x, hopfForm k p x = 0 → hopfLabel x ∈ S := by
  classical
  let S := p.roots.toFinset.image (@some ℂ)
  have count : S.card ≤ p.natDegree :=
    Finset.card_image_le.trans (p.roots.toFinset_card_le.trans (card_roots' p))
  have finite (x : Spacetime) (h : hopfForm k p x = 0) (u : hopfU x ≠ 0) :
      hopfLabel x ∈ S := by
    rw [hopfForm_apply hp u] at h
    have e := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ u)
    rw [hopfLabel,ite_eq_right u]
    exact Finset.mem_image.mpr ⟨_,Multiset.mem_toFinset.mpr ((mem_roots hn).mpr e),rfl⟩
  rcases hp.eq_or_lt with j|j
  · refine ⟨S,count.trans j.le,fun x h => finite x h ?_⟩
    intro u
    rw [hopfForm_axis u,← j] at h
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hn) (pow_ne_zero _ (hopf_axis_ne u)) h
  refine ⟨insert none S,(Finset.card_insert_le _ _).trans (by omega),fun x h => ?_⟩
  by_cases u : hopfU x = 0
  · simp [hopfLabel,u]
  exact Finset.mem_insert_of_mem (finite x h u)

end Zitter.SelfField
