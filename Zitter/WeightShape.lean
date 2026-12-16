/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TopWinding

/-!
# Bounds on interior charge weights

The ratios of adjacent weights increase strictly, even after
multiplication by binomial coefficients. The latter sequence
bounds each interior weight by less than half of the larger end.
This stronger inequality rules out matches using two interior
exponents against the maximal winding.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {k i j a b : ℕ} {z : ℂ}

private theorem interior_lt {f : ℕ → ℝ} (ha : a < i) (hb : i < b)
    (step : ∀ l, l + 2 ≤ b → f l ≤ f (l + 1) → f (l + 2) ≤ f (l + 1) → False) :
    f i < max (f a) (f b) := by
  by_contra! h
  let s := Finset.Icc (a+1) (b-1)
  have hi : i ∈ s := Finset.mem_Icc.mpr ⟨ha,by omega⟩
  obtain ⟨j,hj,m⟩ := Finset.exists_max_image s f ⟨i,hi⟩
  obtain ⟨u,v⟩ := Finset.mem_Icc.mp hj
  have w (n : ℕ) (p : a ≤ n) (q : n ≤ b) : f n ≤ f j := by
    by_cases r : n = a
    · rw [r]
      exact (le_max_left _ _).trans (h.trans (m i hi))
    by_cases l : n = b
    · rw [l]
      exact (le_max_right _ _).trans (h.trans (m i hi))
    exact m _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  exact step (j-1) (by omega)
    (by rw [Nat.sub_add_cancel (by omega)];exact w _ (by omega) (by omega))
    (by rw [Nat.sub_add_cancel (by omega)];exact w _ (by omega) (by omega))

theorem ringWeight_step (hi : i < k) (hz : z ≠ 0) :
    (2*((k:ℝ)-i)-1) * ‖z‖^2 * ringWeight k (i+1) z = 2 * (i+1:ℝ) * ringWeight k i z := by
  have e := monomialWeight_balance (k-(i+1)) i
  rw [show k-(i+1)+1 = k-i by omega,Nat.cast_sub hi,Nat.cast_succ] at e
  rw [ringWeight,ite_eq_left (show i+1 ≤ k from hi),ringWeight,ite_eq_left hi.le,
    pow_succ (‖z‖^2) i]
  have p := norm_ne_zero_iff.mpr hz
  field_simp
  linear_combination e

private theorem weighted_step (hi : i < k) (hz : z ≠ 0) :
    let B := fun j => (k.choose j : ℝ) * ringWeight k j z
    (2*((k:ℝ)-i)-1) * ‖z‖^2 * B (i+1) = 2 * ((k:ℝ)-i) * B i := by
  intro B
  have e : (k.choose (i+1) : ℝ) * (i+1:ℝ) = k.choose i * ((k:ℝ)-i) := by
    rw [← Nat.cast_sub hi.le]
    exact_mod_cast Nat.choose_succ_right_eq k i
  unfold B
  linear_combination (k.choose (i+1) : ℝ) * ringWeight_step hi hz +
    2 * ringWeight k i z * e

theorem ringWeight_interior (ha : a < i) (hb : i < b) (hk : b ≤ k) (hz : z ≠ 0) :
    ringWeight k i z < max (ringWeight k a z) (ringWeight k b z) := by
  apply interior_lt ha hb
  intro l h u v
  have b := h.trans hk
  have d : (l:ℝ) + 2 ≤ k := by exact_mod_cast b
  have z₂ := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)
  have p := ringWeight_pos (show l + 1 ≤ k by omega) hz
  have t := ringWeight_step (show l < k by omega) hz
  have s := ringWeight_step (show l + 1 < k by omega) hz
  rw [Nat.cast_add,Nat.cast_one] at s
  have a : (2*((k:ℝ)-l)-1) * ‖z‖^2 ≤ 2*(l + 1:ℝ) :=
    (mul_le_mul_iff_left₀ p).mp (t.trans_le (mul_le_mul_of_nonneg_left u (by positivity)))
  have c : 2*((l:ℝ)+1+1) ≤ (2*((k:ℝ)-(l + 1:ℝ))-1)*‖z‖^2 :=
    (mul_le_mul_iff_left₀ p).mp (s.symm.trans_le (mul_le_mul_of_nonneg_left v
      (mul_nonneg (by linarith) z₂.le)))
  linarith

private theorem weighted_no_peak (hz : z ≠ 0) (l : ℕ) (h : l + 2 ≤ k) :
    let B := fun j => (k.choose j : ℝ) * ringWeight k j z
    B l ≤ B (l+1) → B (l+2) ≤ B (l+1) → False := by
  intro B u v
  have d : (l:ℝ) + 2 ≤ k := by exact_mod_cast h
  have z₂ := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)
  have p : 0 < B (l+1) := mul_pos (by exact_mod_cast Nat.choose_pos (by omega : l+1 ≤ k))
    (ringWeight_pos (by omega) hz)
  have t := weighted_step (show l < k by omega) hz
  have s := weighted_step (show l+1 < k by omega) hz
  dsimp only at s t
  rw [Nat.cast_add,Nat.cast_one] at s
  let r := (k:ℝ) - l
  have h₂ : 2 ≤ r := by unfold r;linarith
  have a : (2*r-1) * ‖z‖^2 ≤ 2*r := (mul_le_mul_iff_left₀ p).mp
    (t.trans_le (mul_le_mul_of_nonneg_left u (by linarith)))
  have c : 2*(r-1) ≤ (2*(r-1)-1)*‖z‖^2 := by
    rw [show r-1 = (k:ℝ) - (l+1:ℝ) by unfold r;ring]
    exact (mul_le_mul_iff_left₀ p).mp (s.symm.trans_le (mul_le_mul_of_nonneg_left v
      (mul_nonneg (by linarith) z₂.le)))
  linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ 2*(r-1)-1 by linarith),
    mul_le_mul_of_nonneg_left c (show 0 ≤ 2*r-1 by linarith)]

/-- Every interior weight costs less than half the larger end weight. -/
theorem ringWeight_half (hi : 0 < i) (hk : i < k) (hz : z ≠ 0) :
    2 * ringWeight k i z < max (ringWeight k 0 z) (ringWeight k k z) := by
  let B := fun j => (k.choose j : ℝ) * ringWeight k j z
  have d := interior_lt (f:=B) hi hk (weighted_no_peak hz)
  have b : (2:ℝ) ≤ k.choose i := by
    have a := Nat.choose_pos (show i-1 ≤ k-1 by omega)
    have c := Nat.choose_pos (show i ≤ k-1 by omega)
    have e : k.choose i = (k-1).choose (i-1) + (k-1).choose i := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using Nat.choose_succ_left (k-1) i hi
    exact_mod_cast (show 2 ≤ k.choose i by omega)
  simp only [B,Nat.choose_zero_right,Nat.choose_self,Nat.cast_one,one_mul] at d
  exact (mul_le_mul_of_nonneg_right b (ringWeight_pos hk.le hz).le).trans_lt d

end Zitter.SelfField
