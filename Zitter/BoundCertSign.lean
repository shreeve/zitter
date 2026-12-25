/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertPolynomial

/-!
# Strict sign certificates on the full positive real axis
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

variable {σ δ w X : ℝ} {n m l : ℕ}

namespace Cert


def nonnegativeCoeffs (p : Pol) := p.all (fun x => decide (0 ≤ x))

def first : Pol → ℤ
  | [] => 0
  | a :: _ => a

def positive (p : Pol) := decide (0 < first p) && nonnegativeCoeffs p

theorem first_val (p : Pol) : val p 0 = first p := by
  cases p <;> simp [val,first]

theorem nonnegative (p : Pol) (g : nonnegativeCoeffs p) (i : 0 ≤ x) : 0 ≤ val p x := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    simp only [nonnegativeCoeffs,List.all_cons,Bool.and_eq_true] at g
    rw [val]
    have h : 0 ≤ a := of_decide_eq_true g.1
    exact add_nonneg (by exact_mod_cast h) (mul_nonneg i (ih g.2))

theorem strict (p : Pol) (g : positive p) (i : 0 ≤ x) : 0 < val p x := by
  cases p with
  | nil => simp [positive,first] at g
  | cons a p =>
    simp only [positive,nonnegativeCoeffs,first,List.all_cons,Bool.and_eq_true] at g
    rw [val]
    exact add_pos_of_pos_of_nonneg (Int.cast_pos.mpr (of_decide_eq_true g.1))
      (mul_nonneg i (nonnegative p g.2.2 i))

theorem val_append (p : Pol) (a : ℤ) (x : ℝ) :
    val (p ++ [a]) x = val p x + x ^ p.length * a := by
  induction p with
  | nil => simp [val]
  | cons b p ih =>
    rw [List.cons_append,val,ih,List.length_cons,pow_succ,val]
    ring

theorem val_reverse (p : Pol) (i : 0 < x) :
    x * val p.reverse x = x ^ p.length * val p (1 / x) := by
  induction p with
  | nil => simp [val]
  | cons a p ih =>
    rw [List.reverse_cons,val_append,List.length_reverse,List.length_cons,pow_succ,
      mul_add,ih,val]
    field_simp
    ring

def low (p : Pol) := decide (0 < first p) && positive (translate p.reverse)

theorem low_sign (p : Pol) (c : low p) (i : x ∈ Icc (0 : ℝ) 1) : 0 < val p x := by
  simp only [low,Bool.and_eq_true,decide_eq_true_eq] at c
  rcases i.1.eq_or_lt with e|e
  · rw [← e,first_val]
    exact Int.cast_pos.mpr c.1
  have u : 1 ≤ 1 / x := (le_div_iff₀ e).mpr (by simpa using i.2)
  have j := strict _ c.2 (sub_nonneg.mpr u)
  rw [val_translate,sub_add_cancel] at j
  have t := div_pos one_pos e
  have b := mul_pos t j
  rw [val_reverse p t,one_div_one_div] at b
  exact pos_of_mul_pos_right b (pow_nonneg t.le _)

end Cert

end Zitter.BoundElectron.Parity
