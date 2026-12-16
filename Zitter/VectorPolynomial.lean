/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.VectorMoment

/-!
# Exact integration of small rational polynomials

Coefficients are stored from constant to highest degree. This file proves the
evaluation and integration rules used in the certificate for the vector moment.
All rational comparisons are reduced by the kernel.
-/

noncomputable section
namespace Zitter.VectorMoment.Poly
open Set MeasureTheory

abbrev Coeff := List ℚ

def value : Coeff → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => (a : ℝ) + x * value p x

def plus : Coeff → Coeff → Coeff
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: plus p q

def times : Coeff → Coeff → Coeff
  | [], _ => []
  | a :: p, q => plus (q.map (a * ·)) (0 :: times p q)

def area : Coeff → ℕ → ℚ
  | [], _ => 0
  | a :: p, j => a / (j+1 : ℚ) + area p (j+1)

theorem value_plus (p q : Coeff) (x : ℝ) :
    value (plus p q) x = value p x + value q x := by
  induction p generalizing q with
  | nil => simp [value, plus]
  | cons a p ih =>
    cases q with
    | nil => simp [value, plus]
    | cons b q =>
      rw [plus, value, ih, value, value, Rat.cast_add]
      ring

theorem value_map (p : Coeff) (a : ℚ) (x : ℝ) :
    value (p.map (a * ·)) x = (a:ℝ) * value p x := by
  induction p with
  | nil => simp [value]
  | cons b p ih =>
    rw [List.map_cons, value, ih, value, Rat.cast_mul]
    ring

theorem value_times (p q : Coeff) (x : ℝ) :
    value (times p q) x = value p x * value q x := by
  induction p with
  | nil => simp [value, times]
  | cons a p ih =>
    rw [times, value_plus, value_map, value, ih, value, Rat.cast_zero]
    ring

@[fun_prop] theorem value_cont (p : Coeff) : Continuous (value p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.mul ih)

private theorem value_int (p : Coeff) (j : ℕ) :
    (∫ x : ℝ in 0..1, x^j * value p x) = (area p j : ℝ) := by
  induction p generalizing j with
  | nil => simp [value, area]
  | cons a p ih =>
    have e (x : ℝ) : x^j * value (a :: p) x = x^j * (a:ℝ) + x^(j+1) * value p x := by
      rw [value, pow_succ]
      ring
    simp_rw [e]
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun x : ℝ => x^j * (a:ℝ))).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun x : ℝ => x^(j+1) * value p x)).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, integral_pow, ih, area, Rat.cast_add, Rat.cast_div,
      Rat.cast_add, Rat.cast_natCast, Rat.cast_one, one_pow, zero_pow (Nat.succ_ne_zero _)]
    ring

theorem value_integral (p : Coeff) :
    (∫ x : ℝ in Ioo 0 1, value p x) = (area p 0 : ℝ) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  simpa only [pow_zero, one_mul] using value_int p 0

theorem value_integrable (p : Coeff) : IntegrableOn (value p) (Ioo 0 1) :=
  ((value_cont p).integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self

end Zitter.VectorMoment.Poly
