/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertInput

/-!
# Checking the final angle and its radial branch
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


def atInt : Pol → ℤ → ℤ
  | [], _ => 0
  | a :: p, t => a + t * atInt p t

theorem val_int (p : Pol) (t : ℤ) : (atInt p t : ℝ) = val p t := by
  induction p with
  | nil => simp [atInt,val]
  | cons a p ih => rw [atInt,Int.cast_add,Int.cast_mul,ih,val]

def endCheck (s L a X : ℤ) (p q : Pol) : Bool :=
  let h := atInt p X
  let v := s * (L * X * atInt q X - a * h)
  decide (0 ≤ v * h)

theorem atan_signed (i : 0 ≤ σ * (x - y)) : 0 ≤ σ * (arctan x - arctan y) := by
  rcases mul_nonneg_iff.mp i with l|l
  · exact mul_nonneg l.1 (sub_nonneg.mpr (arctan_mono (sub_nonneg.mp l.2)))
  exact mul_nonneg_of_nonpos_of_nonpos l.1
    (sub_nonpos.mpr (arctan_mono (sub_nonpos.mp l.2)))

theorem end_sign {s L t j : ℤ} {p q : Pol} (h : endCheck s L t j p q)
    (c : val p j ≠ 0) (r : H j = arctan (z * val q j / val p j) + n * π)
    (l : (L : ℝ) = w * (z * d)) (y : (t : ℝ) = w * a)
    (b : 0 < w) (hd : 0 < d) (i : 0 < (j : ℝ)) :
    0 ≤ (s : ℝ) * (H j - rail a n (d * j)) := by
  simp only [endCheck,decide_eq_true_eq] at h
  have u : 0 ≤ (s : ℝ) * (L * (j : ℝ) * (atInt q j : ℝ) - t * (atInt p j : ℝ)) *
      (atInt p j : ℝ) := by exact_mod_cast h
  rw [l,y,val_int,val_int] at u
  rw [r,rail,add_sub_add_right_eq_sub]
  apply atan_signed
  apply nonneg_of_mul_nonneg_right _ (mul_pos (mul_pos (mul_pos b hd) i) (sq_pos_of_ne_zero c))
  have j₁ : (s : ℝ) * (z * val q j / val p j - a / (d * j)) *
      (w * d * (j : ℝ) * val p j ^ 2) =
      (s : ℝ) * (w * (z * d) * (j : ℝ) * val q j - w * a * val p j) * val p j := by
    field_simp
  rwa [mul_comm,j₁]

end Cert

end Zitter.BoundElectron.Parity
