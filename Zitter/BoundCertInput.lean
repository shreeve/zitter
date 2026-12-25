/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertResidual

/-!
# The initial sector and branch are certified separately from the differential error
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


/-- Verify the initial sector without estimating the initial angle. -/
def startCheck (k : ℤ) (p q : Pol) : Bool :=
  decide (0 < first p) && (if k < 0 then decide (|first q| ≤ first p)
    else decide (10 * first p < -first q))

theorem start_sign {k : ℤ} {p q : Pol} (h : startCheck k p q)
    (l : 1 / 10 ≤ z ∨ 0 < z ∧ k < 0) (u : z < 1) :
    |chart (val p 0) (z * val q 0) - startAngle k| < π / 4 := by
  rw [startCheck,Bool.and_eq_true] at h
  have b := h
  have i : 0 < (first p : ℝ) := Int.cast_pos.mpr (of_decide_eq_true b.1)
  have t := b.2
  have y : 0 < z := l.elim (fun i => by linarith only [i]) And.left
  rw [first_val,first_val,chart_right i,startAngle]
  by_cases a : k < 0
  · rw [ite_eq_left a] at t
    have r : |(first q : ℝ)| ≤ (first p : ℝ) := by
      exact_mod_cast (of_decide_eq_true t : |first q| ≤ first p)
    have j : |z * (first q : ℝ) / first p| < 1 := by
      rw [abs_div,abs_mul,abs_of_pos i,abs_of_pos y,div_lt_one i]
      exact (mul_le_mul_of_nonneg_left r y.le).trans_lt (mul_lt_of_lt_one_left i u)
    rw [ite_eq_left (by exact_mod_cast a : (k : ℝ) < 0),sub_zero,abs_lt]
    have m := arctan_strictMono (abs_lt.mp j).1
    have n := arctan_strictMono (abs_lt.mp j).2
    rw [arctan_neg,arctan_one] at m
    rw [arctan_one] at n
    exact ⟨m,n⟩
  have g := l.resolve_right (fun i => a i.2)
  rw [ite_eq_right a] at t
  have w : 10 * (first p : ℝ) < -(first q : ℝ) := by
    exact_mod_cast (of_decide_eq_true t : 10 * first p < -first q)
  have j : z * (first q : ℝ) / first p < -1 := by
    rw [div_lt_iff₀ i]
    linarith only [w,mul_le_mul_of_nonpos_right g
      (show (first q : ℝ) ≤ 0 by linarith only [w,i])]
  have m := arctan_strictMono j
  rw [arctan_neg,arctan_one] at m
  rw [ite_eq_right (by exact_mod_cast a : ¬ (k : ℝ) < 0),abs_lt]
  constructor <;> linarith only [m,neg_pi_div_two_lt_arctan
    (z * (first q : ℝ) / first p),pi_pos]

end Cert

end Zitter.BoundElectron.Parity
