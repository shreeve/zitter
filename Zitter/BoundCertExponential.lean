/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertSign

/-!
# A global rational enclosure of the exponential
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


def expError (s : ℤ) (u v : Pol) :=
  times s (plus (prod u (grad v)) (times (-1) (prod (plus u (grad u)) v)))

def expCheck (s : ℤ) (u v : Pol) :=
  (first u == first v) && positive v && nonnegativeCoeffs (expError s u v)

theorem exp_slope (s : ℤ) (u v : Pol) (h : 0 < val v x) :
    HasDerivAt (fun t => -(s : ℝ) * (exp t * val u t) / val v t)
      (exp x * val (expError s u v) x / val v x ^ 2) x := by
  refine ((((hasDerivAt_exp x).mul (val_grad u x)).const_mul (-(s : ℝ))).div
    (val_grad v x) h.ne').congr_deriv ?_
  simp only [Pi.mul_apply,expError,val_times,val_plus,val_prod,Int.cast_neg,Int.cast_one]
  ring

theorem exp_enclosure {s : ℤ} {u v : Pol} (h : expCheck s u v) (i : 0 ≤ x) :
    0 < val v x ∧ (s : ℝ) * val u x ≤ s * exp (-x) * val v x := by
  simp only [expCheck,Bool.and_eq_true,beq_iff_eq] at h
  have t (y : ℝ) (hy : 0 ≤ y) := exp_slope s u v (strict _ h.1.2 hy)
  have j := right_segment i
    (F := fun y => -(s : ℝ) * (exp y * val u y) / val v y)
    (fun _ a => (t _ a.1).continuousAt.continuousWithinAt)
    (fun _ a => (t _ a.1).hasDerivWithinAt) (fun _ a =>
      div_nonneg (mul_nonneg (exp_pos _).le (nonnegative _ h.2 a.1)) (sq_nonneg _))
  have y : val u 0 = val v 0 := by rw [first_val,first_val,h.1.1]
  have p := strict _ h.1.2 i
  rw [exp_zero,one_mul,y,mul_div_cancel_right₀ _ (strict _ h.1.2 le_rfl).ne',
    le_div_iff₀ p] at j
  refine ⟨p,?_⟩
  rw [exp_neg]
  field_simp
  linarith only [j]

end Cert

end Zitter.BoundElectron.Parity
