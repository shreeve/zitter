/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaScaleBand

/-!
# No loss of the sign across quadrant boundaries
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}

variable {S : ℝ → ℝ}


theorem Dilation.boundary (h : Dilation S k u v a b F G) (x : ℝ) :
    (scaleGap a b F G x = -(π / 2) → 0 < skew k u v a b F G x) ∧
    (scaleGap a b F G x = π / 2 → skew k u v a b F G x < 0) := by
  have p : 0 < u * sin (G (b * x)) ^ 2 + v * cos (G (b * x)) ^ 2 := by
    have j := mul_le_mul_of_nonneg_right h.rise.le (sq_nonneg (cos (G (b * x))))
    linarith only [j,h.pos,congrArg (u * ·) (sin_sq_add_cos_sq (G (b * x)))]
  have t := mul_pos (mul_pos (exp_pos (logLength k F (a * x)))
    (exp_pos (logLength k G (b * x)))) p
  unfold scaleGap skew large small
  constructor <;> intro i
  · rw [show F (a * x) = G (b * x) - π / 2 by linarith only [i],
      cos_sub_pi_div_two,sin_sub_pi_div_two]
    linarith only [t]
  rw [show F (a * x) = G (b * x) + π / 2 by linarith only [i],
    cos_add_pi_div_two,sin_add_pi_div_two]
  linarith only [t]

theorem Dilation.transport (h : Dilation S k u v a b F G) (hr : 0 < r) (i : r ≤ s)
    (j : ∀ x ∈ Icc r s, scaleGap a b F G x ∈ Icc (-(π / 2)) (π / 2))
    (p : 0 < skew k u v a b F G r) : 0 < skew k u v a b F G s := by
  let M := (v ^ 2 - u ^ 2) / r + 2 * (v * b - u * a)
  by_contra! w
  apply p.not_ge
  apply neg_nonneg.mp
  refine (scalar_barrier (F := fun t => -skew k u v a b F G t) (K := M / u)
    hr i (fun _ hx => (h.skew_step hx).neg) ?_).2 (neg_nonneg.mpr w)
  intro x hx
  have l := hr.trans_le hx.1
  obtain ⟨f,g⟩ := h.gain_bounds l
  have m : gain S u v a b x ≤ M := g.trans (add_le_add_left (div_le_div_of_nonneg_left
    (sub_nonneg.mpr (pow_le_pow_left₀ h.pos.le h.rise.le 2)) hr hx.1) _)
  rw [abs_neg,div_mul_eq_mul_div,le_div_iff₀ h.pos]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right m (abs_nonneg _))
  convert mul_le_mul_of_nonneg_left (h.in_band (j x hx)) f using 1
  ring

end Zitter.BoundElectron.Parity
