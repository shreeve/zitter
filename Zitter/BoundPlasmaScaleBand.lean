/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaScaleOrigin

/-!
# Protecting the sign of the scaled determinant between angular crossings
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


theorem Dilation.starts (h : Dilation S k u v a b F G) :
    ∀ᶠ x in 𝓝[>] 0, scaleGap a b F G x < π / 2 ∧ 0 < skew k u v a b F G x := by
  have f := scaled_start h.first h.pos h.left_pos h.shape h.core
  have g := scaled_start h.second (h.pos.trans h.rise) h.right_pos h.shape h.core
  have t := start_positive h.left_limit (fun _ hx => h.skew_step hx) (by
    filter_upwards [f,g,Ioo_mem_nhdsGT one_pos] with x i j hx
    apply mul_pos (h.live hx)
    by_cases hk : k < 0
    · exact mul_pos (i.2.1 hk) (j.2.1 hk)
    exact mul_pos_of_neg_of_neg (i.2.2 hk) (j.2.2 hk))
  filter_upwards [f,g,t] with x i j l
  refine ⟨?_,l⟩
  unfold scaleGap
  linarith only [(abs_lt.mp i.1).2,(abs_lt.mp j.1).1]

theorem skew_control (hu : 0 < u) (i : u < v) (m : 0 ≤ a * b + x * y) :
    -(u * (x * y)) ≤ |u * a * y - v * b * x| := by
  rcases le_total 0 (x * y) with h|h
  · exact (neg_nonpos.mpr (mul_nonneg hu.le h)).trans (abs_nonneg _)
  have p : u * (x * y) ^ 2 ≤ v * (-(a * b) * (x * y)) := by
    apply (mul_le_mul_of_nonneg_right i.le (sq_nonneg _)).trans
    apply mul_le_mul_of_nonneg_left _ (hu.trans i).le
    rw [sq]
    exact mul_le_mul_of_nonpos_right (by linarith only [m]) h
  apply (sq_le_sq₀ (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hu.le h))
    (abs_nonneg _)).mp
  rw [sq_abs]
  linarith only [mul_le_mul_of_nonneg_left p hu.le,
    sq_nonneg (u * a * y + v * b * x),sq_nonneg (u * (x * y))]

theorem Dilation.in_band (h : Dilation S k u v a b F G)
    (i : scaleGap a b F G x ∈ Icc (-(π / 2)) (π / 2)) :
    -(u * (small k F (a * x) * small k G (b * x))) ≤ |skew k u v a b F G x| := by
  apply skew_control h.pos h.rise
  have p := cos_nonneg_of_neg_pi_div_two_le_of_le i.1 i.2
  rw [scaleGap,cos_sub] at p
  unfold large small
  convert mul_nonneg (mul_nonneg (exp_pos (logLength k F (a * x))).le
    (exp_pos (logLength k G (b * x))).le) p using 1
  ring

end Zitter.BoundElectron.Parity
