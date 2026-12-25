/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaAngle

/-!
# Angular momentum determines the threshold power
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}


theorem EdgeShot.far (f : EdgeShot k n V F) :
    Tendsto F atTop (𝓝 (n * π)) := by
  obtain ⟨a,_,j⟩ := margin_close f.index (sub_one_lt (freeScale k))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (rail_limit a n) (target_limit k n)
    (f.low a j) (by filter_upwards [eventually_gt_atTop 0] with r hr using f.high r hr)

theorem EdgeShot.sine (f : EdgeShot k n V F) :
    Tendsto (fun r => r * sin (2 * F r)) atTop (𝓝 (2 * freeScale k)) := by
  have t := (f.far.sub_const (n * π)).const_mul 2
  rw [sub_self,mul_zero] at t
  have w : Tendsto (fun r => r * (2 * (F r - n * π))) atTop (𝓝 (2 * freeScale k)) := by
    simpa only [mul_left_comm (2 : ℝ)] using! f.scaled.const_mul 2
  have i := scaled_comp t w (hasDerivAt_sin 0) sin_zero
  rw [cos_zero,mul_one] at i
  refine i.congr' ?_
  filter_upwards with r
  rw [show 2 * (F r - n * π) = 2 * F r - n * (2 * π) by ring,sin_sub_nat_mul_two_pi]

def power (k : ℝ) := -k - 2 * freeScale k

theorem plus_power (hk : 1 ≤ k) : power k = -k := by
  rw [power,freeScale,max_eq_left (by linarith only [hk]),mul_zero,sub_zero]

theorem minus_power (hk : 1 ≤ k) : power (-k) = 1 - k := by
  rw [power,freeScale,neg_neg,max_eq_right (by linarith only [hk])]
  ring

theorem EdgeShot.slope (f : EdgeShot k n V F) :
    Tendsto (fun r => r * lengthSlope k F r) atTop (𝓝 (power k)) := by
  have t := (continuous_cos.tendsto _).comp (f.far.const_mul 2)
  rw [show 2 * ((n : ℝ) * π) = 0 + n * (2 * π) by ring,cos_add_nat_mul_two_pi,cos_zero] at t
  have i := (t.const_mul (-k)).sub f.sine
  rw [mul_one] at i
  refine i.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  change -k * cos (2 * F r) - r * sin (2 * F r) = r * lengthSlope k F r
  rw [lengthSlope,mul_sub,mul_div_cancel₀ _ hr.ne']

end Zitter.BoundElectron.Parity
