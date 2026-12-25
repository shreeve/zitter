/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaScaleSine

/-!
# The scaled determinant vanishes even for a nonintegrable threshold wave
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


theorem power_nonpos (hk : k ≤ -1 ∨ 1 ≤ k) : power k ≤ 0 := by
  rcases hk with i|i
  · unfold power freeScale
    rw [max_eq_right (by linarith only [i])]
    linarith only [i]
  rw [plus_power i]
  linarith only [i]

theorem scaled_decay (f : EdgeShot k n V F) (g : EdgeShot k n W G)
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x => exp (logLength k F (a * x)) * exp (logLength k G (b * x)) / x)
      atTop (𝓝 0) := by
  let J := fun x => logLength k F (a * x) + logLength k G (b * x) - log x
  let K := fun x => lengthSlope k F (a * x) * a + lengthSlope k G (b * x) * b - x⁻¹
  have j (x : ℝ) (hx : 0 < x) : HasDerivAt J (K x) x := by
    have p := (length_step f.step (mul_pos ha hx)).comp x ((hasDerivAt_id' x).const_mul a)
    have q := (length_step g.step (mul_pos hb hx)).comp x ((hasDerivAt_id' x).const_mul b)
    simpa only [mul_one] using! (p.add q).sub (hasDerivAt_log hx.ne')
  have y : Tendsto (fun x => x * K x) atTop (𝓝 (power k + power k - 1)) := by
    refine (((f.slope.comp (tendsto_id.const_mul_atTop ha)).add
      (g.slope.comp (tendsto_id.const_mul_atTop hb))).sub_const 1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Function.comp_apply,id_eq,K,mul_sub,mul_inv_cancel₀ hx.ne']
    ring
  have t := logarithmic_sink j y (by linarith only [power_nonpos f.index])
  apply (tendsto_exp_atBot.comp t).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Function.comp_apply]
  unfold J
  rw [exp_sub,exp_add,exp_log hx]

theorem skew_limit (f : EdgeShot k n V F) (g : EdgeShot k n W G)
    (ha : 0 < a) (hb : 0 < b) (u v : ℝ) :
    Tendsto (skew k u v a b F G) atTop (𝓝 0) := by
  have j := (continuous_cos.tendsto _).comp (f.far.comp (tendsto_id.const_mul_atTop ha))
  have i := (continuous_cos.tendsto _).comp (g.far.comp (tendsto_id.const_mul_atTop hb))
  have y := (j.const_mul u).mul (g.scaled_sin hb)
  have t := (i.const_mul v).mul (f.scaled_sin ha)
  have w := (scaled_decay f g ha hb).mul (y.sub t)
  rw [zero_mul] at w
  apply w.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply,id_eq,skew,large,small]
  field_simp

end Zitter.BoundElectron.Parity
