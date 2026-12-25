/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaPower

/-!
# Power-law decay of threshold waves, including products with a marginal wave
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}


theorem logarithmic_sink (d : ∀ r, 0 < r → HasDerivAt F (G r) r)
    (t : Tendsto (fun r => r * G r) atTop (𝓝 a)) (j : a < 0) :
    Tendsto F atTop atBot := by
  let c := -a / 2
  have p : 0 < c := half_pos (neg_pos.mpr j)
  obtain ⟨R,w⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    (t.eventually (gt_mem_nhds (show a < -c by unfold c; linarith only [j]))))
  have l (x : ℝ) (hx : R ≤ x) :=
    ((d _ (w x hx).1).add ((hasDerivAt_log (w x hx).1.ne').const_mul c)).neg
  have y (r : ℝ) (hr : R ≤ r) : -(F R + c * log R) ≤ -(F r + c * log r) := by
    refine right_segment (F := fun x => -(F x + c * log x)) hr
      (fun _ hx => (l _ hx.1).continuousAt.continuousWithinAt)
      (fun _ hx => (l _ hx.1).hasDerivWithinAt) ?_
    intro x hx
    obtain ⟨i,u⟩ := w x hx.1
    rw [neg_nonneg,← div_eq_mul_inv,← le_neg_iff_add_nonpos_left,div_le_iff₀ i]
    linarith only [u]
  apply tendsto_atBot.mpr
  intro b
  filter_upwards [eventually_ge_atTop R,(tendsto_log_atTop.const_mul_atTop p).eventually
    (eventually_ge_atTop (F R + c * log R - b))] with r hr i
  linarith only [y r hr,i]

theorem EdgeShot.decay (f : EdgeShot k n V F) (i : power k < 0) :
    Tendsto (logLength k F) atTop atBot :=
  logarithmic_sink (fun _ hr => length_step f.step hr) f.slope i

theorem joint_decay (f : EdgeShot k n V F) (g : EdgeShot b m V G)
    (i : power b + power k < 0) :
    Tendsto (fun r => exp (logLength b G r) * exp (logLength k F r)) atTop (𝓝 0) := by
  have t : Tendsto (fun r => r * (lengthSlope b G r + lengthSlope k F r)) atTop
      (𝓝 (power b + power k)) := by
    simpa only [mul_add] using! g.slope.add f.slope
  have d : Tendsto (fun r => logLength b G r + logLength k F r) atTop atBot :=
    logarithmic_sink (fun _ hr => (length_step g.step hr).add (length_step f.step hr)) t i
  simpa only [Function.comp_def,exp_add] using! tendsto_exp_atBot.comp d

end Zitter.BoundElectron.Parity
