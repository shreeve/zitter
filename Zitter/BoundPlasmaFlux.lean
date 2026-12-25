/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaDecay

/-!
# No current at infinity for two simultaneous opposite-parity edge waves
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}


theorem edge_left_shift (hk : 1 ≤ k) (f : EdgeShot k n V F)
    (g : EdgeShot (-k) (n + 1) V G) :
    Tendsto (fun r => r * (relative k F G r - π)) atTop (𝓝 (-(1 / 2))) := by
  have t := (g.scaled.sub f.scaled).sub (scaled_atan k)
  have e : freeScale (-k) - freeScale k - k = -(1 / 2) := by
    rw [freeScale,freeScale,neg_neg,max_eq_right (by linarith only [hk]),
      max_eq_left (by linarith only [hk])]
    ring
  rw [e] at t
  apply t.congr'
  filter_upwards with r
  unfold relative
  push_cast
  ring

theorem edge_flux (hk : 1 ≤ k) (v : Electric z V Z)
    (f : EdgeShot k n V F) (g : EdgeShot (-k) (n + 1) V G) :
    Tendsto (flux k 1 V Z F G) atTop (𝓝 0) := by
  have q : Tendsto (product k F G) atTop (𝓝 0) := joint_decay f g (by
    rw [plus_power hk,minus_power hk]
    linarith only [hk])
  have o : Tendsto (overlap k F G) atTop (𝓝 0) :=
    (small_product q (G := fun x => cos (G x - F x))
      (Eventually.of_forall (fun _ => abs_cos_le_one _))).congr'
        (Eventually.of_forall (fun x => (overlap_eq k F G x).symm))
  have t : Tendsto (wedge k F G) atTop (𝓝 0) := by
    rw [← neg_zero]
    exact (small_product q (G := fun x => sin (G x - F x))
      (Eventually.of_forall (fun _ => abs_sin_le_one _))).neg.congr'
        (Eventually.of_forall (fun x => by rw [wedge_eq,neg_mul]))
  have w : Tendsto (response k F G) atTop (𝓝 0) := by
    change Tendsto (fun r => wedge k F G r / k + overlap k F G r / r) _ _
    simpa using! (t.div_const k).add (o.div_atTop tendsto_id)
  have s := small_product w (G := Z) (by
    filter_upwards [eventually_gt_atTop 0] with r hr using (v.bounded hr).2)
  have a := ((continuous_cos.tendsto _).comp (f.far.const_mul 2)).sub_const 1
  have b := (continuous_sin.tendsto _).comp (f.far.const_mul 2)
  have l := (((a.add v.vanish).mul o).add (b.mul t)).add s
  simp only [mul_zero,zero_add] at l
  refine l.congr' (Eventually.of_forall (fun x => ?_))
  change _ = freePart k 1 V F G x + response k F G x * Z x
  rw [free_eq]
  rfl

end Zitter.BoundElectron.Parity
