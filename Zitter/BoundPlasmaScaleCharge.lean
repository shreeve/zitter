/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaScaleEnd

/-!
# Larger charge strictly lowers the scaled critical screening length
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


theorem Dilation.impossible (h : Dilation S k u v a b F G)
    (f : EdgeShot k n V F) (g : EdgeShot k n W G) : False := by
  have t : Tendsto (scaleGap a b F G) atTop (𝓝 0) := by
    simpa only [sub_self] using! (f.far.comp (tendsto_id.const_mul_atTop h.left_pos)).sub
      (g.far.comp (tendsto_id.const_mul_atTop h.right_pos))
  obtain ⟨r,q⟩ := eventually_atTop.mp (((eventually_gt_atTop 0).and
    (t.eventually (le_mem_nhds (neg_lt_zero.mpr (half_pos pi_pos))))).and
    (same_sign f g h.left_pos h.right_pos))
  obtain ⟨⟨hr,i⟩,_⟩ := q r le_rfl
  apply ((h.order hr).2 i).not_ge
  apply ge_of_tendsto (skew_limit f g h.left_pos h.right_pos u v)
  filter_upwards [eventually_ge_atTop r] with x hx
  exact right_segment hx
    (fun _ hy => (h.skew_step (q _ hy.1).1.1).continuousAt.continuousWithinAt)
    (fun _ hy => (h.skew_step (q _ hy.1).1.1).hasDerivWithinAt)
    (fun _ hy => mul_nonneg (h.gain_bounds (q _ hy.1).1.1).1 (q _ hy.1).2)

/-- For every angular channel and radial excitation, the relativistic
critical length decreases strictly in the nuclear coupling, even after
multiplication by the charge. -/
theorem debye_charge_order (hk : k ≤ -1 ∨ 1 ≤ k) (n : ℕ) :
    StrictAntiOn (fun z => scaledLength z k n) (Ioo (0 : ℝ) 1) := by
  intro u hu v hv i
  have f := (debye_cloud hu.1 hu.2).edge hk n
  have g := (debye_cloud hv.1 hv.2).edge hk n
  by_contra! j
  have h : Dilation (fun x => exp (-x)) k u v
      (lengthAt (debye u) k n) (lengthAt (debye v) k n)
      (trial k 1 (debye u (lengthAt (debye u) k n)))
      (trial k 1 (debye v (lengthAt (debye v) k n))) :=
    ⟨hu.1,i,(debye_cloud hu.1 hu.2).positive hk n,(debye_cloud hv.1 hv.2).positive hk n,
      j,fun _ hx => ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hx.le)⟩,
      fun _ _ => exp_pos _,f.toShot,g.toShot⟩
  exact h.impossible f g

end Zitter.BoundElectron.Parity
