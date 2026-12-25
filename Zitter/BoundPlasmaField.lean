/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaBounds

/-!
# Verification of every cloud hypothesis for a Debye field
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}


theorem debye_electric (p : 0 < z) (u : z < 1) (hd : 0 < d) :
    Electric z (debye z d) (debyeCharge z d) := by
  have c : ContinuousOn (debye z d) (Ioi 0) := fun _ hr =>
    (debye_gauss z d hr hd).continuousAt.continuousWithinAt
  have m := increasing_right c (fun r hr => ⟨_,
    (debye_gauss z d hr hd).hasDerivWithinAt,div_nonneg
      (debye_live p hd hr).le (sq_nonneg _)⟩)
  refine ⟨p,u,c,fun _ hr => debye_box p hd hr,fun _ hr =>
    ⟨(debye_live p hd hr).le,debye_bound p _ _⟩,
    fun _ hr => (debye_gauss z d hr hd).hasDerivWithinAt,fun k hk =>
    phase_of_edge hk m (fun _ hr => (debye_box p hd hr).2) ?_⟩
  have b : ContinuousOn (fun r : ℝ => 1 / r) (Ioi 0) :=
    continuousOn_const.div continuousOn_id (fun _ hx => (mem_Ioi.mp hx).ne')
  refine increasing_right (c.neg.sub b) (fun r hr => ⟨_,
    (((debye_gauss z d hr hd).neg).sub
      ((hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_id' _) hr.ne')).hasDerivWithinAt,?_⟩)
  have a := (debye_bound p d r).trans u.le
  field_simp
  linarith only [a]

theorem debye_cloud (p : 0 < z) (u : z < 1) : Cloud z (debye z) (debyeCharge z) := by
  refine ⟨fun hd => debye_electric p u hd,fun hd => (debye_falls p hd).antitoneOn,
    fun hd => ⟨1,2,one_pos,one_le_two,debye_falls p hd
      (mem_Ioi.mpr one_pos) (mem_Ioi.mpr two_pos) one_lt_two⟩,
    fun hd hr => debye_live p hd hr,?_,fun hd hb hr => debye_lip p hd hb hr,?_,
    fun hd _ => debye_short p hd _,fun hd => debye_tail z hd⟩
  · intro d b r hd i hr
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left
      (exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left hr.le hd i)))
      (neg_nonpos.mpr p.le)) hr.le
  intro d r hd hr
  have t := mul_le_mul_of_nonneg_left (add_one_le_exp (-(r / d))) p.le
  rw [point,debye]
  field_simp at t ⊢
  linarith only [t]

end Zitter.BoundElectron.Parity
