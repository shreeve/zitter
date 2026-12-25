/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityOrderAll

/-!
# A comparison of the two spin orientations at fixed orbital momentum
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


/-- The two shots now share an orbital angular momentum.
The minus shot need not decay at infinity. -/
structure SpinPair (k e : ℝ) (V F G : ℝ → ℝ) : Prop where
  index : 1 ≤ k
  energy : e ∈ Icc (0 : ℝ) 1
  plus : Shot k e V F
  minus : Shot (-(k + 1)) e V G

def factor (e : ℝ) (V : ℝ → ℝ) (r : ℝ) := 1 + e - V r

def spinForm (k e : ℝ) (V A D P Q : ℝ → ℝ) (r : ℝ) :=
  factor e V r * area A D P Q r + (2 * k + 1) * A r * P r / r

abbrev spin (k e : ℝ) (V F G : ℝ → ℝ) :=
  spinForm k e V (large (-(k + 1)) G) (small (-(k + 1)) G) (large k F) (small k F)

theorem Electric.one (v : Electric z V Z) (he : 0 ≤ e) (hr : 0 < r) :
    1 ≤ factor e V r := by
  unfold factor
  linarith only [he,(v.box _ hr).2]

theorem spin_step (g : Channel (-(k + 1)) 1 e V A D) (f : Channel k 1 e V P Q)
    (v : Electric z V Z) (hr : 0 < r) :
    HasDerivWithinAt (spinForm k e V A D P Q) (-(Z r / r ^ 2) * area A D P Q r)
      (Ici r) r := by
  have w := ((g.upper r hr).mul (f.lower r hr)).sub ((g.lower r hr).mul (f.upper r hr))
  have j := (((g.upper r hr).const_mul (2 * k + 1)).mul (f.upper r hr)).div
    (hasDerivAt_id' r) hr.ne'
  refine ((((v.gauss r hr).const_sub (1 + e)).mul w.hasDerivWithinAt).add
    j.hasDerivWithinAt).congr_deriv ?_
  simp only [area,Pi.mul_apply,Pi.sub_apply]
  field_simp
  ring

theorem spin_ratio (g : Channel (-(k + 1)) 1 e V A D) (f : Channel k 1 e V P Q)
    (v : Electric z V Z) (he : 0 ≤ e) (hr : 0 < r) :
    HasDerivWithinAt (fun x => spinForm k e V A D P Q x / factor e V x)
      ((2 * k + 1) * A r * P r * Z r / (r ^ 3 * factor e V r ^ 2)) (Ici r) r := by
  have d : HasDerivWithinAt (factor e V) (-(Z r / r ^ 2)) (Ici r) r :=
    (v.gauss _ hr).const_sub (1 + e)
  have a := one_pos.trans_le (v.one he hr)
  refine ((spin_step g f v hr).div d a.ne').congr_deriv ?_
  rw [spinForm]
  field_simp
  ring

theorem spin_continuous (g : Channel (-(k + 1)) 1 e V A D) (f : Channel k 1 e V P Q)
    (v : Electric z V Z) : ContinuousOn (spinForm k e V A D P Q) (Ioi 0) := by
  intro r hr
  have a := (g.upper _ hr).continuousAt
  have b := (f.upper _ hr).continuousAt
  have c := (g.lower _ hr).continuousAt
  have d := (f.lower _ hr).continuousAt
  have t := v.cont.continuousAt (lt_mem_nhds (mem_Ioi.mp hr))
  exact (((continuousAt_const.sub t).mul ((a.mul d).sub (c.mul b))).add
    (((continuousAt_const.mul a).mul b).div continuousAt_id (mem_Ioi.mp hr).ne')).continuousWithinAt

end Zitter.BoundElectron.Parity
