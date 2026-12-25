/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCriticalTest
import Zitter.BoundParityPrefix

/-!
# An exactly neutral thin shell and the shifted Coulomb test
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


/-- A point of coupling z and an equal negative shell at radius R.
The electron may cross the shell, with no confining wall. -/
def neutral (z R : ℝ) := shield z (singleShell z R.toNNReal)

theorem neutral_field (p : 0 < z) (u : z < 1) (R : ℝ) :
    Electric z (neutral z R) (fun r => z - inside (singleShell z R.toNNReal) r) :=
  cloud_electric p (single_total p.le _).le u

theorem neutral_formula (p : 0 < z) (hR : 0 < R) (r : ℝ) :
    neutral z R r = point z r + z / max r R := by
  rw [neutral,shield,shells,single_eval p.le,Real.coe_toNNReal _ hR.le,
    sub_neg_eq_add,div_eq_mul_inv]

theorem neutral_vanish (p : 0 < z) (hR : 0 < R) (r : ℝ) (i : R ≤ r) :
    neutral z R r = 0 := by
  rw [neutral_formula p hR,max_eq_left i,point,neg_div,neg_add_cancel]

/-- Only an ordinary Coulomb shot, evaluated on the *finite* radius
R at the shifted energy 1-z/R, enters the binding criterion. -/
def rim (z k R : ℝ) := trial k (1 - z / R) (point z) R

theorem shift_at_shell (p : 0 < z) (u : z < 1) (hk : k ≤ -1 ∨ 1 ≤ k) (hR : 0 < R) :
    trial k 1 (neutral z R) R = rim z k R := by
  have f := (neutral_field p u R).trial_spec hk le_rfl
  have g := (point_field p u).trial_spec hk (sub_le_self 1 (div_pos p hR).le)
  have a (x : ℝ) (hx : x ∈ Ioc 0 R) : 1 - neutral z R x = 1 - z / R - point z x := by
    rw [neutral_formula p hR,max_eq_right hx.2]
    ring
  unfold rim
  exact le_antisymm (f.local_order g (fun _ hx => (a _ hx).le) hR)
    (g.local_order f (fun _ hx => (a _ hx).ge) hR)

theorem rim_test (p : 0 < z) (u : z < 1) (hk : k ≤ -1 ∨ 1 ≤ k)
    (hR : 0 < R) (n : ℕ) :
    (∃ e F, Mode k n e (neutral z R) F) ↔ target k n R < rim z k R := by
  rw [← shift_at_shell p u hk hR]
  exact (neutral_field p u R).finite_test hk hR (neutral_vanish p hR) n

theorem rim_continuous (p : 0 < z) (u : z < 1) (hk : k ≤ -1 ∨ 1 ≤ k) :
    ContinuousOn (rim z k) (Ioi 0) := by
  intro R hR
  have t : ContinuousAt (fun r => 1 - z / r) R :=
    continuousAt_const.sub (continuousAt_const.div continuousAt_id (mem_Ioi.mp hR).ne')
  exact (point_field p u).trial_limit hk (sub_le_self 1 (div_pos p hR).le) hR
    t.continuousWithinAt (by
      filter_upwards [self_mem_nhdsWithin] with r hr using sub_le_self 1 (div_pos p hr).le)
    continuousWithinAt_id

theorem target_continuous (k : ℝ) (n : ℕ) : ContinuousOn (target k n) (Ioi 0) :=
  (continuous_arctan.comp_continuousOn
    (continuousOn_const.div continuousOn_id (fun _ i => (mem_Ioi.mp i).ne'))).add
    continuousOn_const

end Zitter.BoundElectron.Parity
