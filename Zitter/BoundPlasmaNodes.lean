/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaIntegral

/-!
# At the continuum edge the shooting label still counts radial nodes
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}


theorem vacuum_shot (hk : k ≤ -1 ∨ 1 ≤ k) :
    Shot k (if k < 0 then 1 else -1) (fun _ => 0) (fun _ => startAngle k) := by
  refine ⟨hk,fun r _ => ?_,π / 8,by positivity,by linarith only [pi_pos],?_⟩
  · refine (hasDerivAt_const r _).congr_deriv ?_
    unfold phaseField startAngle
    split
    · simp
    rw [mul_neg,mul_div_cancel₀ _ two_ne_zero,sin_neg,cos_neg,cos_pi,sin_pi]
    ring
  filter_upwards with r
  rw [sub_self,abs_zero]
  exact (by positivity)

theorem EdgeShot.bottom (f : EdgeShot k n V F) (v : Electric z V Z)
    (hr : 0 < r) : -(π / 2) < F r := by
  have p := half_pos hr
  have a : -(π / 2) ≤ F (r / 2) := (start_range k).1.trans
    ((vacuum_shot f.index).local_order f.toShot (fun _ i => by
      split <;> linarith only [(v.box _ i.1).2]) p)
  refine crosses p (half_lt_self hr) f.step ?_ a
  intro x hx j
  rw [j,phaseField,mul_neg,mul_div_cancel₀ _ two_ne_zero,sin_neg,cos_neg,sin_pi,cos_pi]
  linarith only [(v.box _ hx).2]

theorem EdgeShot.nodes (f : EdgeShot k n V F) (v : Electric z V Z) :
    {r | 0 < r ∧ large k F r = 0}.encard = n := by
  refine f.count_nodes v zero_le_one (le_refl 0) (by rw [zero_add]; exact f.far) ?_ ?_
  · intro r hr
    exact ⟨f.bottom v hr,(f.high r hr).trans_lt
      (add_lt_add_left (arctan_lt_pi_div_two _) _)⟩
  intro r _
  rw [large,mul_eq_zero]
  simp [(exp_pos _).ne']

end Zitter.BoundElectron.Parity
