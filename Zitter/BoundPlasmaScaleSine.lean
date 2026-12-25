/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaScaleOrder

/-!
# The sign and size of the small component at the continuum edge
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


theorem shifted_sin (x : ℝ) (n : ℕ) :
    sin x = (-1) ^ n * sin (x - n * π) := by
  rw [← sin_add_nat_mul_pi,sub_add_cancel]

theorem EdgeShot.last_side (f : EdgeShot k n V F) :
    ∀ᶠ r in atTop, (k ≤ -1 → 0 ≤ sin (F r - n * π)) ∧
      (1 ≤ k → sin (F r - n * π) ≤ 0) := by
  have t := f.far.sub_const (n * π)
  rw [sub_self] at t
  have a : ∀ᶠ r in atTop, k ≤ -1 → 0 < F r - n * π := by
    by_cases l : k ≤ -1
    · have p : 0 < freeScale k := lt_max_of_lt_right (by linarith only [l])
      filter_upwards [eventually_gt_atTop 0,f.scaled.eventually (lt_mem_nhds p)] with r hr i
      exact fun _ => pos_of_mul_pos_right i hr.le
    exact Eventually.of_forall (fun _ hk => (l hk).elim)
  filter_upwards [a,t.eventually (Ioo_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos),
    eventually_gt_atTop 0] with r i j hr
  refine ⟨fun l => (sin_pos_of_pos_of_lt_pi (i l) j.2).le,fun l => ?_⟩
  have q := f.high r hr
  rw [target,freeScale,max_eq_left (by linarith only [l]),zero_div,arctan_zero,zero_add] at q
  rcases q.eq_or_lt with w|w
  · simp [w]
  exact (sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr w) j.1).le

theorem same_sign (f : EdgeShot k n V F) (g : EdgeShot k n W G)
    (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ x in atTop, 0 ≤ small k F (a * x) * small k G (b * x) := by
  filter_upwards [(tendsto_id.const_mul_atTop ha).eventually f.last_side,
    (tendsto_id.const_mul_atTop hb).eventually g.last_side] with x i j
  rw [small,small,shifted_sin _ n,shifted_sin (G _) n,
    mul_mul_mul_comm,mul_mul_mul_comm ((-1 : ℝ) ^ n)]
  apply mul_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le)
  apply mul_nonneg (mul_self_nonneg _)
  rcases f.index with q|q
  · exact mul_nonneg (i.1 q) (j.1 q)
  exact mul_nonneg_of_nonpos_of_nonpos (i.2 q) (j.2 q)

theorem EdgeShot.scaled_sin (f : EdgeShot k n V F) (ha : 0 < a) :
    Tendsto (fun x => x * sin (F (a * x))) atTop (𝓝 ((-1) ^ n * freeScale k / a)) := by
  have t := f.far.sub_const (n * π)
  rw [sub_self] at t
  have y := scaled_comp t f.scaled (hasDerivAt_sin 0) sin_zero
  rw [cos_zero,mul_one] at y
  refine (((y.comp (tendsto_id.const_mul_atTop ha)).const_mul ((-1) ^ n)).div_const a).congr' ?_
  filter_upwards with x
  simp only [Function.comp_apply,id_eq]
  rw [shifted_sin (F _) n]
  field_simp

end Zitter.BoundElectron.Parity
