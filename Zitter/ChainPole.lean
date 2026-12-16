/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainStep

/-!
# The obstruction to an uncut geometric sum

For positive coupling, the exact spacelike Dyson denominator has a
unique zero in the integration interval. The positive side alone is
nonintegrable. No principal value or other continuation is selected.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

variable {α p t : ℝ} (S : Species)

theorem vpLog_strict : StrictMonoOn vpLog (Ici 0) := by
  have c (x : ℝ) (hx : 0 ≤ x) :
      ContinuousOn (fun y => 6 * vpPair y * log (1 + x * vpPair y)) (Icc 0 1) := by
    refine (by fun_prop : ContinuousOn (fun y => 6 * vpPair y) (Icc 0 1)).mul ?_
    refine ContinuousOn.log (by fun_prop) (fun _ hy => ?_)
    exact (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hx (vpPair_range hy).1)).ne'
  intro a ha b hb h
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one (c a ha) (c b hb) ?_ ?_
  · intro y hy
    have m := (vpPair_range (Ioc_subset_Icc_self hy)).1
    exact mul_le_mul_of_nonneg_left (log_le_log
      (add_pos_of_pos_of_nonneg one_pos (mul_nonneg ha m))
      (add_le_add_right (mul_le_mul_of_nonneg_right h.le m) _)) (by positivity)
  refine ⟨1/2, by norm_num, ?_⟩
  have m : 0 < vpPair (1/2) := by norm_num [vpPair]
  exact mul_lt_mul_of_pos_left (log_lt_log
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg ha m.le))
    (add_lt_add_right (mul_lt_mul_of_pos_right h m) _)) (by positivity)

theorem curve_strict : StrictMonoOn (curve S) (Ioi 0) := by
  intro x hx y hy h
  have e : param x < param y := sub_lt_sub_left (exp_lt_exp.mpr (neg_lt_neg h)) _
  have a := param_range hx
  have b := param_range hy
  have u : transfer (param x) < transfer (param y) := by
    have c := sub_pos.mpr b.2
    have d := sub_pos.mpr a.2
    unfold transfer
    exact lt_of_lt_of_le (div_lt_div_of_pos_right (pow_lt_pow_left₀ e a.1.le (by decide : 2 ≠ 0)) d)
      (div_le_div_of_nonneg_left (sq_nonneg _) c (sub_le_sub_left e.le _))
  have : NeZero S.count := ⟨S.nonempty.ne'⟩
  refine div_lt_div_of_pos_right (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty ?_)
    (count_pos S)
  intro i _
  have f := (S.bounds i).1
  exact vpLog_strict (mul_pos f (transfer_pos a)).le (mul_pos f (transfer_pos b)).le
    (mul_lt_mul_of_pos_left u f)

/-- Multiplier for the next bubble. The physical expansion variable is
g = Nα/(3π), with α defined at zero momentum. -/
def factor (α t : ℝ) := S.count * α / (3*π) * curve S t

theorem factor_strict (hα : 0 < α) : StrictMonoOn (factor S α) (Ioi 0) := by
  have h := count_pos S
  intro a ha b hb e
  exact mul_lt_mul_of_pos_left (curve_strict S ha hb e) (by positivity)

/-- The geometric photon-line replacement, including the magnetic weight.
No value is assigned to a divergent integral as a physical prediction. -/
def geometric (α t : ℝ) := α/π * exp (-2*t) / (1 - factor S α t)

/-- The first point at which the geometric prescription breaks down
is trapped between the unshifted and shifted logarithmic estimates. -/
theorem pole_location (hα : 0 < α) :
    ∃ p ∈ Icc (3*π/(S.count * α)) (3*π/(S.count * α) + shift S),
      factor S α p = 1 ∧ ∀ t > 0, factor S α t = 1 → t = p := by
  have s := count_pos S
  let b := 3*π/(S.count * α)
  have l : 0 < b := by unfold b; positivity
  have a := shift_pos S
  have f : 0 < b + shift S := by positivity
  have m : b ≤ b + shift S := le_add_of_nonneg_right a.le
  have z : b ≤ curve S (b + shift S) := by
    refine le_trans ?_ (mean_bounds S f).2.1
    rw [add_sub_cancel_right]
    exact le_max_right _ _
  obtain ⟨p,hp,e⟩ := intermediate_value_Icc m
    ((curve_cont S).mono (show Icc b (b + shift S) ⊆ Ioi 0
      from fun _ ht => l.trans_le ht.1)) (show b ∈ Icc _ _ from
        ⟨(mean_bounds S l).1.2,z⟩)
  have k : factor S α p = 1 := by
    rw [factor, e]
    unfold b
    field_simp
  exact ⟨p,hp,k, fun _ ht j => (factor_strict S hα).injOn ht
    (show 0 < p from l.trans_le hp.1) (j.trans k.symm)⟩

/-- Already on the left of the pole, the integrand dominates a positive
multiple of 1/(p-t). In particular setting the value at p to zero cannot help. -/
theorem pole_divergence (hα : 0 < α) (hp : 0 < p) (he : factor S α p = 1) :
    ¬ IntegrableOn (geometric S α) (Ioo 0 p) := by
  intro h
  have hc := count_pos S
  let g := S.count * α / (3*π)
  let A := α/π * exp (-2*p)
  have hg : 0 < g := by unfold g; positivity
  have ha : 0 < A := by unfold A; positivity
  have j : IntegrableOn (fun x : ℝ => (x-p)⁻¹) (Ioo 0 p) := by
    refine (h.const_mul (g/A)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have q : 0 < 1 - factor S α t :=
      sub_pos.mpr ((factor_strict S hα ht.1 hp ht.2).trans_eq he)
    have w : 1 - factor S α t ≤ g * (p-t) := by
      have j := curve_step S ht.1 (sub_pos.mpr ht.2)
      rw [add_sub_cancel] at j
      rw [← he]
      change g * curve S p - g * curve S t ≤ _
      linarith only [mul_le_mul_of_nonneg_left j hg.le]
    have b := sub_pos.mpr ht.2
    have v : A ≤ α/π * exp (-2*t) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [ht.2])) (by positivity)
    rw [Real.norm_eq_abs, abs_inv, abs_sub_comm, abs_of_pos b, geometric]
    have cmp (B : ℝ) (hB : A ≤ B) :
        (p-t)⁻¹ ≤ g/A * (B / (1 - factor S α t)) := by
      field_simp
      linarith only [mul_le_mul_of_nonneg_left w ha.le,
        mul_le_mul_of_nonneg_right hB (mul_pos hg b).le]
    exact cmp _ v
  have i := (intervalIntegrable_iff_integrableOn_Ioo_of_le hp.le).mpr j
  rw [intervalIntegrable_sub_inv_iff, uIcc_of_le hp.le] at i
  exact i.elim hp.ne (fun n => n ⟨hp.le,le_rfl⟩)

end Zitter.BubbleChain
