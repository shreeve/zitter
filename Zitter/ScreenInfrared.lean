/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenKernel

/-!
# A bound on the infrared contribution

Suppose M(0) ≥ 1, the branch is positive, and the coupling in units
3π/α is weak enough throughout 0 ≤ x ≤ 1. The same proof works in
units M(0) = 1 and in units M(1) = 1. No differentiability at x = 0
or at the threshold x = 1 is required.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {L x : ℝ} {W H M J : ℝ → ℝ}

theorem screen_weight_range (hw : 1 ≤ W x) (hh : H x ∈ Icc 0 1) :
    screenWeight W H x ∈ Icc 0 (2.25 / W x) := by
  have hp : 0 < W x := by linarith
  unfold screenWeight
  refine ⟨div_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (hh.2.trans hw))) (sq_nonneg _), ?_⟩
  field_simp
  linarith [hh.1]

theorem screen_flux_pos (hl : 0 < L) (cj : ContinuousOn J (Icc 0 L))
    (dj : ∀ x ∈ Ioo 0 L, HasDerivAt J (x * M x / (x + M x ^ 2)) x)
    (hm : ∀ x ∈ Ioo 0 L, 0 < M x) (h0 : J 0 = 0) : 0 < J L := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope J _ hl cj dj
  have ht' := ht.1
  have hp := hm _ ht
  rw [h0, sub_zero, sub_zero] at he
  rw [eq_div_iff hl.ne'] at he
  rw [← he]
  positivity

theorem screen_ir (cm : ContinuousOn M (Icc 0 1)) (cj : ContinuousOn J (Icc 0 1))
    (dm : ∀ x ∈ Ioo 0 1, HasDerivAt M (-screenWeight W H x * J x / x ^ 2) x)
    (dj : ∀ x ∈ Ioo 0 1, HasDerivAt J (x * M x / (x + M x ^ 2)) x)
    (hm : ∀ x ∈ Icc 0 1, 0 < M x) (h0 : J 0 = 0) (hn : 1 ≤ M 0)
    (hw : ∀ x ∈ Icc 0 1, 50 ≤ W x) (hh : ∀ x ∈ Ioo 0 1, H x ∈ Icc 0 1) :
    0.95 ≤ M 1 ∧ 0 < J 1 ∧ 2.25 * J 1 ≤ 0.05 * W 1 * M 1 ∧ M 1 ≤ M 0 ∧
      J 1 ≤ M 1 := by
  have hb (x : ℝ) (hx : x ∈ Ioo 0 1) : screenWeight W H x ∈ Icc 0 0.045 := by
    have hu := hw _ (Ioo_subset_Icc_self hx)
    have he := screen_weight_range (by linarith : 1 ≤ W x) (hh x hx)
    refine ⟨he.1, he.2.trans ?_⟩
    rw [div_le_iff₀ (show 0 < W x by linarith)]
    linarith
  have jp (x : ℝ) (hx : x ∈ Ioc 0 1) : 0 < J x :=
    screen_flux_pos hx.1 (cj.mono (Icc_subset_Icc_right hx.2))
      (fun t ht => dj t ⟨ht.1, ht.2.trans_le hx.2⟩)
      (fun t ht => hm t ⟨ht.1.le, ht.2.le.trans hx.2⟩) h0
  have ha : MonotoneOn (fun x => x ^ 2 / 2 - M x * J x) (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x =>
      x - (-screenWeight W H x * J x / x ^ 2 * J x + M x *
        (x * M x / (x + M x ^ 2)))) (convex_Icc _ _)
    · exact ((continuousOn_id.pow 2).div_const 2).sub (cm.mul cj)
    · rw [interior_Icc]
      intro x hx
      apply HasDerivAt.hasDerivWithinAt
      have dx : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x :=
        (((hasDerivAt_id' x).fun_pow 2).div_const 2).congr_deriv (by norm_num)
      exact dx.sub ((dm x hx).fun_mul (dj x hx))
    · rw [interior_Icc]
      intro x hx
      have hp := hx.1
      have hi := (hb x hx).1
      have hj := jp _ (Ioo_subset_Ioc_self hx)
      have h1 : -screenWeight W H x * J x / x ^ 2 * J x ≤ 0 := by
        rw [neg_mul, neg_div, neg_mul]
        exact neg_nonpos.mpr (by positivity)
      have h2 : M x * (x * M x / (x + M x ^ 2)) ≤ x := by
        have hd : 0 < x + M x ^ 2 := by positivity
        field_simp
        nlinarith
      linarith
  have hv (x : ℝ) (hx : x ∈ Icc 0 1) : M x * J x ≤ x ^ 2 / 2 := by
    have e := ha (left_mem_Icc.mpr zero_le_one) hx hx.1
    dsimp only at e
    rw [h0] at e
    linarith
  obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope (fun x => M x ^ 2)
    (fun x => 2 * M x * (-screenWeight W H x * J x / x ^ 2)) zero_lt_one
    (cm.pow 2) (fun x hx => ((dm _ hx).fun_pow 2).congr_deriv (by norm_num))
  rw [sub_zero, div_one] at he
  have hp := hr.1
  have hs := hb _ hr
  field_simp at he
  have hu : 0.95 ≤ M 1 := by
    have hg : -(0.045 : ℝ) ≤ M 1 ^ 2 - M 0 ^ 2 := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
      linarith [mul_le_mul_of_nonneg_left (hv r (Ioo_subset_Icc_self hr)) hs.1,
        mul_le_mul_of_nonneg_right hs.2 (sq_nonneg r)]
    nlinarith [hm 1 (right_mem_Icc.mpr zero_le_one)]
  have hj := jp 1 ⟨zero_lt_one, le_rfl⟩
  refine ⟨hu, hj, ?_, ?_, ?_⟩
  · have hw' := hw 1 (right_mem_Icc.mpr zero_le_one)
    nlinarith [hv 1 (right_mem_Icc.mpr zero_le_one), mul_nonneg (sub_nonneg.mpr hu) hj.le]
  · obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope M _ zero_lt_one cm dm
    rw [sub_zero, div_one] at e
    have h := (hb x hx).1
    have hj' := jp _ (Ioo_subset_Ioc_self hx)
    rw [neg_mul, neg_div] at e
    linarith [show 0 ≤ screenWeight W H x * J x / x ^ 2 by positivity]
  · nlinarith [hv 1 (right_mem_Icc.mpr zero_le_one), mul_nonneg (sub_nonneg.mpr hu) hj.le]

end Zitter.MassScale
