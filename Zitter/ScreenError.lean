/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenCompare

/-!
# A finite stability estimate in log momentum

E is the weighted difference exp(t) (u₁ - u₂). Over the earlier
interval the growth coefficient is at most 6/(N - t + 4), with
only eight log units left to control separately.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {F G : ℝ → ℝ} {N a b C : ℝ}

private theorem ceiling_rule (ha : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (G x) x)
    (he : ∀ x ∈ Ioo a b, C < F x → G x ≤ 0) (h0 : F a ≤ C) :
    F b ≤ C := by
  by_contra! bad
  have hp := screen_positive (D := fun t => F t - C)
    (hc.sub continuousOn_const) (fun x hx => (hd x hx).sub_const C)
    (fun x hx h => le_trans (he x hx (sub_pos.mp h)) (by linarith))
    (sub_pos.mpr bad) a (left_mem_Icc.mpr ha)
  exact hp.not_ge (sub_nonpos.mpr h0)

private theorem early_error (hn : 86 ≤ N) (hc : ContinuousOn F (Icc 3 (N - 8)))
    (hd : ∀ x ∈ Ioo 3 (N - 8), HasDerivAt F (G x) x)
    (he : ∀ x ∈ Ioo 3 (N - 8), 0 < F x → G x ≤ 6 / (N - x + 4) * F x + 40)
    (hf : F 3 ≤ 100) : 12 ^ 6 * F (N - 8) ≤ 50 * (N + 1) ^ 7 := by
  let r (x : ℝ) := N - x + 4
  let L := (N + 1) ^ 6
  let K (x : ℝ) := r x ^ 6 * F x - (100 + 40 * (x - 3)) * L
  have hL : 0 ≤ L := by unfold L; positivity
  have h1 : K (N - 8) ≤ 0 := by
    apply ceiling_rule (G := fun x => r x ^ 6 * G x - 6 * r x ^ 5 * F x - 40 * L)
      (by linarith : (3 : ℝ) ≤ N - 8)
    · exact (((show Continuous fun t => r t ^ 6 by unfold r; fun_prop).continuousOn).mul
        hc).sub (by fun_prop)
    · intro x hx
      have h : HasDerivAt r (-1) x := ((hasDerivAt_id' x).const_sub N).add_const 4
      have d := (((hasDerivAt_id' x).sub_const 3).const_mul 40).const_add 100
      refine ((((h.fun_pow 6).fun_mul (hd x hx)).sub (d.mul_const L))).congr_deriv ?_
      norm_num
      ring
    · intro x hx h
      have hp : 0 < r x := by unfold r; linarith [hx.2]
      have hi : 0 < F x := by
        unfold K at h
        by_contra! h'
        linarith [mul_nonpos_of_nonneg_of_nonpos (pow_pos hp 6).le h',
          mul_nonneg (show 0 ≤ 100 + 40 * (x - 3) by linarith [hx.1]) hL]
      have e : G x ≤ 6 / r x * F x + 40 := he x hx hi
      field_simp at e
      have h2 : r x ^ 6 ≤ L :=
        pow_le_pow_left₀ hp.le (by unfold r; linarith [hx.1]) _
      linarith [mul_le_mul_of_nonneg_left e (pow_pos hp 5).le]
    · unfold K
      rw [show r 3 = N + 1 by unfold r; ring]
      unfold L
      linarith [mul_le_mul_of_nonneg_left hf (show 0 ≤ (N + 1) ^ 6 by positivity)]
  unfold K at h1
  rw [show r (N - 8) = 12 by unfold r; ring] at h1
  unfold L at h1 hL
  linarith [mul_nonneg (by linarith : 0 ≤ N + 1) hL]

private theorem late_error (hn : 86 ≤ N) (hc : ContinuousOn F (Icc (N - 8) N))
    (hd : ∀ x ∈ Ioo (N - 8) N, HasDerivAt F (G x) x)
    (he : ∀ x ∈ Ioo (N - 8) N, 0 < F x → G x ≤ 2 * F x + 40)
    (hf : 12 ^ 6 * F (N - 8) ≤ 50 * (N + 1) ^ 7) :
    F N ≤ 300 * (N + 1) ^ 7 := by
  let r (x : ℝ) := 2 * (N - x)
  let K (x : ℝ) := exp (r x) * (F x + 20)
  have hx : exp 16 ≤ 10 ^ 7 := by
    calc
      exp 16 = (exp 1) ^ 16 := by rw [← exp_natCast_mul]; norm_num
      _ ≤ (2.72 : ℝ) ^ 16 := pow_le_pow_left₀ (by positivity) (by linarith [exp_one_lt_d9]) _
      _ ≤ _ := by norm_num
  have hp : 87 ^ 7 ≤ (N + 1) ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hh : K N ≤ 300 * (N + 1) ^ 7 := by
    apply ceiling_rule (G := fun x => exp (r x) * (G x - 2 * (F x + 20)))
      (by linarith : N - 8 ≤ N)
    · exact ContinuousOn.mul (by unfold r; fun_prop) (hc.add continuousOn_const)
    · intro x hx'
      have dr : HasDerivAt r (-2) x :=
        (((hasDerivAt_id' x).const_sub N).const_mul 2).congr_deriv (by norm_num)
      refine (dr.exp.fun_mul ((hd x hx').add_const 20)).congr_deriv ?_
      ring
    · intro x ht h
      have h1 : exp (r x) ≤ 10 ^ 7 :=
        (exp_le_exp.mpr (by unfold r; linarith [ht.1] : r x ≤ 16)).trans hx
      have h2 : 0 < F x := by
        unfold K at h
        by_contra! h'
        linarith [mul_nonpos_of_nonneg_of_nonpos (exp_pos (r x)).le h']
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith [he x ht h2])
    · unfold K
      rw [show r (N - 8) = 16 by unfold r; ring]
      have hu : F (N - 8) + 20 ≤ 60 * (N + 1) ^ 7 / 12 ^ 6 := by linarith
      have hn' : 0 ≤ N + 1 := by linarith
      exact (mul_le_mul_of_nonneg_left hu (exp_pos 16).le).trans (by
        linarith [mul_le_mul_of_nonneg_right hx (pow_nonneg hn' 7)])
  unfold K r at hh
  rw [sub_self, mul_zero, exp_zero, one_mul] at hh
  linarith

/-- The weighted difference has polynomial growth, with no differentiability
endpoint assumptions. Only derivatives at positive differences matter. -/
theorem screen_error (hn : 86 ≤ N) (hc : ContinuousOn F (Icc 3 N))
    (hd : ∀ x ∈ Ioo 3 N, HasDerivAt F (G x) x)
    (he : ∀ x ∈ Ioo 3 N, 0 < F x → G x ≤ 2 * F x + 40 ∧
      (x < N - 8 → G x ≤ 6 / (N - x + 4) * F x + 40))
    (hf : F 3 ≤ 100) : F N ≤ 300 * (N + 1) ^ 7 := by
  have h1 : 3 ≤ N - 8 := by linarith
  have h2 : N - 8 ≤ N := by linarith
  exact late_error hn (hc.mono (Icc_subset_Icc_left h1))
    (fun x ht => hd x ⟨h1.trans_lt ht.1, ht.2⟩)
    (fun x ht hp => (he x ⟨h1.trans_lt ht.1, ht.2⟩ hp).1)
    (early_error hn (hc.mono (Icc_subset_Icc_right h2))
      (fun x ht => hd x ⟨ht.1, ht.2.trans_le h2⟩)
      (fun x ht hp => (he x ⟨ht.1, ht.2.trans_le h2⟩ hp).2 ht.2) hf)

end Zitter.MassScale
