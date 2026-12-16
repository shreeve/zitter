/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GapLogProfile

/-!
# A uniform envelope for the log-coordinate tail

For positive D no larger than one, the coefficient of D in the
equation for N is at least 1/8. Integrating twice gives a bound
on D that is uniform in the distance from criticality.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {a T k : ℝ} {D N : ℝ → ℝ}

/-- Exponential decay in log coordinates for the normalized profile. -/
theorem gap_envelope (ha : 1 / 4 ≤ a)
    (cd : ContinuousOn D (Icc 0 T)) (cn : ContinuousOn N (Icc 0 T))
    (h0 : D 0 = 1)
    (hp : ∀ t ∈ Icc 0 T, D t ∈ Ioc 0 1 ∧ N t ≤ 0)
    (dd : ∀ t ∈ Ioo 0 T, HasDerivAt D (N t) t)
    (dn : ∀ t ∈ Ioo 0 T, HasDerivAt N (-N t - a * exp t * D t / (exp t + D t ^ 2)) t)
    (t : ℝ) (ht : t ∈ Icc 0 T) : D t ≤ exp ((1 - t) / 8) := by
  let b (x : ℝ) := (1 - exp (-x)) / 8
  let H (x : ℝ) := exp x * (N x + b x * D x)
  have hc : Continuous b := by unfold b; fun_prop
  have hh : AntitoneOn H (Icc 0 T) := by
    let F (x : ℝ) := exp x * ((1 / 8 - a * exp x / (exp x + D x ^ 2)) * D x + b x * N x)
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := F) (convex_Icc _ _)
      (continuous_exp.continuousOn.mul (cn.add (hc.continuousOn.mul cd)))
    · rw [interior_Icc]
      intro x hx
      have db := (((hasDerivAt_id' x).neg.exp).const_sub 1).div_const 8
      apply HasDerivAt.hasDerivWithinAt
      refine ((hasDerivAt_exp x).fun_mul
        ((dn x hx).add (db.fun_mul (dd x hx)))).congr_deriv ?_
      dsimp [F, b]
      ring
    · rw [interior_Icc]
      intro x hx
      obtain ⟨⟨hx0, hx1⟩, hx2⟩ := hp x (Ioo_subset_Icc_self hx)
      have he : 1 ≤ exp x := one_le_exp hx.1.le
      have hb : 0 ≤ b x := by
        unfold b
        exact div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith [hx.1]))) (by norm_num)
      have hf : 1 / 8 ≤ a * exp x / (exp x + D x ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right ha (exp_pos x).le]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
        (add_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hf) hx0.le)
          (mul_nonpos_of_nonneg_of_nonpos hb hx2))
  have hstart : H 0 ≤ 0 := by
    simpa [H, b] using (hp 0 ⟨le_rfl, ht.1.trans ht.2⟩).2
  have hb (x : ℝ) (hx : x ∈ Icc 0 T) : N x + b x * D x ≤ 0 :=
    nonpos_of_mul_nonpos_right ((hh ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1).trans hstart)
      (exp_pos x)
  let G (x : ℝ) := log (D x) + (x + exp (-x)) / 8
  have hg : AntitoneOn G (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => N x / D x + b x)
      (convex_Icc _ _) ((cd.log (fun x hx => (hp x hx).1.1.ne')).add (by fun_prop))
    · rw [interior_Icc]
      intro x hx
      have dx := (dd x hx).log (hp x (Ioo_subset_Icc_self hx)).1.1.ne'
      have hi := hasDerivAt_id' x
      apply HasDerivAt.hasDerivWithinAt
      refine (dx.add ((hi.add hi.neg.exp).div_const 8)).congr_deriv ?_
      dsimp [b]
      ring
    · rw [interior_Icc]
      intro x hx
      have h := Ioo_subset_Icc_self hx
      rw [← le_neg_iff_add_nonpos_right, div_le_iff₀ (hp x h).1.1]
      linarith [hb x h]
  have he := hg ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  simp only [G, h0, log_one, neg_zero, exp_zero] at he
  exact (log_le_iff_le_exp (hp t ht).1.1).mp (by linarith [exp_pos (-t)])

private theorem exp_three_eighths : exp (3 / 8) ≤ 3 / 2 := by
  rw [← pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) (by norm_num : (8 : ℕ) ≠ 0)]
  rw [← exp_natCast_mul, show (↑(8 : ℕ) : ℝ) * (3 / 8) = ↑(3 : ℕ) * 1 by norm_num, exp_natCast_mul]
  exact le_trans (pow_le_pow_left₀ (exp_pos 1).le
    (by linarith [exp_one_lt_d9] : exp 1 ≤ 2.72) 3) (by norm_num)

/-- A simple integrable majorant on the entire nonlinear remainder. -/
theorem gap_remainder {m t : ℝ} (ha : a ∈ Icc (1 / 4) (13 / 50))
    (hm : 0 < m) (he : m ≤ exp ((1 - t) / 8)) :
    exp (t / 2) * a * m ^ 3 / (exp t + m ^ 2) ≤ (39 / 100) * exp (-7 * t / 8) := by
  have hp : 0 < a := by linarith [ha.1]
  calc
    _ ≤ exp (t / 2) * (13 / 50) * exp ((1 - t) / 8) ^ 3 / exp t := by
      have hh := ha.2
      gcongr
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ = (13 / 50) * exp (3 / 8) * exp (-7 * t / 8) := by
      rw [← exp_natCast_mul]
      rw [show exp (t / 2) * (13 / 50) * exp (↑(3 : ℕ) * ((1 - t) / 8)) / exp t =
        (13 / 50) * (exp (t / 2) * exp (↑(3 : ℕ) * ((1 - t) / 8)) / exp t) by ring]
      rw [← exp_add, ← exp_sub, mul_assoc, ← exp_add]
      push_cast
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [exp_three_eighths]) (by positivity)

end Zitter.MassScale
