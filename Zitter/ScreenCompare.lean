/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Mathlib

/-!
# Two differential comparisons for a running interaction

A one-sided bound at positive differences suffices. This lets the
estimates work at the endpoints of a band with no endpoint derivative.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {D F : ℝ → ℝ} {a b : ℝ}

private theorem weighted_compare (h : a ≤ b) (c k : ℝ)
    (hc : ContinuousOn D (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt D (F t) t)
    (hf : ∀ t ∈ Ioo a b, F t + c * (D t + k) ≤ 0) :
    exp (c * (b - a)) * (D b + k) ≤ D a + k := by
  let f (t : ℝ) := exp (c * (t - a)) * (D t + k)
  have h1 : AntitoneOn f (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t =>
      exp (c * (t - a)) * (F t + c * (D t + k))) (convex_Icc _ _)
    · exact ContinuousOn.mul (by fun_prop) (hc.add continuousOn_const)
    · rw [interior_Icc]
      intro t ht
      have he := (((hasDerivAt_id' t).sub_const a).const_mul c).exp
      apply HasDerivAt.hasDerivWithinAt
      refine (he.fun_mul ((hd t ht).add_const k)).congr_deriv ?_
      ring
    · rw [interior_Icc]
      exact fun t ht => mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (hf t ht)
  simpa [f] using h1 (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

/-- Once a positive difference has a linear growth bound,
a strictly positive final difference had to stay positive. -/
theorem screen_positive (hc : ContinuousOn D (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt D (F t) t)
    (hf : ∀ t ∈ Ioo a b, 0 < D t → F t ≤ 2 * D t)
    (hb : 0 < D b) (t : ℝ) (ht : t ∈ Icc a b) : 0 < D t := by
  by_contra! h
  have hk : IsCompact {x ∈ Icc a b | D x ≤ 0} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le hc continuousOn_const)
      (fun _ hx => hx.1)
  obtain ⟨r, ⟨hr, he⟩, hs⟩ := hk.exists_isGreatest ⟨t, ht, h⟩
  have h1 := weighted_compare hr.2 (-2) 0 (hc.mono (Icc_subset_Icc_left hr.1))
    (fun x hx => hd x ⟨hr.1.trans_lt hx.1, hx.2⟩) (by
      intro x hx
      have hh : x ∈ Ioo a b := ⟨hr.1.trans_lt hx.1, hx.2⟩
      have hp : 0 < D x :=
        lt_of_not_ge (fun hle => hx.1.not_ge (hs ⟨Ioo_subset_Icc_self hh, hle⟩))
      linarith [hf x hh hp])
  linarith [mul_pos (exp_pos (-2 * (b - r))) hb]

/-- A small fixed derivative margin over the first 36 log units
is enough to eliminate an initial discrepancy of at most 0.05.
The interval has length 56 in the log of squared momentum. -/
theorem screen_forget {T : ℝ} (hc : ContinuousOn D (Icc (T - 56) T))
    (hd : ∀ t ∈ Ioo (T - 56) T, HasDerivAt D (F t) t)
    (hf : ∀ t ∈ Ioo (T - 56) T, 0 < D t → F t ≤ 2 * D t)
    (hu : D (T - 56) ≤ 0.05)
    (he : ∀ t ∈ Ioo (T - 56) (T - 20), 0 < D t → F t ≤ -0.725 * D t - 2.5 / 10 ^ 13) :
    D T ≤ 0 := by
  by_contra! h
  have hp := screen_positive hc hd hf h
  have hh := weighted_compare (show T - 56 ≤ T - 20 by linarith) 0.725 (2.5 / 10 ^ 13)
    (hc.mono (Icc_subset_Icc_right (show T - 20 ≤ T by linarith)))
    (fun x hx => hd x ⟨hx.1, by linarith [hx.2]⟩)
    (fun x hx => by
      have htt : x ∈ Icc (T - 56) T := ⟨hx.1.le, by linarith [hx.2]⟩
      linarith [he x hx (hp x htt)])
  rw [show 0.725 * (T - 20 - (T - 56)) = 26.1 by ring] at hh
  have hx : (2.1 : ℝ) * 10 ^ 11 ≤ exp 26.1 := by
    calc
      _ ≤ (2.718 : ℝ) ^ 26 * (0.1 + 1) := by norm_num
      _ ≤ (exp 1) ^ 26 * exp 0.1 := by
        apply mul_le_mul _ (add_one_le_exp _) (by norm_num) (by positivity)
        exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = exp 26.1 := by rw [← exp_natCast_mul, ← exp_add]; norm_num
  have hq := hp (T - 20) ⟨by linarith, by linarith⟩
  linarith [mul_pos (exp_pos 26.1) hq]

end Zitter.MassScale
