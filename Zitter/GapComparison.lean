/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Mathlib

/-!
# How much can a finite band amplify a mass source?

In squared momentum x let D be a difference of mass functions and P = x²D'.
Only a one-sided derivative inequality for the flux P is needed. Completing
a square gives monotonicity even for signed solutions and at the endpoint
of the allowed coupling range.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

private theorem gap_form {D P F : ℝ → ℝ} {b L : ℝ}
    (hd : ContinuousOn D (Icc 0 L)) (hp : ContinuousOn P (Icc 0 L))
    (h0 : P 0 = 0)
    (dd : ∀ x ∈ Ioo 0 L, HasDerivAt D (P x / x ^ 2) x)
    (dp : ∀ x ∈ Ioo 0 L, HasDerivAt P (F x) x)
    (hf : ∀ x ∈ Ioo 0 L, 0 ≤ F x * D x + b * (1 - b) * D x ^ 2)
    (x : ℝ) (hx : x ∈ Icc 0 L) : 0 ≤ P x * D x + b * x * D x ^ 2 := by
  let H (t : ℝ) := P t * D t + b * t * D t ^ 2
  let H' (t : ℝ) := (P t / t + b * D t) ^ 2 + (F t * D t + b * (1 - b) * D t ^ 2)
  have dh (t : ℝ) (ht : t ∈ Ioo 0 L) : HasDerivAt H (H' t) t := by
    have hn := ht.1.ne'
    have h := dd t ht
    refine (((dp t ht).fun_mul h).add
      (((hasDerivAt_id' t).const_mul b).fun_mul (h.fun_pow 2))).congr_deriv ?_
    dsimp [H']
    field_simp
    ring
  have hm : MonotoneOn H (Icc 0 L) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := H') (convex_Icc _ _)
    · exact (hp.mul hd).add ((continuousOn_const.mul continuousOn_id).mul (hd.pow 2))
    · rw [interior_Icc]
      exact fun t ht => (dh t ht).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun t ht => add_nonneg (sq_nonneg _) (hf t ht)
  have hstart : H 0 = 0 := by simp [H, h0]
  exact hstart ▸ hm ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1

/-- A finite interval, regular infrared flux and the Robin source B at L.
The one-sided bound on F = P' controls amplification at every scale.
No positivity or absence of nodes is assumed of D. -/
theorem gap_comparison {D P F : ℝ → ℝ} {b L B : ℝ}
    (hl : 0 < L) (hb : 0 ≤ b) (hb' : b < 1)
    (hd : ContinuousOn D (Icc 0 L)) (hp : ContinuousOn P (Icc 0 L))
    (h0 : P 0 = 0) (hu : P L + L * D L = L * B)
    (dd : ∀ x ∈ Ioo 0 L, HasDerivAt D (P x / x ^ 2) x)
    (dp : ∀ x ∈ Ioo 0 L, HasDerivAt P (F x) x)
    (hf : ∀ x ∈ Ioo 0 L, 0 ≤ F x * D x + b * (1 - b) * D x ^ 2)
    (x : ℝ) (hx : x ∈ Icc 0 L) :
    (1 - b) * x ^ b * |D x| ≤ L ^ b * |B| := by
  have form := gap_form hd hp h0 dd dp hf
  have htop : (1 - b) * |D L| ≤ |B| := by
    by_cases hz : D L = 0
    · simp [hz]
    apply le_of_mul_le_mul_right _ (abs_pos.mpr hz)
    rw [mul_assoc, ← sq, sq_abs, ← abs_mul]
    refine le_trans ?_ (le_abs_self _)
    apply le_of_mul_le_mul_left _ hl
    linarith only [form L ⟨hl.le, le_rfl⟩, congrArg (· * D L) hu]
  let W (t : ℝ) := (t ^ b * D t) ^ 2
  let W' (t : ℝ) := 2 * (t ^ b) ^ 2 / t ^ 2 * (P t * D t + b * t * D t ^ 2)
  have dw (t : ℝ) (ht : t ∈ Ioo 0 L) : HasDerivAt W (W' t) t := by
    have hn := ht.1.ne'
    have dr := (hasDerivAt_id' t).rpow_const (p := b) (Or.inl hn)
    refine ((dr.fun_mul (dd t ht)).fun_pow 2).congr_deriv ?_
    dsimp [W']
    rw [rpow_sub_one hn]
    field_simp
    ring
  have hm : MonotoneOn W (Icc 0 L) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := W') (convex_Icc _ _)
    · exact ((continuous_rpow_const hb).continuousOn.mul hd).pow 2
    · rw [interior_Icc]
      exact fun t ht => (dw t ht).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun t ht => mul_nonneg (by positivity) (form t (Ioo_subset_Icc_self ht))
  have hw := sq_le_sq.mp (hm hx ⟨hl.le, le_rfl⟩ hx.2)
  rw [abs_mul, abs_mul, abs_of_nonneg (rpow_nonneg hx.1 _),
    abs_of_nonneg (rpow_nonneg hl.le _)] at hw
  calc
    _ = (1 - b) * (x ^ b * |D x|) := mul_assoc _ _ _
    _ ≤ (1 - b) * (L ^ b * |D L|) := mul_le_mul_of_nonneg_left hw (by linarith)
    _ = L ^ b * ((1 - b) * |D L|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htop (by positivity)

end Zitter.MassScale
