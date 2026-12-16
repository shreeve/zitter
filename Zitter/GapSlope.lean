/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GapCrossing

/-!
# A logarithmic slope must run out of room

For a positive, decreasing mass profile the logarithmic slope
w = -x M'/M is nonnegative. With positive source at the top,
w is still less than one there. A sufficiently long interval at
supercritical effective coupling makes this impossible.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {a L B R d x : ℝ} {M P : ℝ → ℝ}

/-- The log-momentum equation for the negative logarithmic slope,
including the full nonlinear denominator. -/
theorem LadderGap.slope_deriv (h : LadderGap (fun _ => a) L B M P)
    (hx : x ∈ Ioo 0 L) (hm : 0 < M x) :
    HasDerivAt (fun t => -P t / (t * M t))
      (((-P x / (x * M x) - 1 / 2) ^ 2 - 1 / 4 + a * x / (x + M x ^ 2)) / x) x := by
  have hp := hx.1
  have hd : 0 < x + M x ^ 2 := by positivity
  refine ((h.dp x hx).neg.fun_div
    ((hasDerivAt_id' x).fun_mul (h.dm x hx)) (mul_pos hp hm).ne').congr_deriv ?_
  dsimp
  field_simp
  ring

/-- A logarithmic interval of length at least 1/d cannot sustain
both a positive mass and a positive source if the effective coefficient
stays at or above 1/4+d. -/
theorem LadderGap.band_limit (h : LadderGap (fun _ => a) L B M P) (ha : 0 ≤ a)
    (hm : ∀ t ∈ Icc 0 L, 0 < M t) (hb : 0 < B)
    (hr : R ∈ Ioc 0 L)
    (hc : ∀ t ∈ Ioo R L, 1 / 4 + d ≤ a * t / (t + M t ^ 2)) :
    d * (log L - log R) < 1 := by
  let w (t : ℝ) := -P t / (t * M t)
  let F (t : ℝ) := ((w t - 1 / 2) ^ 2 - 1 / 4 + a * t / (t + M t ^ 2)) / t - d * t⁻¹
  have hl := h.cutoff
  have sub : Icc R L ⊆ Icc 0 L := Icc_subset_Icc_left hr.1.le
  have h0 (t : ℝ) (ht : t ∈ Icc R L) := hr.1.trans_le ht.1
  have hw : MonotoneOn (fun t => w t - d * log t) (Icc R L) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := F) (convex_Icc _ _)
    · apply ContinuousOn.sub
      · exact (h.flux.mono sub).neg.div (continuousOn_id.mul (h.mass.mono sub))
          (fun t ht => (mul_pos (h0 t ht) (hm t (sub ht))).ne')
      · exact continuousOn_const.mul (continuousOn_id.log (fun t ht => (h0 t ht).ne'))
    · rw [interior_Icc]
      intro t ht
      have ht' : t ∈ Ioo 0 L := ⟨hr.1.trans ht.1, ht.2⟩
      exact ((h.slope_deriv ht' (hm t (Ioo_subset_Icc_self ht'))).sub
        ((hasDerivAt_log ht'.1.ne').const_mul d)).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      unfold F
      rw [← div_eq_mul_inv, ← sub_div]
      exact div_nonneg (by linarith [hc t ht, sq_nonneg (w t - 1 / 2)]) (hr.1.trans ht.1).le
  have hR : 0 ≤ w R := div_nonneg
    (neg_nonneg.mpr ((h.order (fun _ _ => ha) hm).1 R (Ioc_subset_Icc_self hr)))
    (mul_pos hr.1 (hm R (Ioc_subset_Icc_self hr))).le
  have hL : w L < 1 := by
    apply (div_lt_one (mul_pos hl (hm L ⟨hl.le, le_rfl⟩))).mpr
    linarith [h.uv, mul_pos hl hb]
  linarith only [hR, hL, hw ⟨le_rfl, hr.2⟩ ⟨hr.2, le_rfl⟩ hr.2]

end Zitter.MassScale
