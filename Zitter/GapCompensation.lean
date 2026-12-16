/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GapTangent
import Zitter.PhaseDelay

/-!
# A compulsory delay near the crossing

For 0 ≤ w ≤ 1/2 the derivative of the phase is at most
the derivative of log(x+M²). On the first factor of 64 in
squared momentum the difference from log x is appreciable.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {k a u L B x m w : ℝ} {M P : ℝ → ℝ}

private theorem early_rate (hk : 0 < k) (ha : a = 1 / 4 + k ^ 2)
    (ha' : a ≤ 13 / 50) (hx : 0 < x) (hm : 0 < m) (hw : w ∈ Icc 0 (1 / 2)) :
    (1 - a * (m ^ 2 / (x + m ^ 2)) * (1 / ((w - 1 / 2) ^ 2 + k ^ 2))) / x -
      (1 + 2 * m * (-w * m / x)) / (x + m ^ 2) ≤ 0 := by
  have hd : 0 < (w - 1 / 2) ^ 2 + k ^ 2 := by positivity
  have he : 0 < x + m ^ 2 := by positivity
  have h1 : 0 ≤ a - (1 + 2 * w) * ((w - 1 / 2) ^ 2 + k ^ 2) := by
    have h2 := mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hw.2)
    have h3 := mul_le_mul_of_nonneg_right ha' hw.1
    nlinarith [congrArg (w * ·) ha, hw.1]
  rw [sub_nonpos]
  field_simp
  linarith only [mul_nonneg h1 (sq_nonneg m)]

/-- The phase at 64u, with u the squared mass crossing. It uses
only the slope at u and an upper bound on the phase advance. -/
theorem LadderGap.early_delay (h : LadderGap (fun _ => a) L B M P)
    (hk : 0 < k) (hk' : k ≤ 1 / 10) (ha : a = 1 / 4 + k ^ 2)
    (hm : ∀ t ∈ Icc 0 L, 0 < M t)
    (hu : 0 < u) (he : M u ^ 2 = u) (hl : 64 * u ≤ L)
    (cy : ContinuousOn (fun t => gapPhase k (-P t / (t * M t))) (Icc u L))
    (had : ∀ x ∈ Icc u L, gapPhase k (-P x / (x * M x)) ≤ 121 / 50 + (log x - log u)) :
    gapPhase k (-P (64 * u) / (64 * u * M (64 * u))) ≤ log (64 * u) - log u + 7 / 4 := by
  let R := 64 * u
  let w (x : ℝ) := -P x / (x * M x)
  let Y (x : ℝ) := gapPhase k (w x)
  let H (x : ℝ) := Y x - log (x + M x ^ 2)
  let F (x : ℝ) := (1 - a * (M x ^ 2 / (x + M x ^ 2)) * (1 / ((w x - 1 / 2) ^ 2 + k ^ 2))) / x -
      (1 + 2 * M x * (-w x * M x / x)) / (x + M x ^ 2)
  have hr : 0 < R := by unfold R; positivity
  have hr' : u ≤ R := by unfold R; linarith
  have hsub : Icc u R ⊆ Icc u L := Icc_subset_Icc_right hl
  have sub : Icc u R ⊆ Icc 0 L := Icc_subset_Icc hu.le hl
  have heR : log R ≤ 6 + log u := by
    unfold R
    rw [log_mul (by norm_num) hu.ne', show (64 : ℝ) = 2 ^ 6 by norm_num, log_pow]
    push_cast
    linarith [log_two_lt_d9]
  have ha' : 0 < a := by rw [ha]; positivity
  have hb : a ≤ 13 / 50 := by nlinarith
  have ho := h.order (fun _ _ => ha'.le) hm
  have hw (x : ℝ) (hx : x ∈ Icc u R) : w x ∈ Icc 0 (1 / 2) := by
    have hp := hu.trans_le hx.1
    have hm' := hm x (sub hx)
    refine ⟨div_nonneg (neg_nonneg.mpr (ho.1 x (sub hx))) (by positivity), ?_⟩
    by_contra! hgt
    have hz := arctan_nonneg.mpr (div_nonneg (sub_nonneg.mpr hgt.le) hk.le)
    have hh : (arctan ((w x - 1 / 2) / k) + π / 2) / k ≤ 9 :=
      le_trans (had x (hsub hx)) (by linarith [log_le_log hp hx.2])
    rw [div_le_iff₀ hk] at hh
    linarith [pi_gt_d2]
  have hh : AntitoneOn H (Icc u R) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := F) (convex_Icc _ _)
    · apply (cy.mono hsub).sub
      apply (continuousOn_id.add ((h.mass.mono sub).pow 2)).log
      intro t ht
      exact (add_pos_of_pos_of_nonneg (hu.trans_le ht.1) (sq_nonneg _)).ne'
    · rw [interior_Icc]
      intro t ht
      have ht' : t ∈ Ioo 0 L := ⟨hu.trans ht.1, ht.2.trans_le hl⟩
      have hp := ht'.1
      have hm' := hm t (Ioo_subset_Icc_self ht')
      have d := h.phase_deriv hk ha ht' hm'
      have dm : HasDerivAt M (-w t * M t / t) t := by
        refine (h.dm t ht').congr_deriv ?_
        unfold w
        field_simp
      have hd := ((hasDerivAt_id' t).add (dm.fun_pow 2)).log (by dsimp; positivity)
      apply HasDerivAt.hasDerivWithinAt
      refine (d.sub hd).congr_deriv ?_
      simp [F, w]
    · rw [interior_Icc]
      intro t ht
      exact early_rate hk ha hb (hu.trans ht.1) (hm t (sub (Ioo_subset_Icc_self ht)))
        (hw t (Ioo_subset_Icc_self ht))
  have hu' : u ∈ Icc u R := ⟨le_rfl, hr'⟩
  have hR : R ∈ Icc u R := ⟨hr', le_rfl⟩
  have hx := hh hu' hR hr'
  have hmR : M R ^ 2 ≤ u := by nlinarith [hm R (sub hR), ho.2 (sub hu') (sub hR) hr']
  have hlog : log (R + M R ^ 2) ≤ log R + 1 / 64 := by
    have e := log_le_sub_one_of_pos (by positivity : 0 < (R + M R ^ 2) / R)
    rw [log_div (by positivity) hr.ne'] at e
    have hv : (R + M R ^ 2) / R ≤ 65 / 64 := by
      rw [div_le_iff₀ hr]
      unfold R
      linarith
    linarith
  have hs : Y u ≤ 121 / 50+ (log u - log u) := had u (hsub hu')
  unfold H at hx
  rw [he, ← two_mul, log_mul (by norm_num) hu.ne'] at hx
  change Y R ≤ log R - log u + 7 / 4
  linarith only [hx, hlog, hs, log_two_gt_d9]

end Zitter.MassScale
