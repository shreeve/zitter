/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenBand

/-!
# A uniform distance from the pole for screened running

The inverse coupling w is in units 3π/α. Its screening slope h
lies in [0, 1]. In the last 56 units of log squared momentum the
slope and the nonlinear mass factor f are close to one.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {w u h f z : ℝ}

theorem screen_rate_split (hw : 0 < w) :
    screenRate w h f z = (2.25 * f + h * (z * (1 - z))) / w - z * (1 - z) := by
  unfold screenRate
  field_simp
  ring

private theorem rate_upper (hu : 0 < u) (hw : u ≤ w)
    (hh : h ≤ 1) (hf : f ≤ 1) (hz : z ∈ Icc 0 1) :
    screenRate w h f z ≤ screenRate u 1 1 z := by
  rw [screen_rate_split (hu.trans_le hw), screen_rate_split hu]
  have he := mul_nonneg hz.1 (sub_nonneg.mpr hz.2)
  exact sub_le_sub (div_le_div₀ (by linarith)
    (by linarith [mul_le_mul_of_nonneg_right hh he]) hu hw) le_rfl

private theorem rate_lower (hw : 0 < w) (hu : u ∈ Icc 4.7 61)
    (hs : w + 0.00000000075 ≤ u) (hh : 1 - 1 / 10 ^ 12 ≤ h) (hf : 1 - 1 / 10 ^ 12 ≤ f)
    (hz : z ∈ Icc 0 1) :
    1.4 / 10 ^ 9 ≤ (screenRate w h f z - screenRate u 1 1 z) * u ^ 2 := by
  have hp : 0 < u := by linarith [hu.1]
  rw [screen_rate_split hw, screen_rate_split hp]
  let A := 2.25 * f + h * (z * (1 - z))
  let B := 2.25 * 1 + 1 * (z * (1 - z))
  have he := mul_nonneg hz.1 (sub_nonneg.mpr hz.2)
  have h2 := mul_le_mul_of_nonneg_right hh he
  have h3 : 2.24 ≤ A := by unfold A; linarith
  have h4 : -(3 / 10 ^ 12) ≤ A - B := by
    unfold A B
    linarith [sq_nonneg (z - 1 / 2)]
  have h5 : u * (A - B) + (u - w) * A ≤ (A / w - B / u) * u ^ 2 := by
    field_simp
    linarith only [mul_nonneg (sq_nonneg (u - w)) (by linarith : 0 ≤ A)]
  rw [sub_sub_sub_cancel_right]
  refine le_trans ?_ h5
  have h6 := mul_le_mul (show 0.00000000075 ≤ u - w by linarith) h3 (by norm_num)
    (by linarith)
  linarith [hu.2, mul_le_mul_of_nonneg_left h4 hp.le]

private theorem rate_upper_late (hu : 4.7 ≤ u) (hs : u + 0.000000001 ≤ w)
    (hh : h ≤ 1) (hf : f ≤ 1) (hz : z ∈ Icc 0 1) :
    1 / 10 ^ 9 ≤ (screenRate u 1 1 z - screenRate w h f z) * u ^ 2 := by
  have hp : 0 < u := by linarith
  have ha : 0 < u + 0.000000001 := by linarith
  have hi := rate_upper ha hs hh hf hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sub_le_sub_left hi _) (sq_nonneg u))
  rw [screen_rate_split hp, screen_rate_split ha, sub_sub_sub_cancel_right]
  field_simp
  linarith only [hu, mul_nonneg hp.le (mul_nonneg hz.1 (sub_nonneg.mpr hz.2))]

theorem low_screen {T k W : ℝ} (hk : k ≤ 1) (hW : 1 ≤ W)
    (hs : screenRate W 1 1 k ≤ 0) {z w h f : ℝ → ℝ}
    (cz : ContinuousOn z (Icc 0 T))
    (dz : ∀ t ∈ Ioo 0 T, HasDerivAt z (screenRate (w t) (h t) (f t) (z t)) t)
    (hz : ∀ t ∈ Icc 0 T, z t ∈ Icc 0 1) (h0 : z 0 ≤ k)
    (hw : ∀ t ∈ Icc 0 T, W ≤ w t)
    (hh : ∀ t ∈ Ioo 0 T, h t ≤ 1) (hf : ∀ t ∈ Ioo 0 T, f t ≤ 1) :
    ∀ t ∈ Icc 0 T, z t ≤ k := by
  intro t ht
  by_contra! h'
  have h1 : ∀ x ∈ Ioo 0 t, 0 < z x - k →
      screenRate (w x) (h x) (f x) (z x) ≤ 2 * (z x - k) := by
    intro x hx hp
    have ho : x ∈ Ioo 0 T := ⟨hx.1, hx.2.trans_le ht.2⟩
    have hc := Ioo_subset_Icc_self ho
    have hu := rate_upper (by linarith : 0 < W) (hw x hc) (hh x ho) (hf x ho) (hz x hc)
    have hv := screen_diff (w := W) (h := 1) (f := 1) (y := z x) (z := k)
    have hb : (W - 1) / W * (z x + k - 1) ≤ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 < W by linarith)]
      linarith [mul_le_mul_of_nonneg_left (show z x + k - 1 ≤ 1 by linarith only [hk, (hz x hc).2])
        (show 0 ≤ W - 1 by linarith)]
    linarith [mul_le_mul_of_nonneg_right hb hp.le]
  have he := screen_positive (D := fun x => z x - k)
    ((cz.mono (Icc_subset_Icc_right ht.2)).sub continuousOn_const)
    (fun x hx => (dz x ⟨hx.1, hx.2.trans_le ht.2⟩).sub_const _) h1
    (sub_pos.mpr h') 0 (left_mem_Icc.mpr ht.1)
  linarith

/-- The ultraviolet inverse coupling at zero bare source is
confined to a window of width below 2.3 billionths. No replacement of the
nonlinear threshold f by one is required. -/
theorem screen_distance_bounds {T : ℝ} {z w h f : ℝ → ℝ}
    (ht : 56 ≤ T) (cw : ContinuousOn w (Icc 0 T))
    (dw : ∀ t ∈ Ioo 0 T, HasDerivAt w (-h t) t)
    (cz : ContinuousOn z (Icc 0 T))
    (dz : ∀ t ∈ Ioo 0 T, HasDerivAt z (screenRate (w t) (h t) (f t) (z t)) t)
    (hz : ∀ t ∈ Icc 0 T, z t ∈ Icc 0 1)
    (h0 : z 0 ≤ 0.05) (hw : 0 < w T)
    (hh : ∀ t ∈ Ioo 0 T, h t ∈ Icc 0 1) (hf : ∀ t ∈ Ioo 0 T, f t ≤ 1)
    (hl : ∀ t ∈ Ioo (T - 56) T, 1 - 1 / 10 ^ 12 ≤ h t ∧ 1 - 1 / 10 ^ 12 ≤ f t) :
    4.71348682572 < w T ∧ (z T = 1 → w T < 4.713486828) := by
  have h1 : 0 ≤ T - 56 := by linarith
  have h2 : Icc (T - 56) T ⊆ Icc 0 T := Icc_subset_Icc_left h1
  have h3 : Ioo (T - 56) T ⊆ Ioo 0 T := Ioo_subset_Ioo_left h1
  have ha : AntitoneOn w (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => -h t) (convex_Icc _ _) cw
    · rw [interior_Icc]
      exact fun t hx => (dw t hx).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun t hx => neg_nonpos.mpr (hh t hx).1
  have h4 (t : ℝ) (hx : t ∈ Ico (T - 56) T) :
      w T + (T - t) - 0.0000000001 ≤ w t ∧ w t ≤ w T + (T - t) := by
    obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope w (fun x => -h x) hx.2
      (cw.mono (Icc_subset_Icc_left (h1.trans hx.1)))
      (fun _ hy => dw _ ⟨(h1.trans hx.1).trans_lt hy.1, hy.2⟩)
    have hr' : r ∈ Ioo (T - 56) T := ⟨hx.1.trans_lt hr.1, hr.2⟩
    rw [eq_div_iff (sub_ne_zero.mpr hx.2.ne')] at he
    have hp := sub_nonneg.mpr hx.2.le
    constructor
    · linarith [hx.1, mul_le_mul_of_nonneg_right (hl _ hr').1 hp]
    · linarith [mul_le_mul_of_nonneg_right (hh _ (h3 hr')).2 hp]
  have h5 : 19.9 ≤ w (T - 20) := by
    linarith [(h4 (T - 20) ⟨by linarith, by linarith⟩).1]
  have he (t : ℝ) (hx : t ∈ Icc (T - 56) (T - 20)) : z t ≤ 0.14 := by
    have h6 : Icc 0 (T - 20) ⊆ Icc 0 T := Icc_subset_Icc_right (by linarith)
    have h7 : Ioo 0 (T - 20) ⊆ Ioo 0 T := Ioo_subset_Ioo_right (by linarith)
    exact low_screen (k := 0.14) (W := 19.9) (by norm_num) (by norm_num)
      (by norm_num [screenRate]) (cz.mono h6) (fun x hy => dz x (h7 hy))
      (fun x hy => hz x (h6 hy)) (by linarith)
      (fun x hy => h5.trans (ha (h6 hy) ⟨by linarith, by linarith⟩ hy.2))
      (fun x hy => (hh x (h7 hy)).2) (fun x hy => hf x (h7 hy))
      t ⟨h1.trans hx.1, hx.2⟩
  constructor
  · by_contra! e
    have h8 := screen_lower (cz.mono h2) (fun x hy => dz x (h3 hy))
      (fun x hy => hz x (h2 hy)) he (by
        intro t hx
        have hy := h2 (Ioo_subset_Icc_self hx)
        exact rate_lower (hw.trans_le (ha hy ⟨by linarith, le_rfl⟩ hy.2))
          (by constructor <;> linarith [hx.1, hx.2])
          (by linarith [(h4 _ ⟨hx.1.le, hx.2⟩).2]) (hl _ hx).1 (hl _ hx).2 (hz t hy))
    exact h8.not_ge (hz T ⟨by linarith, le_rfl⟩).2
  · intro hT
    by_contra! e
    have hstart : z (T - 56) ≤ 0.05 := by
      have h6 : Icc 0 (T - 56) ⊆ Icc 0 T := Icc_subset_Icc_right (by linarith)
      have h7 : Ioo 0 (T - 56) ⊆ Ioo 0 T := Ioo_subset_Ioo_right (by linarith)
      have h9 : 55.9 ≤ w (T - 56) := by
        linarith [(h4 (T - 56) ⟨le_rfl, by linarith⟩).1]
      exact low_screen (k := 0.05) (W := 55.9) (by norm_num) (by norm_num)
        (by norm_num [screenRate]) (cz.mono h6) (fun x hy => dz x (h7 hy))
        (fun x hy => hz x (h6 hy)) h0
        (fun x hy => h9.trans (ha (h6 hy) ⟨h1, by linarith⟩ hy.2))
        (fun x hy => (hh x (h7 hy)).2) (fun x hy => hf x (h7 hy))
        _ (right_mem_Icc.mpr h1)
    have h8 := screen_upper (cz.mono h2) (fun x hy => dz x (h3 hy))
      (fun x hy => hz x (h2 hy)) he hstart (by
        intro t hx
        exact rate_upper_late (by linarith [hx.2])
          (by linarith [(h4 _ ⟨hx.1.le, hx.2⟩).1]) (hh _ (h3 hx)).2 (hf _ (h3 hx))
          (hz t (h2 (Ioo_subset_Icc_self hx))))
    linarith

/-- Convert the inverse-coupling bounds to nine decimal places, allowing up to
one trillionth of extra inverse coupling at the cutoff. -/
theorem screen_nine_places (hw : w ∈ Icc 4.71348682572 4.713486828001) :
    3 * π / w ∈ Ioo 1.9995341675 1.9995341685 := by
  have hp : 0 < w := by linarith [hw.1]
  constructor
  · rw [lt_div_iff₀ hp]
    linarith [hw.2, pi_gt_d20]
  · rw [div_lt_iff₀ hp]
    linarith [hw.1, pi_lt_d20]

end Zitter.MassScale
