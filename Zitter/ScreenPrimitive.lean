/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenLinear

/-!
# Asymptotic growth of the second linear solution

Compare derivatives with exp(w) / w^(9/2). The increasing
primitive has leading coefficient one over the square of the
normalization of the positive integrated mode.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

private theorem lower_ratio {F G f g : ℝ → ℝ} {a b : ℝ}
    (hg : Tendsto G atTop atTop)
    (hd : ∀ᶠ w in atTop, HasDerivAt F (f w) w ∧ HasDerivAt G (g w) w)
    (hf : Tendsto (fun w => f w / G w) atTop (𝓝 a))
    (hh : Tendsto (fun w => g w / G w) atTop (𝓝 1))
    (hb : b < a) : ∀ᶠ w in atTop, b < F w / G w := by
  obtain ⟨v, hbv, hva⟩ := exists_between hb
  have he := hf.sub (hh.const_mul v)
  rw [mul_one] at he
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((hd.and (hg.eventually (eventually_gt_atTop 0))).and
      (he.eventually (lt_mem_nhds (sub_pos.mpr hva))))
  let H := fun w => F w - v * G w
  have h (w : ℝ) (hw : w ∈ Ici R) : HasDerivAt H (f w - v * g w) w :=
    (hR w hw).1.1.1.sub ((hR w hw).1.1.2.const_mul v)
  have hm : MonotoneOn H (Ici R) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun w => f w - v * g w)
      (convex_Ici _) (fun w hw => (h w hw).continuousAt.continuousWithinAt)
      (fun w hw => (h w (interior_subset hw)).hasDerivWithinAt)
    intro w hw
    obtain ⟨⟨_, hpos⟩, hv⟩ := hR w (interior_subset hw)
    change 0 < f w / G w - v * (g w / G w) at hv
    rw [← mul_div_assoc, ← sub_div] at hv
    rw [lt_div_iff₀ hpos, zero_mul] at hv
    exact hv.le
  have ht := ((tendsto_const_nhds (x := H R)).div_atTop hg).const_add v
  rw [add_zero] at ht
  filter_upwards [ht.eventually (lt_mem_nhds hbv), eventually_ge_atTop R] with w hv hw
  have hp := (hR w hw).1.2
  have hi := hm (mem_Ici.mpr le_rfl) hw hw
  refine hv.trans_le ?_
  change v + H R / G w ≤ F w / G w
  field_simp
  unfold H at *
  linarith

private theorem ratio_by_deriv {F G f g : ℝ → ℝ} {a : ℝ}
    (hg : Tendsto G atTop atTop)
    (hd : ∀ᶠ w in atTop, HasDerivAt F (f w) w ∧ HasDerivAt G (g w) w)
    (hf : Tendsto (fun w => f w / G w) atTop (𝓝 a))
    (hh : Tendsto (fun w => g w / G w) atTop (𝓝 1)) :
    Tendsto (fun w => F w / G w) atTop (𝓝 a) := by
  refine tendsto_order.2 ⟨fun _ hb => lower_ratio hg hd hf hh hb, ?_⟩
  intro b hb
  have hn := lower_ratio (F := fun x => - F x) (f := fun x => - f x)
    hg (hd.mono fun _ h => ⟨h.1.neg, h.2⟩) (by simpa only [neg_div] using hf.neg)
    hh (neg_lt_neg hb)
  simpa only [neg_div, neg_lt_neg_iff] using hn

theorem primitive_limit :
    Tendsto (fun w => linearPrimitive w / (exp w / w ^ (4.5 : ℝ))) atTop
      (𝓝 (1 / criticalNorm ^ 2)) := by
  refine ratio_by_deriv (g := fun w => exp w / w ^ (4.5 : ℝ) * (1 - 4.5 / w))
    (f := fun w => exp w / criticalMoment w ^ 2) (tendsto_exp_div_rpow_atTop _) ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop (4.5 : ℝ)] with w hw
    have hp : 0 < w := by linarith
    refine ⟨primitive_deriv hw, ?_⟩
    refine ((hasDerivAt_exp w).fun_div (Real.hasDerivAt_rpow_const
      (p := 4.5) (Or.inl hp.ne')) (by positivity)).congr_deriv ?_
    rw [Real.rpow_sub_one hp.ne']
    field_simp
  · have hl := (tendsto_const_nhds (x := (1 : ℝ))).div
      (critical_moment_limit.pow 2) (sq_pos_of_pos critical_norm_pos).ne'
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop (4.5 : ℝ)] with w hw
    have hp : 0 < w := by linarith
    have ha := critical_moment_pos hw
    have ht := critical_power_pos hp
    have he : w ^ (4.5 : ℝ) = criticalPower w ^ 2 := by
      unfold criticalPower
      rw [← Real.rpow_mul_natCast hp.le]
      ring_nf
    simp only [Pi.div_apply, he]
    field_simp
  · have hl := ((tendsto_const_nhds (x := (4.5 : ℝ))).div_atTop
      (tendsto_id (α := ℝ))).const_sub 1
    rw [sub_zero] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
    change 1 - 4.5 / w = _
    field_simp

theorem primitive_infinite : Tendsto linearPrimitive atTop atTop := by
  have hv := critical_norm_pos
  refine (primitive_limit.pos_mul_atTop (by positivity)
    (tendsto_exp_div_rpow_atTop 4.5)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  exact div_mul_cancel₀ _ (by positivity)

end Zitter.MassScale
