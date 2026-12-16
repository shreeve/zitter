/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TricomiRoot
import Zitter.ScreenPath

/-!
# The exact comparison trajectory

If B(d) = 0 with d ≥ 4.5, then w = d + T - t carries the quotient
2.25 G/(B + 2.25 G) from a small ratio to one. This gives an exact
comparison in the saturated equation, with arbitrary duration T ≥ 86.
No assumption identifies the finite nonlinear trajectory with this one.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {d w T : ℝ}

/-- Ratio for fully saturated screening and mass factors. -/
def tricomiRatio (w : ℝ) := 2.25 * screenG w / (screenB w + 2.25 * screenG w)

private theorem nonneg_b (hd : 4.5 ≤ d) (hb : screenB d = 0) (hw : d ≤ w) :
    0 ≤ screenB w := by
  have hh := screen_b_order.monotoneOn hd (hd.trans hw) hw
  simp only [hb, mul_zero] at hh
  exact nonneg_of_mul_nonneg_right hh (Real.rpow_pos_of_pos (by linarith : 0 < w) _)

theorem tricomi_ratio_range (hd : 4.5 ≤ d) (hb : screenB d = 0) (hw : d ≤ w) :
    tricomiRatio w ∈ Icc 0 1 := by
  have hp := screen_g_pos (hd.trans hw)
  have hi := nonneg_b hd hb hw
  unfold tricomiRatio
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

theorem tricomi_ratio_start (hw : 86 ≤ w) : w * tricomiRatio w ≤ 3 := by
  have h1 := screen_b_large (w := w) (by linarith)
  have h2 := screen_g_pos (w := w) (by linarith)
  have hp : 0 < screenB w + 2.25 * screenG w := by
    linarith [mul_pos (by linarith : 0 < w - 6) h2]
  unfold tricomiRatio
  rw [← mul_div_assoc, div_le_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_right hw h2.le]

theorem tricomi_ratio_deriv (hd : 4.5 ≤ d) (hb : screenB d = 0) (hw : d ≤ w) :
    HasDerivAt tricomiRatio (-screenRate w 1 1 (tricomiRatio w)) w := by
  have hw' : 0 < w := by linarith
  have hh := screen_g_pos (hd.trans hw)
  have hg := nonneg_b hd hb hw
  have hp : 0 < screenB w + 2.25 * screenG w := by positivity
  have dg : HasDerivAt screenG
      (((w - 3.5 - screenIndex) * screenG w - screenB w) / w) w := by
    refine (screen_g_deriv hw').congr_deriv ?_
    unfold screenB
    ring
  have hi := dg.const_mul 2.25
  refine (hi.fun_div ((screen_b_deriv hw').add hi) hp.ne').congr_deriv ?_
  simp only [screenRate, tricomiRatio, Pi.add_apply]
  field_simp
  ring

theorem tricomi_path (hd : 4.5 ≤ d) (hb : screenB d = 0) (ht : 86 ≤ T) :
    ∃ z w : ℝ → ℝ, ScreenPath T z w (fun _ => 1) (fun _ => 1) ∧
      z T = 1 ∧ w 0 * z 0 ≤ 3 ∧ w T = d := by
  let w (t : ℝ) := d + (T - t)
  let z (t : ℝ) := tricomiRatio (w t)
  have hw (t : ℝ) (hx : t ∈ Icc 0 T) : d ≤ w t := by unfold w; linarith [hx.2]
  have dw (t : ℝ) : HasDerivAt w (-1) t := ((hasDerivAt_id' t).const_sub T).const_add d
  have dz (t : ℝ) (hx : t ∈ Icc 0 T) : HasDerivAt z (screenRate (w t) 1 1 (z t)) t := by
    refine ((tricomi_ratio_deriv hd hb (hw t hx)).comp t (dw t)).congr_deriv ?_
    unfold z
    ring
  have h0 : 86 ≤ w 0 := by unfold w; linarith
  have hi : w 0 * z 0 ≤ 3 := tricomi_ratio_start h0
  have he : w T = d := by simp [w]
  refine ⟨z, w, ⟨by linarith, by unfold w; fun_prop, fun t _ => dw t,
    fun t hx => (dz t hx).continuousAt.continuousWithinAt,
    fun t hx => dz t (Ioo_subset_Icc_self hx), fun t hx => tricomi_ratio_range hd hb (hw t hx),
    ?_, by linarith, fun _ _ => ⟨zero_le_one, le_rfl⟩, fun _ _ => ⟨zero_le_one, le_rfl⟩,
    ?_⟩, ?_, hi, he⟩
  · apply le_of_mul_le_mul_left _ (show 0 < w 0 by linarith)
    linarith
  · intro t _
    exact ⟨sub_le_self _ (by positivity), sub_le_self _ (by positivity)⟩
  · have hp := screen_g_pos hd
    unfold z tricomiRatio
    rw [he, hb, zero_add, div_self (by positivity)]

end Zitter.MassScale
