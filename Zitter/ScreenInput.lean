/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenLeading

/-!
# Express the nonlinear correction in terms of the input strength

The two smooth laws have known constant offsets at large momentum.
Their endpoint remainders are too small to alter the leading term when
writing the hierarchy in terms of s, the low-momentum inverse coupling.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

namespace ScreenBranch

/-- Endpoint tail estimate with a specified offset δ. This is an extra
hypothesis for arbitrary profiles. The two smooth laws satisfy it with
δ equal to zero or 5/3 respectively. -/
def AtOffset (b : ScreenBranch) (s δ : ℝ) : Prop :=
  b.w b.T ∈ Icc (s + δ - b.T - 6 / exp b.T) (s + δ - b.T)

variable {b : ScreenBranch} {s δ d : ℝ}

theorem atOffset_log (h : b.w b.T = logScreen s (exp b.T)) : b.AtOffset s 0 := by
  rw [AtOffset, h, add_zero]
  obtain ⟨hl, hh⟩ := log_screen_tail s b.T
  exact ⟨le_trans (sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num)
    (exp_pos b.T).le) _) hl, hh⟩

theorem atOffset_vp (h : b.w b.T = s - vpLog (exp b.T)) : b.AtOffset s (5 / 3) := by
  rw [AtOffset, h]
  have hv := vp_shift (exp_pos b.T)
  rw [log_exp] at hv
  constructor <;> linarith [hv.1, hv.2]

theorem offset_examples (hs : 107 ≤ s) :
    (∃ b : ScreenBranch, b.AtOffset s 0 ∧ ¬ b.AtOffset s (5 / 3)) ∧
    (∃ b : ScreenBranch, b.AtOffset s (5 / 3) ∧ ¬ b.AtOffset s 0) := by
  have hn (b : ScreenBranch) (h : b.AtOffset s 0) (g : b.AtOffset s (5 / 3)) : False := by
    linarith [h.2, g.1, screen_tail (t := b.T) (by linarith [b.long])]
  obtain ⟨⟨t, m, j, ht, _, hv⟩, ⟨u, n, k, hu, _, hw⟩⟩ := screen_forward hs
  let p : ScreenBranch := ⟨t, _, _, m, j, ht, by linarith [hv.1]⟩
  let q : ScreenBranch := ⟨u, _, _, n, k, hu, by linarith [hw.1]⟩
  have h : p.AtOffset s 0 := atOffset_log rfl
  have g : q.AtOffset s (5 / 3) := atOffset_vp rfl
  exact ⟨⟨p, h, hn p h⟩, ⟨q, g, fun e => hn q e g⟩⟩

variable {B : ℕ → ScreenBranch} {S : ℕ → ℝ}

theorem input_long (hs : Tendsto S atTop atTop)
    (h : ∀ᶠ i in atTop, (B i).AtOffset (S i) δ) :
    Tendsto (fun i => (B i).T) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (δ - 6) hs)
  filter_upwards [h] with i hi
  linarith [hi.1, (B i).w_terminal.2, screen_tail (t := (B i).T)
    (by linarith [(B i).long])]

private theorem tail_vanish (hs : Tendsto S atTop atTop)
    (h : ∀ᶠ i in atTop, (B i).AtOffset (S i) δ) :
    Tendsto (fun i => S i + δ - (B i).T - (B i).w (B i).T) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ((tendsto_const_nhds (x := (6 : ℝ))).div_atTop
      (Real.tendsto_exp_atTop.comp (input_long hs h))) ?_ ?_
  · filter_upwards [h] with i hi
    exact sub_nonneg.mpr hi.2
  · filter_upwards [h] with i hi
    exact sub_le_comm.mp hi.1

theorem input_limit (hs : Tendsto S atTop atTop)
    (h : ∀ᶠ i in atTop, (B i).AtOffset (S i) δ) (hd : 4.5 ≤ d) (he : screenB d = 0) :
    Tendsto (fun i => S i - (B i).T) atTop (𝓝 (d - δ)) := by
  have ha := ((terminal_limit (input_long hs h) hd he).add (tail_vanish hs h)).sub_const δ
  rw [add_zero] at ha
  exact ha.congr' (Eventually.of_forall fun _ => by ring)

private theorem tail_scaled (hs : Tendsto S atTop atTop)
    (h : ∀ᶠ i in atTop, (B i).AtOffset (S i) δ) :
    Tendsto (fun i => exp (B i).T * (S i + δ - (B i).T - (B i).w (B i).T) /
      (B i).T ^ (5.5 : ℝ)) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5.5)).comp (input_long hs h)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ((tendsto_const_nhds (x := (6 : ℝ))).div_atTop ht) ?_ ?_
  · filter_upwards [h] with i hi
    have hp := (B i).positive
    exact div_nonneg (mul_nonneg (exp_pos _).le (sub_nonneg.mpr hi.2)) (by positivity)
  · filter_upwards [h] with i hi
    have hp := (B i).positive
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_comm]
    exact (le_div_iff₀ (exp_pos _)).mp (sub_le_comm.mp hi.1)

/-- Removing the endpoint remainder leaves the leading correction
unchanged at the same log interval T. -/
theorem offset_leading (hs : Tendsto S atTop atTop)
    (h : ∀ᶠ i in atTop, (B i).AtOffset (S i) δ) (hd : 4.5 ≤ d) (he : screenB d = 0) :
    Tendsto (fun i => exp (B i).T * (d - (S i + δ - (B i).T)) / (B i).T ^ (5.5 : ℝ))
      atTop (𝓝 (criticalNorm ^ 2 / (10 * criticalMass d ^ 2))) := by
  have ha := (leading (input_long hs h) hd he).sub (tail_scaled hs h)
  rw [sub_zero] at ha
  exact ha.congr' (Eventually.of_forall fun _ => by ring)

/-- The first correction to T = s + δ - d at fixed low-energy coupling
convention. All constants on the right come from the limiting mode or
the prescribed offset. -/
theorem input_leading (hs : Tendsto S atTop atTop)
    (h : ∀ᶠ i in atTop, (B i).AtOffset (S i) δ) (hd : 4.5 ≤ d) (he : screenB d = 0) :
    Tendsto (fun i => exp (S i) * ((B i).T - (S i + δ - d)) / S i ^ (5.5 : ℝ))
      atTop (𝓝 (criticalNorm ^ 2 / (10 * criticalMass d ^ 2) * exp (d - δ))) := by
  have hv := input_limit hs h hd he
  have hu : Tendsto (fun i => (B i).T / S i) atTop (𝓝 1) := by
    have hx := (hv.div_atTop hs).const_sub 1
    rw [sub_zero] at hx
    refine hx.congr' ?_
    filter_upwards [hs.eventually_gt_atTop 0] with i hi
    field_simp
    ring
  have hr := hu.rpow_const (p := (5.5 : ℝ)) (Or.inl one_ne_zero)
  have ha := ((offset_leading hs h hd he).mul hv.rexp).mul hr
  rw [Real.one_rpow, mul_one] at ha
  refine ha.congr' ?_
  filter_upwards [hs.eventually_gt_atTop 0] with i hi
  have hp := (B i).positive
  simp only [Real.div_rpow hp.le hi.le, Real.exp_sub]
  field_simp
  ring

end ScreenBranch

end Zitter.MassScale
