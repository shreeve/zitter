/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenInput

/-!
# Correction to the mass at a fixed cutoff

The forward law gives a mass ratio with an offset-dependent
prefactor. Replacing the regulated logarithm by the massive loop
approaches the familiar offset of 5/3 from a definite side.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

namespace ScreenBranch

variable {B V : ℕ → ScreenBranch} {S : ℕ → ℝ} {δ d : ℝ}

/-- Ratio of the reference mass to the cutoff in terms of the
low-energy input s. The physical cutoff remains external. -/
theorem mass_prefactor (hs : Tendsto S atTop atTop)
    (h : ∀ᶠ i in atTop, (B i).AtOffset (S i) δ) (hd : 4.5 ≤ d) (he : screenB d = 0) :
    Tendsto (fun i => exp (S i / 2) * exp (-(B i).T / 2)) atTop (𝓝 (exp ((d - δ) / 2))) := by
  refine ((input_limit hs h hd he).div_const 2).rexp.congr' (Eventually.of_forall fun i => ?_)
  simp only [← exp_add]
  congr 1
  ring

/-- First relative correction to the leading mass at prescribed input.
A positive limit makes the leading mass an eventual overestimate. -/
theorem mass_correction (hs : Tendsto S atTop atTop)
    (h : ∀ᶠ i in atTop, (B i).AtOffset (S i) δ) (hd : 4.5 ≤ d) (he : screenB d = 0) :
    Tendsto (fun i => exp (S i) * (1 - exp (-(B i).T / 2) / exp (-(S i + δ - d) / 2)) /
      S i ^ (5.5 : ℝ)) atTop
      (𝓝 (criticalNorm ^ 2 / (10 * criticalMass d ^ 2) * exp (d - δ) / 2)) := by
  let z (i : ℕ) := (S i + δ - d - (B i).T) / 2
  have hz : Tendsto z atTop (𝓝 0) := by
    have hl := ((input_limit hs h hd he).sub_const (d - δ)).div_const 2
    rw [sub_self, zero_div] at hl
    exact hl.congr' (Eventually.of_forall fun i => by unfold z; ring)
  have hx := hasDerivAt_exp 0
  have hq := (continuousAt_dslope_same.mpr hx.differentiableAt).tendsto.comp hz
  rw [dslope_same, hx.deriv, exp_zero] at hq
  have ha := ((input_leading hs h hd he).div_const 2).mul hq
  rw [mul_one] at ha
  refine ha.congr' (Eventually.of_forall fun i => ?_)
  have hb := sub_smul_dslope exp 0 (z i)
  rw [sub_zero, smul_eq_mul, exp_zero] at hb
  simp only [Function.comp_apply, ← exp_sub]
  rw [show -(B i).T / 2 - -(S i + δ - d) / 2 = z i by unfold z; ring,
    show 1 - exp (z i) = -(z i * dslope exp 0 (z i)) by rw [hb]; ring]
  unfold z
  ring

/-- The difference of the log hierarchies at equal infrared input
approaches 5/3 from below. The first term is common to every pair
satisfying the stated endpoint tails. -/
theorem shift_correction (hs : Tendsto S atTop atTop)
    (h : ∀ᶠ i in atTop, (B i).AtOffset (S i) 0)
    (g : ∀ᶠ i in atTop, (V i).AtOffset (S i) (5 / 3))
    (hd : 4.5 ≤ d) (he : screenB d = 0) :
    Tendsto (fun i => exp (S i) * (5 / 3 - ((V i).T - (B i).T)) / S i ^ (5.5 : ℝ))
      atTop (𝓝 (criticalNorm ^ 2 / (10 * criticalMass d ^ 2) *
        (exp d - exp (d - 5 / 3)))) := by
  have hh := (input_leading hs h hd he).sub (input_leading hs g hd he)
  rw [sub_zero, ← mul_sub] at hh
  exact hh.congr' (Eventually.of_forall fun _ => by ring)

theorem shift_below (hs : Tendsto S atTop atTop)
    (h : ∀ᶠ i in atTop, (B i).AtOffset (S i) 0)
    (g : ∀ᶠ i in atTop, (V i).AtOffset (S i) (5 / 3)) :
    ∀ᶠ i in atTop, (V i).T - (B i).T < 5 / 3 := by
  obtain ⟨d, ⟨hd, he⟩, _⟩ := screen_b_root
  have hm := critical_mass_pos hd
  have hc := critical_norm_pos
  have hb := sub_pos.mpr (exp_lt_exp.mpr (show d - 5 / 3 < d by linarith))
  have hpos : 0 < criticalNorm ^ 2 / (10 * criticalMass d ^ 2) * (exp d - exp (d - 5 / 3)) :=
    by positivity
  filter_upwards [(shift_correction hs h g hd he).eventually (lt_mem_nhds hpos),
    hs.eventually_gt_atTop 0] with i hi hp
  rw [lt_div_iff₀ (by positivity), zero_mul] at hi
  exact sub_pos.mp (pos_of_mul_pos_right hi (exp_pos _).le)

end ScreenBranch

end Zitter.MassScale
