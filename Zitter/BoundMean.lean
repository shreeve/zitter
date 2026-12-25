/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFraction

/-!
# Weighted means of the two radial observables
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m E r b : ℝ} {V P Q : ℝ → ℝ}

/-- If a nonnegative, continuous integrand vanishes in mean it vanishes
at every positive radius. -/
theorem zero_on_ray {f : ℝ → ℝ} (i : IntegrableOn f (Ioi 0))
    (p : ∀ r, 0 < r → 0 ≤ f r) (c : ∀ r, 0 < r → ContinuousAt f r)
    (e : (∫ r in Ioi (0 : ℝ), f r) = 0) : ∀ r, 0 < r → f r = 0 := by
  intro r hr
  by_contra h
  have t : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact p x hx
  have hs : 0 < ∫ x in Ioi (0 : ℝ), f x := by
    apply (integral_pos_iff_support_of_nonneg_ae t i).mpr
    rw [Measure.restrict_apply' measurableSet_Ioi]
    exact Measure.measure_pos_of_mem_nhds volume
      (inter_mem ((c r hr).eventually_ne h) (lt_mem_nhds hr))
  exact hs.ne e.symm

theorem Radial.mean_balance (h : Radial m E V P Q) (d : Regular P Q) (l : Localized P Q) :
    betaMean P Q * weight P Q = ∫ r in Ioi (0 : ℝ), balance P Q r :=
  div_mul_cancel₀ _ (h.weight_pos d l).ne'

theorem Radial.beta_lt_one (h : Radial m E V P Q) (d : Regular P Q) (l : Localized P Q)
    (p : ∀ r, 0 < r → 0 < P r) : betaMean P Q < 1 := by
  by_contra! hb
  let f (r : ℝ) := betaMean P Q * density P Q r - balance P Q r
  have i : IntegrableOn f (Ioi 0) :=
    (l.norm.integrable.const_mul _).sub (h.balance_int l).integrable
  have z : (∫ r in Ioi (0 : ℝ), f r) = 0 := by
    unfold f
    rw [integral_sub (l.norm.integrable.const_mul _) (h.balance_int l).integrable,
      integral_const_mul, ← weight, h.mean_balance d l, sub_self]
  have le (r : ℝ) (hr : 0 < r) : 2 * Q r ^ 2 ≤ f r := by
    have w := mul_le_mul_of_nonneg_right hb (density_positive (p r hr) Q).le
    unfold f
    unfold balance density at *
    linarith
  have t := zero_on_ray i (fun r hr => le_trans (by positivity) (le r hr))
    (fun _ hr => (continuousAt_const.mul (h.density_cont hr)).sub (h.balance_cont hr)) z
  have nq (r : ℝ) (hr : 0 < r) : Q r = 0 := by nlinarith [le r hr, t r hr]
  have np : 0 ≤ -P 1 := by
    apply from_right (H := fun r => -P r) one_pos (by simpa using d.rightP.neg)
      (fun r hr => (h.upper r hr).neg)
    intro r hr
    have hx := lt_of_lt_of_le one_pos hr
    rw [nq r hx, mul_zero, sub_zero]
    exact neg_nonpos.mpr (div_nonneg (p r hx).le hx.le)
  linarith [p 1 one_pos]

/-- The scalar fraction takes its mean value somewhere. We do not postulate
that the distribution is concentrated near a particular radius. -/
theorem Radial.mean_shell (h : Radial m E V P Q) (d : Regular P Q) (l : Localized P Q)
    (p : ∀ r, 0 < r → 0 < P r) :
    ∃ r : ℝ, 0 < r ∧ fraction P Q r = betaMean P Q := by
  let f := fun r => betaMean P Q * density P Q r
  have i : IntegrableOn f (Ioi 0) := l.norm.integrable.const_mul _
  have e : (∫ r in Ioi (0 : ℝ), f r) = ∫ r in Ioi (0 : ℝ), balance P Q r := by
    unfold f
    rw [integral_const_mul, ← weight, h.mean_balance d l]
  have hx : ∃ x : ℝ, 0 < x ∧ f x ≤ balance P Q x := by
    by_contra! hn
    exact (compare_integrals (T := False) (h.balance_int l) i (fun s hs =>
      ⟨(hn s hs).le, iff_false_intro (hn s hs).ne⟩)).2.mp e.symm
  have hy : ∃ y : ℝ, 0 < y ∧ balance P Q y ≤ f y := by
    by_contra! hn
    exact (compare_integrals (T := False) i (h.balance_int l) (fun s hs =>
      ⟨(hn s hs).le, iff_false_intro (hn s hs).ne⟩)).2.mp e
  obtain ⟨x, x0, x1⟩ := hx
  obtain ⟨y, y0, y1⟩ := hy
  have c : ContinuousOn f (Ioi 0) := fun _ hr =>
    (continuousAt_const.mul (h.density_cont hr)).continuousWithinAt
  have w : ContinuousOn (balance P Q) (Ioi 0) := fun _ hr =>
    (h.balance_cont hr).continuousWithinAt
  obtain ⟨r, hr, hr'⟩ := isPreconnected_Ioi.intermediate_value₂ x0 y0 c w x1 y1
  exact ⟨r, hr, (div_eq_iff (density_positive (p r hr) Q).ne').mpr hr'.symm⟩

/-- A decreasing radial weight moves the mean scalar fraction up.
This one-crossing argument will be used at both inverse powers. -/
theorem Radial.weighted_balance (h : Radial m E V P Q) (d : Regular P Q)
    (l : Localized P Q) (p : ∀ r, 0 < r → 0 < P r)
    (f : AntitoneOn (fraction P Q) (Ioi 0))
    {w : ℝ → ℝ} (ord : AntitoneOn w (Ioi 0))
    (i : IntegrableOn (fun r => w r * density P Q r) (Ioi 0))
    (j : IntegrableOn (fun r => w r * balance P Q r) (Ioi 0)) :
    betaMean P Q * (∫ r in Ioi (0 : ℝ), w r * density P Q r) ≤
      ∫ r in Ioi (0 : ℝ), w r * balance P Q r := by
  obtain ⟨s, hs, e⟩ := h.mean_shell d l p
  have a := (h.balance_int l).integrable.const_mul (w s)
  have b := i.integrable.const_mul (betaMean P Q)
  have c := l.norm.integrable.const_mul (w s * betaMean P Q)
  have z : (∫ r in Ioi (0 : ℝ), w s * balance P Q r + betaMean P Q * (w r * density P Q r)) ≤
      ∫ r in Ioi (0 : ℝ), w r * balance P Q r + w s * betaMean P Q * density P Q r := by
    apply setIntegral_mono_on (IntegrableOn.add (f := fun r => w s * balance P Q r)
      a b) (IntegrableOn.add j c) measurableSet_Ioi
    intro r hr
    have t : 0 ≤ (w r - w s) * (fraction P Q r - betaMean P Q) := by
      rw [← e]
      rcases le_total r s with lt | gt
      · exact mul_nonneg (sub_nonneg.mpr (ord hr hs lt)) (sub_nonneg.mpr (f hr hs lt))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ord hs hr gt))
          (sub_nonpos.mpr (f hs hr gt))
    have u := mul_nonneg t (density_positive (p r hr) Q).le
    simp only [Pi.add_apply]
    rw [← fraction_scale (p r hr) Q]
    linarith
  rw [integral_add a b, integral_add j c, integral_const_mul, integral_const_mul,
    integral_const_mul, ← weight, ← h.mean_balance d l] at z
  linarith

end Zitter.BoundElectron
