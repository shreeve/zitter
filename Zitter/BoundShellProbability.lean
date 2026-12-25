/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundShellFlux

/-!
# Reading the probability inside a thin shell
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open Metric
open scoped NNReal

variable {m z R B : ℝ} {V P Q : ℝ → ℝ} {a : Orbital}

theorem chance_ball (P Q : ℝ → ℝ) (R : ℝ) :
    chance (spinor P Q spinUp) (ball 0 R) =
      (∫ r in Ioc (0 : ℝ) R, density P Q r) / weight P Q := by
  have i := ball_difference P Q P Q 0 R
  simp only [zero_mul, sub_zero] at i
  rw [chance, (probability_eq P Q).1, integral_Ioc_eq_integral_Ioo]
  simp_rw [fun x => (norms_3d P Q x).1]
  rw [i, mul_div_mul_left _ _ (by positivity)]

theorem Fits.dilation_virial (f : Fits m z V a) (hR : 0 < R)
    {H C : ℝ → ℝ} (c : Continuous H) (b : ∀ r, R ≤ r → H r = z)
    (v : ∀ r, 0 < r → H r = -r * V r) (iC : IntegrableOn C (Ioi 0))
    (w : ∀ r, 0 < r → r ≠ R →
      ∃ y, HasDerivAt H y r ∧ y * density a.P a.Q r = z / R * C r) :
    z / R * (∫ r in Ioi (0 : ℝ), C r) =
      (m * betaMean a.P a.Q - a.E) * weight a.P a.Q := by
  let F := dilationFlux m a.E H a.P a.Q
  let D := fun r => a.E * density a.P a.Q r + z / R * C r - m * balance a.P a.Q r
  have h := f.radial
  have l := f.localized
  have u := dilation_flux_limits f.regular l m a.E c b
  have ct (r : ℝ) (hr : 0 < r) : ContinuousAt F r := by
    have i := (h.upper r hr).continuousAt
    have j := (h.lower r hr).continuousAt
    unfold F dilationFlux balance density flow
    fun_prop
  have d (r : ℝ) (hr : 0 < r) (n : r ≠ R) : HasDerivAt F (D r) r := by
    obtain ⟨_, y, e⟩ := w r hr n
    exact h.dilation_flux_step hr (v r hr) y e
  have k := l.norm.integrable.const_mul a.E
  have i := iC.integrable.const_mul (z / R)
  have g := (h.balance_int l).integrable.const_mul m
  have w : IntegrableOn (fun r => a.E * density a.P a.Q r + z / R * C r) (Ioi 0) := k.add i
  have y : IntegrableOn D (Ioi 0) := w.integrable.sub g
  have b : (∫ r in Ioi (0 : ℝ), D r) = 0 := by
    refine le_antisymm (ray_join hR u.1 u.2 ct y (fun r hr n => ⟨_, d r hr n, le_rfl⟩)) ?_
    have e := ray_join (F := -F) hR (by simpa using! u.1.neg) (by simpa using! u.2.neg)
      (fun r hr => (ct r hr).neg) y.neg (fun r hr n => ⟨_, (d r hr n).neg, le_rfl⟩)
    simpa only [Pi.neg_apply, integral_neg, neg_nonpos] using e
  unfold D at b
  rw [integral_sub w g, integral_add k i, integral_const_mul, integral_const_mul,
    integral_const_mul, ← weight, ← h.mean_balance f.regular l] at b
  linarith only [b]

theorem Fits.shell_virial (f : Fits m z V a) (hR : 0 < R)
    (v : ∀ r, 0 < r → V r = -(z * (max r R)⁻¹)) :
    z / R * (∫ r in Ioc (0 : ℝ) R, density a.P a.Q r) =
      (m * betaMean a.P a.Q - a.E) * weight a.P a.Q := by
  let H := fun r => z / R * min r R
  let C := (Ioc 0 R).indicator (density a.P a.Q)
  have i : IntegrableOn C (Ioi 0) :=
    ((f.localized.norm.mono_set Ioc_subset_Ioi_self).integrable_indicator
      measurableSet_Ioc).integrableOn
  have b (r : ℝ) (hr : R ≤ r) : H r = z := by
    unfold H
    rw [min_eq_right hr]
    field_simp
  have j (r : ℝ) (hr : 0 < r) : H r = -r * V r := by
    unfold H
    rw [v r hr]
    rcases le_total r R with l|l
    · rw [min_eq_left l, max_eq_right l]
      field_simp
    rw [min_eq_right l, max_eq_left l]
    field_simp
  have w (r : ℝ) (hr : 0 < r) (n : r ≠ R) :
      ∃ y, HasDerivAt H y r ∧ y * density a.P a.Q r = z / R * C r := by
    rcases n.lt_or_gt with h|h
    · refine ⟨_, ((hasDerivAt_id' r).const_mul (z / R)).congr_of_eventuallyEq ?_, ?_⟩
      · filter_upwards [gt_mem_nhds h] with s hs
        simp only [H, min_eq_left hs.le]
      unfold C
      rw [mul_one, indicator_of_mem (mem_Ioc.mpr ⟨hr, h.le⟩)]
    refine ⟨0, (hasDerivAt_const _ z).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [lt_mem_nhds h] with s hs using b s hs.le
    simp [C, h.not_ge]
  have y := f.dilation_virial hR (show Continuous H by unfold H; fun_prop) b j i w
  unfold C at y
  rwa [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self] at y

/-- The energy and magnetic coefficient of the 1s electron recover its
probability of being inside a hollow shell, in the original Cartesian state. -/
theorem shell_probability (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (hB : B ≠ 0) (hR : 0 < R) :
    let a := orbital (singleShell z R.toNNReal) m
    chance (spinor a.P a.Q spinUp) (ball 0 R) =
      R / z * (m * inferred (shellG m z B R) - shellEnergy m z R) := by
  have f := shell_fit hm hz hu R
  have j := f.shell_virial hR (fun r _ => simple_potential hz hR.le r)
  dsimp only
  rw [chance_ball, shellG, magneticG, f.radial.inferred_mean f.regular f.localized hm hB,
    shellEnergy, div_eq_iff (f.radial.weight_pos f.regular f.localized).ne']
  field_simp at j ⊢
  linarith only [j]

end Zitter.BoundElectron
