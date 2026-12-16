/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenDistance

/-!
# A screened ratio on the interval from the reference mass to the cutoff

The max prescription with one active fermion has a logarithmic
ultraviolet slope of one in units w = 3π/α. Keep the nonlinear
threshold factor f. The bounds allow a class of threshold profiles.
The zero bare source condition z(T) = 1 is a separate requirement.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

/-- Initial and differential data on the log of squared momentum.
The two lower bounds encode saturation of screening and of the
mass factor above threshold. There is no condition on the final ratio. -/
structure ScreenPath (T : ℝ) (z w h f : ℝ → ℝ) : Prop where
  duration : 0 ≤ T
  inverse : ContinuousOn w (Icc 0 T)
  slope : ∀ t ∈ Ioo 0 T, HasDerivAt w (-h t) t
  continuous : ContinuousOn z (Icc 0 T)
  equation : ∀ t ∈ Ioo 0 T, HasDerivAt z (screenRate (w t) (h t) (f t) (z t)) t
  range : ∀ t ∈ Icc 0 T, z t ∈ Icc 0 1
  start : z 0 ≤ 0.05
  cutoff : 0 < w T
  screening : ∀ t ∈ Ioo 0 T, h t ∈ Icc 0 1
  mass : ∀ t ∈ Ioo 0 T, f t ∈ Icc 0 1
  tail : ∀ t ∈ Ioo 0 T, 1 - 6 / exp t ≤ h t ∧ 1 - 6 / exp t ≤ f t

variable {T : ℝ} {z w h f : ℝ → ℝ}

theorem ScreenPath.order (p : ScreenPath T z w h f) : AntitoneOn w (Icc 0 T) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => -h t) (convex_Icc _ _) p.inverse
  · rw [interior_Icc]
    exact fun x hx => (p.slope x hx).hasDerivWithinAt
  · rw [interior_Icc]
    exact fun x hx => neg_nonpos.mpr (p.screening x hx).1

theorem ScreenPath.small (p : ScreenPath T z w h f) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hw : 19.9 ≤ w t) : z t ≤ 0.14 := by
  have hc : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have ho : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  exact low_screen (k := 0.14) (W := 19.9) (by norm_num) (by norm_num)
    (by norm_num [screenRate]) (p.continuous.mono hc) (fun x hy => p.equation x (ho hy))
    (fun x hy => p.range x (hc hy)) (by linarith [p.start])
    (fun x hy => hw.trans (p.order (hc hy) ht hy.2))
    (fun x hy => (p.screening x (ho hy)).2) (fun x hy => (p.mass x (ho hy)).2)
    t (right_mem_Icc.mpr ht.1)

theorem screen_tail {t : ℝ} (ht : 30 ≤ t) : 6 / exp t ≤ 1 / 10 ^ 12 := by
  have hx : 6 * (10 : ℝ) ^ 12 ≤ exp t := by
    calc
      _ ≤ (2.7 : ℝ) ^ 30 := by norm_num
      _ ≤ (exp 1) ^ 30 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ ≤ exp t := by rw [← exp_natCast_mul, exp_le_exp]; norm_num; exact ht
  rw [div_le_div_iff₀ (exp_pos _) (by norm_num)]
  linarith

theorem ScreenPath.bounds (p : ScreenPath T z w h f) (ht : 86 ≤ T) :
    4.71348682572 < w T ∧ (z T = 1 → w T < 4.713486828) := by
  refine screen_distance_bounds (by linarith) p.inverse p.slope p.continuous p.equation
    p.range p.start p.cutoff p.screening (fun t hx => (p.mass t hx).2) ?_
  intro t hx
  have he := screen_tail (t := t) (by linarith [hx.1])
  have hh := p.tail t ⟨by linarith [hx.1], hx.2⟩
  constructor <;> linarith [hh.1, hh.2]

/-- Every long, positive, zero-source branch terminates in this interval. -/
theorem ScreenPath.distance (p : ScreenPath T z w h f) (ht : 86 ≤ T) (hu : z T = 1) :
    w T ∈ Ioo 4.71348682572 4.713486828 :=
  ⟨(p.bounds ht).1, (p.bounds ht).2 hu⟩

/-- With w = 3π/α the ultraviolet effective coupling rounds to
1.999534168. The result is a statement about this one-species kernel. -/
theorem ScreenPath.nine_places (p : ScreenPath T z w h f) (ht : 86 ≤ T) (hu : z T = 1) :
    3 * π / w T ∈ Ioo 1.9995341675 1.9995341685 := by
  obtain ⟨h1, h2⟩ := p.distance ht hu
  exact screen_nine_places ⟨h1.le, by linarith⟩

/-- A trajectory reaching z = 1 with a weak coupling cannot satisfy
the screened equation throughout. This even excludes short paths. -/
theorem not_screen_path (ht : 0 ≤ T) (hu : z T = 1) (hw : 19.9 ≤ w T) :
    ¬ ScreenPath T z w h f := by
  intro p
  linarith [p.small (right_mem_Icc.mpr ht) hw]

end Zitter.MassScale
