/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenPath

/-!
# Comparing the inverse couplings and weighted ratios of two cutoffs

At equal distance r below the cutoff the inverse coupling differs
from its final value plus r by at most 6 exp(-t). The useful ratio
for comparison is u = w z. Its endpoint is w itself at zero source.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {t T : ℝ} {z w h f : ℝ → ℝ}

/-- Distance in inverse coupling below a cutoff with incomplete screening. -/
theorem ScreenPath.drift (p : ScreenPath T z w h f) (ht : t ∈ Icc 0 T) :
    w t ∈ Icc (w T + (T - t) - 6 / exp t) (w T + (T - t)) := by
  have hi : AntitoneOn (fun x => w x + x + 6 / exp x) (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun x => -h x + 1 - 6 / exp x) (convex_Icc _ _)
    · exact (p.inverse.add continuousOn_id).add (continuousOn_const.div
        continuous_exp.continuousOn (fun x _ => (exp_pos x).ne'))
    · rw [interior_Icc]
      intro x hx
      have he := (hasDerivAt_const x (6 : ℝ)).fun_div (hasDerivAt_exp x) (exp_pos x).ne'
      apply HasDerivAt.hasDerivWithinAt
      refine (((p.slope x hx).add (hasDerivAt_id' x)).add he).congr_deriv ?_
      field_simp
      ring
    · rw [interior_Icc]
      exact fun x hx => by linarith [(p.tail x hx).1]
  have lo : MonotoneOn (fun x => w x + x) (Icc 0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun x => -h x + 1) (convex_Icc _ _) (p.inverse.add continuousOn_id)
    · rw [interior_Icc]
      exact fun x hx => ((p.slope x hx).add (hasDerivAt_id' x)).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun x hx => by linarith [(p.screening x hx).2]
  have h1 := hi ht (right_mem_Icc.mpr p.duration) ht.2
  have h2 := lo ht (right_mem_Icc.mpr p.duration) ht.2
  constructor <;> linarith [show 0 < 6 / exp T by positivity]

theorem ScreenPath.late (p : ScreenPath T z w h f) (hs : 86 ≤ T) (ht : t ∈ Icc 3 T) :
    4 + (T - t) ≤ w t := by
  have he : (9 : ℝ) ≤ exp t := by
    calc
      _ ≤ (2.7 : ℝ) ^ 3 := by norm_num
      _ ≤ (exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ ≤ exp t := by rw [← exp_natCast_mul, exp_le_exp]; norm_num; exact ht.1
  have hh := (p.drift ⟨by linarith [ht.1], ht.2⟩).1
  linarith [(p.bounds hs).1, div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6)
    (by norm_num) he]

/-- Right-hand side for u = w z. -/
def fluxRate (w h f u : ℝ) := 2.25 * f - u + (w - h) / w ^ 2 * u ^ 2

theorem ScreenPath.flux_deriv (p : ScreenPath T z w h f) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun x => w x * z x) (fluxRate (w t) (h t) (f t) (w t * z t)) t := by
  have hw := p.cutoff.trans_le
    (p.order (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr p.duration) ht.2.le)
  refine ((p.slope _ ht).fun_mul (p.equation _ ht)).congr_deriv ?_
  unfold fluxRate screenRate
  field_simp
  ring

theorem ScreenPath.flux_range (p : ScreenPath T z w h f) (ht : t ∈ Icc 0 T) :
    w t * z t ∈ Icc 0 (w t) := by
  have hp := (p.cutoff.trans_le (p.order ht (right_mem_Icc.mpr p.duration) ht.2)).le
  exact ⟨mul_nonneg hp (p.range _ ht).1, mul_le_of_le_one_right hp (p.range _ ht).2⟩

private theorem flux_growth {a b c u : ℝ} (ha : 12 ≤ a) (hb : 0 ≤ b) (hc : c ≤ 1)
    (hu : u ≤ a) (hp : 0 < u - 3) : fluxRate a b c u ≤ 2 * (u - 3) := by
  have he : 0 < a := by linarith
  have h1 : (a - b) / a ^ 2 ≤ 1 / a := by field_simp; linarith
  have h2 : (1 / a) * (u + 3) ≤ 3 := by field_simp; linarith
  have h3 : 1 / a ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) ha
  unfold fluxRate
  linarith only [hc, h3, mul_le_mul_of_nonneg_right h1 (sq_nonneg u),
    mul_le_mul_of_nonneg_right h2 hp.le]

theorem ScreenPath.flux_small (p : ScreenPath T z w h f)
    (hs : w 0 * z 0 ≤ 3) (ht : t ∈ Icc 0 T) (hw : 12 ≤ w t) : w t * z t ≤ 3 := by
  by_contra! bad
  have hi : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have ho : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  have he := screen_positive (D := fun x => w x * z x - 3)
    (F := fun x => fluxRate (w x) (h x) (f x) (w x * z x))
    (((p.inverse.mul p.continuous).mono hi).sub continuousOn_const)
    (fun x hx => (p.flux_deriv (ho hx)).sub_const _)
    (fun x hx => flux_growth
      (hw.trans (p.order (Ioo_subset_Icc_self (ho hx)) ht hx.2.le))
      (p.screening _ (ho hx)).1 (p.mass _ (ho hx)).2 (p.flux_range (Ioo_subset_Icc_self (ho hx))).2)
    (sub_pos.mpr bad) 0 (left_mem_Icc.mpr ht.1)
  exact he.not_ge (sub_nonpos.mpr hs)

end Zitter.MassScale
