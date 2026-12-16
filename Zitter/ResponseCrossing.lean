/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ResponseSeed

/-!
# Where the radial kinetic density crosses its mean

In a nodeless radial seed there is a radius a where (f'/f)² = 1/3.
The sign of (p(r)−p(a))((f'/f)²−1/3) is fixed on both sides.
The other term that depends on the shear has a fixed sign as well.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology

namespace RadialResponse

variable {s : ℝ → RadialResponse} {r : ℝ}

variable (eq : ∀ r, 0 < r → Follows s r) (ends : SeedEnds s)

include eq ends in
private theorem slope_pos (hr : 0 < r) : 0 < slopeAt s r :=
  div_pos (div_pos (neg_pos.mpr (seed_decreases eq ends hr)) hr) (ends.pos r hr)

include eq ends in
theorem slope_ode (hr : 0 < r) :
    HasDerivAt (slopeAt s)
      (slopeAt s r ^ 2 - 1 + 2 * (s r).p - 2 * slopeAt s r / r) r := by
  have hf := ends.pos r hr
  have dz := unscale (u := fun t => (s t).z) hr (eq r hr).dz
  have df := unscale (u := fun t => (s t).f) hr (eq r hr).df
  apply (((dz.fun_neg.div (hasDerivAt_id' r) hr.ne')).div df hf.ne').congr_deriv
  simp only [slopeAt, rate, Pi.div_apply]
  field_simp
  ring

include eq ends in
theorem slope_increases : MonotoneOn (slopeAt s) (Ioi 0) := by
  refine choquard_slope (p := fun t => (s t).p) (M := fun t => t * (s t).b)
    ends.cw (by simp [slopeAt]) (fun _ h => (slope_pos eq ends h).le) (fun _ => slope_ode eq ends)
    ?_ ?_ ((charge_increases eq ends).monotoneOn.mono Ioi_subset_Ici_self) ends.pEnd
  · intro x hx
    apply (unscale (u := fun t => (s t).p) hx (eq x hx).dp).congr_deriv
    simp only [rate]
    field_simp
  · intro x hx
    rw [mul_div_cancel_left₀ _ hx.ne']
    exact field_below_potential eq ends hx

include eq ends in
private theorem beyond_mean : ∃ r, 0 < r ∧ 1 / 3 < slopeAt s r ^ 2 := by
  obtain ⟨x, hx, hp⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ends.pEnd.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 3 by norm_num)))).exists
  have xy : x < x + 1 := by linarith
  obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope (slopeAt s)
    (fun t => slopeAt s t ^ 2 - 1 + 2 * (s t).p - 2 * slopeAt s t / t)
    xy (ends.cw.mono fun _ h => hx.le.trans h.1)
    (fun _ h => slope_ode eq ends (hx.trans h.1))
  have pr := hx.trans hr.1
  have dp : (s r).p < (s x).p := potential_decreases eq ends hx.le pr.le hr.1
  have w := slope_pos eq ends pr
  have dw := slope_increases eq ends hx (hx.trans xy) xy.le
  have e := div_nonneg (sub_nonneg.mpr dw) (sub_nonneg.mpr xy.le)
  change (s x).p < 1 / 3 at hp
  refine ⟨r, pr, ?_⟩
  linarith [show 0 < 2 * slopeAt s r / r by positivity]

include eq ends in
/-- A crossing radius supplies one constant p(a) for the entire ray.
The inequality uses the unnormalized radial volume densities. -/
theorem slope_crossing :
    ∃ a, 0 < a ∧ slopeAt s a ^ 2 = 1 / 3 ∧ ∀ r, 0 < r →
      ((s r).p - (s a).p) * ((s r).z ^ 2 - r ^ 2 * (s r).f ^ 2 / 3) ≤ 0 := by
  obtain ⟨t, ht, hi⟩ := beyond_mean eq ends
  have hc : ContinuousOn (fun r => slopeAt s r ^ 2) (Icc 0 t) :=
    (ends.cw.pow 2).mono Icc_subset_Ici_self
  obtain ⟨a, ha, he⟩ := intermediate_value_Ioo ht.le hc
    (show 1 / 3 ∈ Ioo (slopeAt s 0 ^ 2) (slopeAt s t ^ 2) from
      ⟨by norm_num [slopeAt], hi⟩)
  change slopeAt s a ^ 2 = 1 / 3 at he
  refine ⟨a, ha.1, he, ?_⟩
  intro r hr
  have hf := ends.pos r hr
  have h : (s r).z ^ 2 - r ^ 2 * (s r).f ^ 2 / 3 =
      (slopeAt s r ^ 2 - slopeAt s a ^ 2) * (r ^ 2 * (s r).f ^ 2) := by
    rw [he]
    unfold slopeAt
    field_simp
  rw [h, ← mul_assoc]
  apply mul_nonpos_of_nonpos_of_nonneg _ (by positivity)
  have hm := slope_increases eq ends
  have hd := (potential_decreases eq ends).antitoneOn
  rcases le_total r a with h | h
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hd hr.le ha.1.le h))
      (sub_nonpos.mpr (pow_le_pow_left₀ (slope_pos eq ends hr).le (hm hr ha.1 h) 2))
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hd ha.1.le hr.le h))
      (sub_nonneg.mpr (pow_le_pow_left₀ (slope_pos eq ends ha.1).le (hm ha.1 hr h) 2))

include eq ends in
/-- Nonnegative trace-free radial Hessian factor r²(f'' − f'/r).
In the inner region differentiate r times this expression. In the
outer region both terms are nonnegative individually. -/
theorem seed_hessian (hr : 0 < r) :
    0 ≤ r ^ 2 * (1 - 2 * (s r).p) * (s r).f - 3 * (s r).z := by
  have hz := seed_decreases eq ends hr
  have hf := ends.pos r hr
  rcases le_or_gt 0 (1 - 2 * (s r).p) with hp | hp
  · exact sub_nonneg.mpr ((show 3 * (s r).z ≤ 0 by linarith).trans (by positivity))
  let a := fun t => t ^ 2 * (1 - 2 * (s t).p) * (s t).f - 3 * (s t).z
  have hc : ContinuousOn (fun t => t * a t) (Ici (0:ℝ)) :=
    continuousOn_id.mul ((((continuousOn_id.pow 2).mul
      (continuousOn_const.sub (continuousOn_const.mul ends.cp))).mul ends.cf).sub
      (continuousOn_const.mul ends.cz))
  have h (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun x => x * a x)
        (t ^ 2 * (2 * (s t).b * (s t).f + (1 - 2 * (s t).p) * (s t).z)) t := by
    have h := eq t ht
    refine (unscale (u := fun x => x * a x) (a := t * (t ^ 2 *
      (2 * (s t).b * (s t).f + (1 - 2 * (s t).p) * (s t).z))) ht ?_).congr_deriv ?_
    · cases h
      unfold a
      apply HasDerivAt.congr_deriv
      · with_reducible response_diff
      simp only [rate, mul_one]
      ring
    · field_simp
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (fun x => x * a x)
    (fun t => t ^ 2 * (2 * (s t).b * (s t).f + (1 - 2 * (s t).p) * (s t).z))
    hr (hc.mono Icc_subset_Ici_self) (fun x hx => h x hx.1)
  rw [zero_mul, sub_zero, sub_zero, mul_div_cancel_left₀ _ hr.ne'] at he
  change 0 ≤ a r
  rw [← he]
  have hpt : (s r).p < (s t).p := potential_decreases eq ends ht.1.le hr.le ht.2
  have ht' := mul_nonneg_of_nonpos_of_nonpos (show 1 - 2 * (s t).p ≤ 0 by linarith)
    (seed_decreases eq ends ht.1).le
  have := positive_field eq ends ht.1
  have := ends.pos t ht.1
  exact mul_nonneg (sq_nonneg _) (add_nonneg (by positivity) ht')

end RadialResponse
end Zitter.SelfField
