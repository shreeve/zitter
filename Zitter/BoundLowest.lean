/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSignal

/-!
# Why the positive upper component selects the lowest regular level
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m E A r : ℝ} {V P Q F G : ℝ → ℝ}

theorem Radial.ratio_deriv (h : Radial m E V P Q) (hr : 0 < r) (p : 0 < P r) :
    HasDerivAt (fun x => Q x / P x)
      ((E - m - V r) - 2 / r * (Q r / P r) + (m + E - V r) * (Q r / P r) ^ 2) r := by
  refine ((h.lower r hr).fun_div (h.upper r hr) p.ne').congr_deriv ?_
  field_simp
  ring

/-- The square argument with a varying reference ratio. The comparison state
may have nodes and arbitrary signs. -/
theorem Radial.variable_square (h : Radial m E V P Q) (g : Radial m A V F G)
    (hr : 0 < r) (p : 0 < P r) :
    HasDerivAt (fun x => F x * G x - (Q x / P x) * F x ^ 2)
      ((A - E) * (1 + (Q r / P r) ^ 2) * F r ^ 2 -
        (m + A - V r) * (G r - (Q r / P r) * F r) ^ 2) r := by
  refine (((g.upper r hr).mul (g.lower r hr)).sub
    ((h.ratio_deriv hr p).mul ((g.upper r hr).pow 2))).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private theorem limit_square {L : Filter ℝ}
    (t : Tendsto F L (𝓝 0)) (u : Tendsto G L (𝓝 0))
    (b : ∀ᶠ x in L, 0 ≤ Q x ∧ Q x < P x) :
    Tendsto (fun x => F x * G x - Q x / P x * F x ^ 2) L (𝓝 0) := by
  have z : Tendsto (fun x => Q x / P x * F x ^ 2) L (𝓝 0) := by
    have d : Tendsto (fun x => F x ^ 2) L (𝓝 0) := by simpa using t.pow 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds d ?_ ?_
    · filter_upwards [b] with x hx
      exact mul_nonneg (div_nonneg hx.1 (hx.1.trans hx.2.le)) (sq_nonneg _)
    · filter_upwards [b] with x hx
      exact mul_le_of_le_one_left (sq_nonneg _) ((div_le_one (hx.1.trans_lt hx.2)).mpr hx.2.le)
  simpa only [mul_zero, sub_zero] using (t.mul u).sub z

/-- A positive upper radial function selects the lowest energy among *all* regular
states in the same sector above the lower continuum, including sign-changing ones.
This is a sufficiency theorem and assumes no spectral ordering. -/
theorem Radial.least_nodeless (h : Radial m E V P Q) (d : Regular P Q)
    (v : Source V) (p : ∀ r, 0 < r → 0 < P r) (hE : 0 < E) (he : E < m) :
    IsLeast (levels m V) E := by
  have hm := hE.trans he
  refine ⟨⟨(neg_lt_zero.mpr hm).trans hE, P, Q, h.eigen upper_up, d⟩, ?_⟩
  rintro A ⟨hA, F, G, hg, c⟩
  by_contra! ha
  have g := hg.radial
  have lo := limit_square (P := P) (Q := Q) c.leftP c.leftQ (by
    filter_upwards [self_mem_nhdsWithin] with r hr using h.lower_lt_upper d v p hE he hr)
  have hi := limit_square (P := P) (Q := Q) c.rightP c.rightQ (by
    filter_upwards [eventually_gt_atTop 0] with r hr using h.lower_lt_upper d v p hE he hr)
  have n (r : ℝ) (hr : 0 < r) : 0 < m + A - V r := by linarith [v.nonpos hr]
  have left (r : ℝ) : (A - E) * (1 + (Q r / P r) ^ 2) * F r ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha.le) (by positivity)) (sq_nonneg _)
  have z := vanish_of_decreasing lo hi
    (fun r hr => h.variable_square g hr (p r hr))
    (fun r hr => sub_nonpos.mpr ((left r).trans (mul_nonneg (n r hr).le (sq_nonneg _))))
  obtain ⟨r, hr, live⟩ := c.live
  have eq := sub_eq_zero.mp (z r hr).2
  by_cases f : F r = 0
  · have q := live.resolve_left (not_not.mpr f)
    rw [f, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at eq
    exact (mul_pos (n r hr) (sq_pos_of_ne_zero q)).ne eq
  · have neg : (A - E) * (1 + (Q r / P r) ^ 2) * F r ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr ha) (by positivity))
        (sq_pos_of_ne_zero f)
    exact neg.not_ge (eq.symm ▸ mul_nonneg (n r hr).le (sq_nonneg _))

/-- If P stays positive, a nonpositive Q everywhere would make P increase
despite its zero limit. -/
theorem Radial.lower_some (h : Radial m E V P Q) (d : Regular P Q)
    (v : Source V) (p : ∀ r, 0 < r → 0 < P r) (hE : -m < E) :
    ∃ s : ℝ, 0 < s ∧ 0 < Q s := by
  by_contra! w
  have t : 0 ≤ -P 1 := by
    apply from_right (H := fun r => -P r) one_pos (by simpa using d.rightP.neg)
      (fun r hr => (h.upper r hr).neg)
    intro r hr
    have hx := lt_of_lt_of_le one_pos hr
    exact neg_nonpos.mpr (sub_nonneg.mpr
      ((mul_nonpos_of_nonneg_of_nonpos (by linarith [v.nonpos hx]) (w r hx)).trans
        (div_nonneg (p r hx).le hx.le)))
  linarith [p 1 one_pos]

/-- Strictly below the upper continuum follows from decay. Otherwise rQ increases.
Once positive, it prevents P from tending to zero. -/
theorem Radial.below_mass (h : Radial m E V P Q) (d : Regular P Q)
    (v : Source V) (p : ∀ r, 0 < r → 0 < P r) (hm : 0 < m) : E < m := by
  by_contra! he
  have n : 0 < m + E := by linarith
  have inc : MonotoneOn (fun r => r * Q r) (Ioi 0) := by
    have e (r : ℝ) (hr : 0 < r) : HasDerivAt (fun t => t * Q t)
        (r * (E - m - V r) * P r) r := by
      refine ((hasDerivAt_id' r).mul (h.lower r hr)).congr_deriv ?_
      field_simp
      ring
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
      (fun r hr => (e r hr).continuousAt.continuousWithinAt)
      (fun r hr => (e r (interior_subset hr)).hasDerivWithinAt) ?_
    intro r hr
    have hr' := mem_Ioi.mp (interior_subset hr)
    exact mul_nonneg (mul_nonneg hr'.le (by linarith [v.nonpos hr'])) (p r hr').le
  obtain ⟨s, hs, hq⟩ := h.lower_some d v p (by linarith)
  let K := (m + E) * (s * Q s)
  have kn : 0 < K := mul_pos n (mul_pos hs hq)
  have z' (x : ℝ) (hx : s ≤ x) : K ≤ P x := by
    have t : 0 ≤ (P x - K) / x := by
      apply from_right (H := fun r => (P r - K) / r) (hs.trans_le hx)
        ((d.rightP.sub_const K).div_atTop tendsto_id)
        (fun r hr => ((h.upper r hr).sub_const K).fun_div (hasDerivAt_id' r) hr.ne')
      intro r hr
      have ht := hs.trans_le (hx.trans hr)
      have w : K ≤ (m + E - V r) * (r * Q r) :=
        mul_le_mul (by linarith [v.nonpos ht]) (inc hs ht (hx.trans hr)) (mul_pos hs hq).le
          (by linarith [v.nonpos ht])
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      rw [sub_mul, div_mul_cancel₀ _ ht.ne']
      linarith
    rw [le_div_iff₀ (hs.trans_le hx), zero_mul] at t
    exact sub_nonneg.mp t
  exact kn.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds d.rightP
    (eventually_atTop.2 ⟨s, z'⟩))

end Zitter.BoundElectron
