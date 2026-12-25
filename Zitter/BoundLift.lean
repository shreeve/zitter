/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundThreshold

/-!
# Reconstructing the radial electron from the trapped ratio
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {z m E r : ℝ} {P Q y V : ℝ → ℝ}

/-- Recover the large component by integrating its logarithmic derivative.
Its positive value at one fixes an irrelevant overall scale. -/
theorem radial_lift (m E : ℝ) (c : ContinuousOn V (Ioi 0))
    (d : ∀ r, 0 < r → HasDerivAt y (ratioField m E V r (y r)) r) :
    ∃ P : ℝ → ℝ, P 1 = 1 ∧ (∀ r, 0 < r → 0 < P r) ∧
      Radial m E V P (fun r => y r * P r) := by
  let f := fun r : ℝ => 1 / r - (m + E - V r) * y r
  let P := fun r => exp (∫ s in (1 : ℝ)..r, f s)
  have g : ContinuousOn y (Ioi 0) := fun _ h => (d _ h).continuousAt.continuousWithinAt
  have u : ContinuousOn f (Ioi 0) := (continuousOn_const.div continuousOn_id
    (fun _ h => (mem_Ioi.mp h).ne')).sub ((continuousOn_const.sub c).mul g)
  have p (r : ℝ) (hr : 0 < r) : HasDerivAt P (P r * f r) r := by
    have i : IntervalIntegrable f volume 1 r := by
      apply ContinuousOn.intervalIntegrable
      exact u.mono (fun _ h => (lt_min one_pos hr).trans_le h.1)
    have q := intervalIntegral.integral_hasDerivAt_right i
      (u.stronglyMeasurableAtFilter isOpen_Ioi r hr) (u.continuousAt (lt_mem_nhds hr))
    exact q.exp
  refine ⟨P, by simp [P], fun _ _ => exp_pos _, ?_, ?_⟩
  · intro r hr
    apply (p r hr).congr_deriv
    unfold f
    ring
  · intro r hr
    refine ((d _ hr).mul (p r hr)).congr_deriv ?_
    unfold ratioField f
    ring

/-- A comparison profile with doubled mass dominates P on the inner interval, even for
a singular charge measure. -/
theorem Radial.left_comparison (h : Radial m E V P Q)
    (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (he : -m < E) (hE : E < m)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0) (p : ∀ r, 0 < r → 0 < P r)
    (q : ∀ r, 0 < r → 0 ≤ Q r ∧ Q r ≤ ratio z * P r) :
    MonotoneOn (fun r => P r / ground (2 * m) z r) (Ioi 0) := by
  have b (r : ℝ) (hr : 0 < r) :=
    (h.upper r hr).fun_div (ground_deriv (2 * m) z hr) (ground_pos (2 * m) z hr).ne'
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (fun _ hr => (b _ hr).continuousAt.continuousWithinAt)
    (fun _ hr => (b _ (interior_subset hr)).hasDerivWithinAt) ?_
  intro r hr
  have u : 0 < r := interior_subset hr
  have v := w r u
  have i : 0 < m + E - V r := by linarith [v.2]
  have mg := mul_pos hm (root_pos hz hu)
  have k : (m + E - V r) * ratio z ≤ (1 - root z) / r + 2 * m * z := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (show m + E - V r ≤ 2 * m + 2 * m * root z - point z r by linarith [v.1])
      (ratio_pos hz).le) ?_
    unfold point
    field_simp
    linarith only [ratio_left hz hu, congrArg (· * (2 * m * r)) (ratio_right z)]
  apply div_nonneg _ (sq_nonneg _)
  have t : (root z / r - 2 * m * z) * P r ≤ P r / r - (m + E - V r) * Q r := by
    simp only [div_eq_mul_inv] at k ⊢
    linarith only [mul_le_mul_of_nonneg_right k (p r u).le,
      mul_le_mul_of_nonneg_left (q r u).2 i.le]
  linarith only [mul_le_mul_of_nonneg_right t (ground_pos (2 * m) z u).le]

theorem Radial.left_lift (h : Radial m E V P Q)
    (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (he : -m < E) (hE : E < m)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0) (p : ∀ r, 0 < r → 0 < P r)
    (q : ∀ r, 0 < r → 0 ≤ Q r ∧ Q r ≤ ratio z * P r) :
    Tendsto P (𝓝[>] 0) (𝓝 0) ∧ Tendsto Q (𝓝[>] 0) (𝓝 0) := by
  have a := h.left_comparison hm hz hu he hE w p q
  have l : Tendsto P (𝓝[>] 0) (𝓝 0) := by
    have j := (ground_regular (by positivity : 0 < 2 * m) hz hu).leftP.const_mul
      (P 1 / ground (2 * m) z 1)
    rw [mul_zero] at j
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds j ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx using (p x hx).le
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with r hr r'
      exact (div_le_iff₀ (ground_pos (2 * m) z hr)).mp
        (a hr (mem_Ioi.mpr one_pos) (mem_Iio.mp r').le)
  refine ⟨l, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using l.const_mul (ratio z)) ?_ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx using (q x hx).1
  · filter_upwards [self_mem_nhdsWithin] with x hx using (q x hx).2

/-- A tail estimate uniform under perturbations that preserve a positive binding energy. -/
theorem Radial.right_comparison (h : Radial m E V P Q)
    (he : -m < E) (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (p : ∀ r, 0 < r → 0 < P r) (q : ∀ r, 0 < r → 0 ≤ Q r)
    (hr : 0 < r) (k : 2 + z ≤ r * (m - E)) (hb : E < m) :
    AntitoneOn (fun s => s * (P s + Q s)) (Ici r) := by
  have d (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun s => s * (P s + Q s))
        ((2 + s * (E - m - V s)) * P s - s * (m + E - V s) * Q s) s := by
    refine ((hasDerivAt_id' s).mul ((h.upper _ hs).add (h.lower _ hs))).congr_deriv ?_
    rw [Pi.add_apply]
    field_simp
    ring
  apply downstream hr d
  intro s hsr
  have hs := hr.trans_le hsr
  have v := (div_le_iff₀ hs).mp (w s hs).1
  have n : 2 + s * (E - m - V s) ≤ 0 := by
    linarith only [v, k.trans (mul_le_mul_of_nonneg_right hsr (sub_nonneg.mpr hb.le))]
  exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg n (p _ hs).le).trans
    (mul_nonneg (mul_nonneg hs.le (by linarith [(w s hs).2])) (q s hs)))

theorem Radial.right_lift (h : Radial m E V P Q)
    (hz : 0 < z) (he : -m < E) (hb : E < m)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (p : ∀ r, 0 < r → 0 < P r) (q : ∀ r, 0 < r → 0 ≤ Q r) :
    Tendsto P atTop (𝓝 0) ∧ Tendsto Q atTop (𝓝 0) := by
  let R := (2 + z) / (m - E)
  have hR : 0 < R := div_pos (by positivity) (sub_pos.mpr hb)
  have a := h.right_comparison he w p q hR ((div_le_iff₀ (sub_pos.mpr hb)).mp le_rfl) hb
  have t : Tendsto (fun x : ℝ => R * (P R + Q R) / x) atTop (𝓝 0) :=
    tendsto_id.const_div_atTop _
  have u (s : ℝ) (hs : R ≤ s) : P s + Q s ≤ R * (P R + Q R) / s :=
    (le_div_iff₀ (hR.trans_le hs)).mpr (by
      rw [mul_comm]
      exact a (mem_Ici.mpr le_rfl) hs hs)
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with s hs using (p _ hs).le
    · filter_upwards [eventually_ge_atTop R] with s hs
      exact (le_add_of_nonneg_right (q _ (hR.trans_le hs))).trans (u _ hs)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with s hs using q _ hs
    · filter_upwards [eventually_ge_atTop R] with s hs
      exact (le_add_of_nonneg_left (p _ (hR.trans_le hs)).le).trans (u _ hs)

end Zitter.BoundElectron
