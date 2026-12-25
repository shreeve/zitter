/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPartner

/-!
# Strict spin-orbit ordering without differentiability of the charge law
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem positive_field (hz : 0 < μ.real univ) (hu : μ.real univ < 1) :
    ∃ r, 0 < r ∧ 0 < derivWithin (shells μ) (Ici r) r := by
  have f := orbital_spec μ one_pos hz hu
  by_contra! h
  have j : MonotoneOn (fun x => -shells μ x) (Ioi 0) := by
    apply increasing_right (potential_continuous f.concave).neg
    intro r hr
    obtain ⟨v,d,_⟩ := f.potential_right hr
    exact ⟨_, d.neg, neg_nonneg.mpr
      ((d.derivWithin (uniqueDiffWithinAt_Ici r)).ge.trans (h r hr))⟩
  have y : 0 ≤ shells μ 1 := by
    apply le_of_tendsto_of_tendsto (shells_vanish μ) tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    exact neg_le_neg_iff.mp (j (mem_Ioi.mpr one_pos) (mem_Ioi.mpr (one_pos.trans_le hr)) hr)
  have w := positive_charge μ hz
  unfold effective at w
  linarith only [w,y]

/-- The state with j = k + 1/2 lies strictly higher than the one with
j = k - 1/2 at the bottom of these two channels. -/
theorem spinOrbit_pos (hk : 1 ≤ k) (hz : 0 < μ.real univ) (hu : μ.real univ < 1) :
    0 < spinOrbitGap μ k := by
  let V := shells μ
  let e := channelEnergy μ k
  have f := orbital_spec μ one_pos hz hu
  obtain ⟨_, x, P, Q, h, l, p, _⟩ := channel_minimum μ (Or.inr hk) hz hu
  obtain ⟨_, y, A, D, g, m, q, _⟩ :=
    channel_minimum μ (k := -(k + 1)) (Or.inl (by linarith)) hz hu
  let Y := partnerRatio k e V P Q
  let H := fun r => (2 * k + 1) * r * derivWithin V (Ici r) r /
    angularScale 1 e V r ^ 2 / (1 + Y r ^ 2)
  have t (r : ℝ) (hr : 0 < r) : 0 < angularScale 1 e V r := by
    rw [angularScale_eq]
    exact mul_pos (by unfold e V; linarith only [x.1,f.source.nonpos hr]) hr
  have c : ContinuousOn Y (Ioi 0) := by
    have u : ContinuousOn (angularScale 1 e V) (Ioi 0) :=
      (continuousOn_const.mul continuousOn_id).add (f.concave.continuousOn isOpen_Ioi)
    exact (show ContinuousOn (fun r => Q r / P r) (Ioi 0) from fun r hr =>
      (h.ratio_slope hr (p r hr).1).continuousAt.continuousWithinAt).add
        (continuousOn_const.div u (fun _ hr => (t _ hr).ne'))
  have d (r : ℝ) (hr : 0 < r) : HasDerivWithinAt V (derivWithin V (Ici r) r) (Ici r) r :=
    (f.potential_right hr).choose_spec.1.differentiableWithinAt.hasDerivWithinAt
  have a (r : ℝ) (hr : 0 < r) : 0 ≤ H r := by
    have i : 0 ≤ derivWithin V (Ici r) r :=
      (f.source.potential.mono (Ici_subset_Ioi.mpr hr)).derivWithin_nonneg
    have := zero_lt_one.trans_le hk
    unfold H
    positivity
  have u := g.circular_origin m (by linarith) y (fun r hr => ⟨(q r hr).1, (q r hr).2.1⟩)
    (shells_above_point μ) hu
  have b := g.trial_phase (E := e) (H := H) m f.source (by linarith only [y.1])
    (fun r hr => (q r hr).1) c
    (fun _ hr => h.partner_slope (p _ hr).1 hr (t _ hr) (d _ hr)) a
    (h.partner_end l x.1 f.source p self_mem_nhdsWithin m.leftP m.leftQ u)
    (h.partner_end l x.1 f.source p (eventually_gt_atTop _) m.rightP m.rightQ
      ((m.rightP.pow 2).div_atTop tendsto_id))
  apply sub_pos.mpr
  refine b.1.lt_of_ne ?_
  intro eq
  obtain ⟨r,hr,j⟩ := positive_field hz hu
  have i : 0 < H r := by
    have := t r hr
    have := zero_lt_one.trans_le hk
    change 0 < derivWithin V (Ici r) r at j
    unfold H
    positivity
  exact i.ne (b.2 eq.symm _ hr).symm

end Zitter.BoundElectron
