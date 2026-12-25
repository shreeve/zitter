/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundChannelOrder
import Zitter.BoundFiniteLevels

/-!
# Finiteness of the probability for every regular solution in the mass gap
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k E e z r x y a b s t u : ℝ} {V F G P Q : ℝ → ℝ}

variable {m : ℝ} {A D : ℝ → ℝ}

theorem Channel.core_int (h : Channel k m E V P Q) (b : Regular P Q) (R : ℝ) :
    IntegrableOn (density P Q) (Ioc 0 R) := by
  let U := fun x => if x = 0 then (0 : ℝ) else density P Q x
  have y (x : ℝ) (hx : 0 < x) : U x = density P Q x := by simp [U, hx.ne']
  have c : ContinuousOn U (Ici 0) := by
    intro r hr
    rcases (mem_Ici.mp hr).eq_or_lt with rfl|j
    · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, show U 0 = 0 by simp [U]]
      exact b.density_limits.1.congr'
        (by filter_upwards [self_mem_nhdsWithin] with x hx using (y x hx).symm)
    apply ContinuousAt.continuousWithinAt
    exact (h.density_step j).continuousAt.congr
      (by filter_upwards [lt_mem_nhds j] with x hx using (y x hx).symm)
  exact ((c.mono (show Icc (0 : ℝ) R ⊆ Ici 0 from Icc_subset_Ici_self)).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self).congr_fun (fun r hr => y r hr.1) measurableSet_Ioc

theorem Channel.flow_step (h : Channel k m E V P Q) (hr : 0 < r) :
    HasDerivAt (flow P Q) (2 * (E - V r) * balance P Q r - 2 * m * density P Q r) r := by
  refine (((h.upper r hr).const_mul 2).mul (h.lower r hr)).congr_deriv ?_
  unfold balance density
  field_simp
  ring

theorem Channel.normal (h : Channel k m E V P Q) (b : Regular P Q)
    (hz : 0 < z) (he : |E| < m)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0) :
    IntegrableOn (density P Q) (Ioi 0) ∧ 0 < weight P Q := by
  let R := 2 * z / (m - |E|)
  have d := sub_pos.mpr he
  have l : 0 < R := by unfold R; positivity
  let B := fun r => 2 * (E - V r) * balance P Q r - 2 * m * density P Q r
  have p (x : ℝ) (hx : R < x) : (m - |E|) * density P Q x ≤ -B x := by
    have v := potential_absolute l hx.le hz (w x (l.trans hx))
    have e : z / R = (m - |E|) / 2 := by unfold R; field_simp
    rw [e] at v
    have q := mul_le_mul ((abs_sub E (V x)).trans (add_le_add le_rfl v))
      (balance_abs P Q x) (abs_nonneg _) (by positivity)
    rw [← abs_mul] at q
    unfold B
    linarith only [(le_abs_self _).trans q]
  have t : IntegrableOn B (Ioi R) :=
    integrableOn_Ioi_deriv_of_nonpos' (fun x hx => h.flow_step (l.trans_le hx))
      (fun x hx => by
        have q := mul_nonneg d.le (show 0 ≤ density P Q x by unfold density; positivity)
        exact neg_nonneg.mp (q.trans (p x hx)))
      (by simpa only [flow, mul_zero] using! (b.rightP.const_mul 2).mul b.rightQ)
  have j : IntegrableOn (density P Q) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi l.le]
    apply (h.core_int b R).union
    have c : ContinuousOn (density P Q) (Ioi R) :=
      fun _ hx => (h.density_step (l.trans hx)).continuousAt.continuousWithinAt
    apply (t.integrable.neg.div_const (m - |E|)).mono'
      (c.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ density P Q x by unfold density; positivity)]
    exact (le_div_iff₀' d).mpr (p x hx)
  refine ⟨j, ?_⟩
  obtain ⟨r, hr, hn⟩ := b.live
  have hp : 0 < density P Q r := by
    unfold density
    rcases hn with hp | hq
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hp) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hq)
  apply (integral_pos_iff_support_of_nonneg (fun _ => add_nonneg (sq_nonneg _)
    (sq_nonneg _)) j).mpr
  rw [Measure.restrict_apply' measurableSet_Ioi]
  apply Measure.measure_pos_of_mem_nhds volume (x := r)
  exact inter_mem ((h.density_step hr).continuousAt.eventually_ne hp.ne') (lt_mem_nhds hr)

end Zitter.BoundElectron
