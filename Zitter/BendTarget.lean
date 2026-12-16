/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BendIntegralLimit

/-!
# Choosing the polarization exactly

At fixed rounding e the start of the bend L is a continuous
control. Hold the target spin fixed, bracket it by two limiting
profiles, and use the one with later bending to bound the width.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {s ε : ℝ}

private theorem order_limits {f g : ℝ → ℝ} {a b : ℝ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 a)) (hg : Tendsto g (𝓝[>] 0) (𝓝 b)) (h : a < b) :
    ∀ᶠ e in 𝓝[>] 0, f e < g e := by
  obtain ⟨v,p,q⟩ := exists_between h
  filter_upwards [hf.eventually (gt_mem_nhds p), hg.eventually (lt_mem_nhds q)] with e he u
  exact lt_trans he u

private theorem bend_bracket (hs : 0 < s) (hu : s < 1) (hε : 0 < ε) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ 1 - exp (-a) < s ∧ s < 1 - exp (-b) ∧
      2 * (1 - (b + 1) * exp (-b)) < 2 * (s + (1 - s) * log (1 - s)) + ε := by
  let c := -log (1 - s)
  have p : 0 < 1 - s := sub_pos.mpr hu
  have h : 0 < c := neg_pos.mpr (log_neg p (by linarith))
  have eq : exp (-c) = 1 - s := by simp [c, exp_log p]
  have u : 2 * (1 - (c + 1) * exp (-c)) < 2 * (s + (1 - s) * log (1 - s)) + ε := by
    rw [eq]
    unfold c
    linarith
  have d : Continuous (fun b : ℝ => 2 * (1 - (b + 1) * exp (-b))) := by fun_prop
  have k : ∀ᶠ b in 𝓝[>] c, 2 * (1 - (b + 1) * exp (-b)) < 2 * (s + (1 - s) * log (1 - s)) + ε :=
    ((d.tendsto c).eventually (gt_mem_nhds u)).filter_mono nhdsWithin_le_nhds
  obtain ⟨b,hb,q⟩ := (k.and self_mem_nhdsWithin).exists
  have t : c < b := q
  refine ⟨c / 2, b, half_pos h, (half_lt_self h).trans t, ?_, ?_, hb⟩
  · linarith [exp_lt_exp.mpr (neg_lt_neg (half_lt_self h))]
  linarith [exp_lt_exp.mpr (neg_lt_neg t)]

/-- A finite pair of parameters for every strictly interior spin
fraction and every positive tolerance in the second moment. -/
theorem bend_target (hs : 0 < s) (hu : s < 1) (hε : 0 < ε) :
    ∃ e L : ℝ, 0 < e ∧ e ≤ L ∧
      (∫ z in Ioi 0, bendFlux e L z) = s * (∫ z in Ioi 0, bendNumber e L z) ∧
      (∫ z in Ioi 0, z ^ 2 * bendNumber e L z) <
        (2 * (s + (1 - s) * log (1 - s)) + ε) * ∫ z in Ioi 0, bendNumber e L z := by
  obtain ⟨a,b,ha,hab,H,K,R⟩ := bend_bracket hs hu hε
  have hb := ha.trans hab
  let M := 2 * (s + (1 - s) * log (1 - s)) + ε
  have n := bend_number_limit hb
  have p := order_limits (bend_spin_limit ha) (n.const_mul s) (by rwa [mul_one])
  have q := order_limits (n.const_mul s) (bend_spin_limit hb) (by rwa [mul_one])
  have w := order_limits (bend_second_limit hb) (n.const_mul M) (by rw [mul_one]; exact R)
  have t : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e ∧ e < a := by
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds ha).filter_mono nhdsWithin_le_nhds]
      with e he h using ⟨he,h⟩
  obtain ⟨e, ⟨he,ea⟩, hp, hq, hw⟩ := (t.and (p.and (q.and w))).exists
  obtain ⟨L, ⟨al,lb⟩, h⟩ := intermediate_value_Icc hab.le
    (bendFlux_total_continuous he).continuousOn
    (show s * (∫ z in Ioi 0, bendNumber e b z) ∈ Icc _ _ from ⟨hp.le, hq.le⟩)
  have el := ea.le.trans al
  have mass : (∫ z in Ioi 0, bendNumber e L z) = ∫ z in Ioi 0, bendNumber e b z := by
    rw [bend_mass_balance he el, bend_mass_balance he (el.trans lb)]
  refine ⟨e,L,he,el,?_⟩
  rw [mass]
  exact ⟨h,(bend_second_mono he el lb).trans_lt hw⟩

end Zitter.SelfField
