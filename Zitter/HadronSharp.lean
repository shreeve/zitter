/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HadronBounds

/-!
# Sharpness with strictly positive, finite spectral masses

For 0 < a < c, slide the lower of two atoms from zero to a. Enforcing the
first two moments fixes the other atom and both weights. Their HVP averages
sweep the whole allowed interval, up to limits. This result uses only
positivity. A threshold or other information can shrink the interval.
-/

noncomputable section
namespace Zitter.Hadronic
open Set MeasureTheory Filter Topology

variable {a c x : ℝ}

/-- Possible normalized responses with fixed moments and finite nonzero masses. -/
def responses (a c : ℝ) : Set ℝ :=
  {v | ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ Moments ν a c ∧
    (∀ᵐ y ∂ν, 0 < y) ∧ (∫ y, weight y ∂ν) = v}

private def other (a c x : ℝ) := a + a*(c-a)/(a-x)

private def share (a c x : ℝ) := (a-x)^2/((a-x)^2 + a*(c-a))

private def pair (a c x : ℝ) :=
  (1-share a c x)*weight x + share a c x * weight (other a c x)

private theorem other_pos (ha : 0 < a) (hac : a < c) (hx : x ≤ a) :
    0 < other a c x :=
  add_pos_of_pos_of_nonneg ha (div_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hac.le))
    (sub_nonneg.mpr hx))

private theorem share_range (ha : 0 < a) (hac : a < c) (x : ℝ) :
    share a c x ∈ Icc (0 : ℝ) 1 := by
  unfold share
  have h := mul_pos ha (sub_pos.mpr hac)
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

private theorem pair_ok (ha : 0 < a) (hac : a < c) (hx : x ∈ Ioo 0 a) :
    pair a c x ∈ responses a c := by
  have hz := other_pos ha hac hx.2.le
  obtain ⟨ν,hν,hs,hi,he⟩ := two_atoms x (other a c x) (share_range ha hac x)
  have pos : ∀ᵐ y ∂ν, 0 < y := by
    filter_upwards [hs] with y hy
    exact hy.elim (fun e => e.symm ▸ hx.1) (fun e => e.symm ▸ hz)
  refine ⟨ν,hν,⟨ha,pos.mono (fun _ h => h.le),hi _,?_,?_⟩,pos,he _⟩
  all_goals
    have h := mul_pos ha (sub_pos.mpr hac)
    have l := sub_pos.mpr hx.2
    have n : 0 < (a-x)^2 + a*(c-a) := by positivity
    rw [he]
    unfold share other
    field_simp
    ring

private theorem pair_cont (ha : 0 < a) (hac : a < c) :
    ContinuousOn (pair a c) (Icc 0 a) := by
  have pc : Continuous (share a c) := by
    unfold share
    have g : Continuous (fun u : ℝ => (a-u)^2) := by fun_prop
    exact g.div (g.add continuous_const) fun _ =>
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos ha (sub_pos.mpr hac))).ne'
  refine (continuousOn_const.sub pc.continuousOn |>.mul
    (weight_continuous.mono Icc_subset_Ici_self)).add ?_
  intro x hx
  rcases hx.2.eq_or_lt with e|e
  · subst x
    have z : share a c a = 0 := by simp [share]
    change Tendsto (fun u => share a c u * weight (other a c u)) _
      (𝓝 (share a c a * weight (other a c a)))
    rw [z,zero_mul]
    have t := pc.continuousWithinAt (s := Icc 0 a) (x := a) |>.tendsto
    rw [z] at t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu using mul_nonneg
        (share_range ha hac u).1 (weight_range (other_pos ha hac hu.2).le).1
    · filter_upwards [self_mem_nhdsWithin] with u hu using mul_le_of_le_one_right
        (share_range ha hac u).1 (weight_range (other_pos ha hac hu.2).le).2
  · have oc : ContinuousAt (other a c) x := by
      unfold other
      exact continuousAt_const.add (continuousAt_const.div
        (continuousAt_const.sub continuousAt_id) (sub_pos.mpr e).ne')
    exact pc.continuousWithinAt.mul ((weight_continuous.continuousAt
      (Ici_mem_nhds (other_pos ha hac hx.2))).comp oc).continuousWithinAt

private theorem endpoints (ha : 0 < a) (hac : a < c) :
    pair a c a = 1 - a*correction a ∧ pair a c 0 = 1 - a*correction c := by
  have hc := ha.trans hac
  have z : other a c 0 = c := by unfold other; field_simp; ring
  have p : share a c 0 = a/c := by
    unfold share
    have h : 0 < (a-0)^2 + a*(c-a) :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos ha (sub_pos.mpr hac))
    field_simp
    ring
  constructor
  · simp [pair, share, weight_formula ha]
  · rw [pair, z, p, weight_zero, weight_formula hc]
    field_simp
    ring

/-- Exact interval in the sense of limits. Both ends can be approached
with finite positive masses, even if neither is attained. -/
theorem sharp_interval (ha : 0 < a) (hac : a < c) :
    closure (responses a c) = Icc (1 - a*correction a) (1 - a*correction c) := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ isClosed_Icc
    rintro _ ⟨ν,hν,h,_,rfl⟩
    exact three_moments h
  · have h := pair_cont ha hac
    have t := intermediate_value_Icc' ha.le h
    rw [(endpoints ha hac).1, (endpoints ha hac).2] at t
    rw [← closure_Ioo ha.ne] at h t
    refine t.trans (h.image_closure.trans (closure_mono ?_))
    rintro _ ⟨x,hx,rfl⟩
    exact pair_ok ha hac hx

/-- Every strictly intermediate response is obtained without taking limits. -/
theorem interior_attained (ha : 0 < a) (hac : a < c) :
    Ioo (1 - a*correction a) (1 - a*correction c) ⊆ responses a c := by
  intro z hz
  obtain ⟨l,r⟩ := endpoints ha hac
  rw [← l, ← r] at hz
  obtain ⟨x,hx,rfl⟩ := intermediate_value_Icc' ha.le (pair_cont ha hac)
    (Ioo_subset_Icc_self hz)
  exact pair_ok ha hac ⟨hx.1.lt_of_ne (by rintro rfl; exact lt_irrefl _ hz.2),
    hx.2.lt_of_ne (by rintro rfl; exact lt_irrefl _ hz.1)⟩

end Zitter.Hadronic
