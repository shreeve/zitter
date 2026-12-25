/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSingleCross

/-!
# A directional test for a change of potential confined to an annulus
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {Z q a₀ E₀ e₀ : ℝ} {W F G Y : ℝ → ℝ}

/-- With the upper energy held fixed, a single crossing fixes the
direction of the lower shift. The second implication needs the
potential to agree with the point near zero. No constraint at large
radius other than the force and potential bounds is needed. -/
theorem ForceBand.one_cross (v : ForceBand Z z V)
    (hk : 1 ≤ k) (hq : 0 < q) (hj : q ≤ Z)
    (i : IsLeast (channelLevels k V) e)
    (j : IsLeast (channelLevels (-(k + 1)) V) (root (q / (k + 1))))
    (w : ¬ EqOn V (point q) (Ioi 0)) :
    (NoRise V (point q) → channelEnergy (singleShell q 0) k < e) ∧
    (NoRise (point q) V → (∀ᶠ r in 𝓝[>] 0, V r = point q r) →
      e < channelEnergy (singleShell q 0) k) := by
  obtain ⟨x,hx,b,P,Q,h,l,o⟩ := v.minimum (Or.inr hk)
  obtain ⟨E,_,d,A,D,f,m,y⟩ := v.minimum (k := -(k + 1)) (Or.inl (by linarith))
  rw [i.unique b]
  have a := d.unique j
  have np : 0 < k + 1 := by linarith only [hk]
  have qu := hj.trans_lt v.subcritical
  have ta := div_pos hq np
  have tb := (div_lt_one np).mpr (by linarith only [hk,qu] : q < k + 1)
  have tq := mul_div_cancel₀ q np.ne'
  obtain ⟨g,u,hg,hp,h₁,h₂,_⟩ := pointGap_roots hk hq qu
  rw [nodal_point_energy hk hq qu hg hp h₁ h₂]
  have p (r : ℝ) (hr : 0 < r) := (o _ hr).1
  have c (r : ℝ) (hr : 0 < r) := And.intro (y r hr).1 ((y r hr).2.2 (neg_lt_zero.mpr np))
  have t (r : ℝ) (hr : 0 < r) := f.side_angle m c np ta tb a tq hr
  have ne (t : ∀ r, 0 < r → D r / A r = ratio (q / (k + 1))) : False := by
    have g₀ := (f.circular_unique (fun _ hr => (y _ hr).1) v.vanish ta tb t).1
    rw [tq] at g₀
    exact w g₀
  constructor
  · intro s
    have g₀ := h.coulomb_gap_of l f p (fun _ hr => (y _ hr).1)
      (fun r hr => ⟨div_nonneg (c r hr).2 (c r hr).1.le,(t r hr).1 (s.either_side r)⟩)
      (fun _ hr => (v.box _ hr).2) (by linarith only [hx.1]) hk hq qu hg hp h₁ h₂
    dsimp only at g₀
    have gt := g₀.1.lt_of_ne (ne ∘ g₀.2)
    linarith only [gt,a]
  intro s h₀
  have core : Tendsto (effective V) (𝓝[>] 0) (𝓝 q) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin,h₀] with r hr h₃
    have rp := mem_Ioi.mp hr
    rw [effective,h₃,point]
    field_simp
  have below (r : ℝ) (hr : 0 < r) := (t r hr).2 (s.either_side r)
  have inner : ∀ᶠ r in 𝓝[>] 0, turnRatio (D r / A r) (ratio (q / (k + 1))) ≤
      (q - q) / (k + 1) := by
    obtain ⟨R,iR,hR⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h₀
    filter_upwards [Ioc_mem_nhdsGT iR] with r hr
    have b₁ := (t r hr.1).1 (Or.inl (fun y hy j => (hR ⟨hy,j.trans hr.2⟩).ge))
    rw [le_antisymm b₁ (below r hr.1)]
    simp [turnRatio]
  have g₀ := v.reverse_bound h l f m p (fun r hr => ⟨(c r hr).1,(y r hr).2.1,(c r hr).2⟩)
    hx.1 hk hq hj a hg hp h₁ h₂ below core le_rfl qu inner
  exact g₀.1.lt_of_ne (ne ∘ g₀.2)

end Zitter.BoundElectron
