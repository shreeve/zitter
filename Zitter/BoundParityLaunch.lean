/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityShot

/-!
# Regular solutions for every energy in the positive gap
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

theorem bottom_cut (v : Electric z V Z) (h : (2 - a) * R + z ≤ |k| * sin (2 * c))
    (l : a ≤ 0) (he : a ≤ e) (hr : 0 < r) (i : r ≤ R) :
    0 ≤ phaseField k e V r (startAngle k - c) := by
  rw [phaseField,div_mul_eq_mul_div,sub_eq_add_neg (startAngle k) c,
     (start_turn k _).1,mul_neg,sin_neg]
  apply nonneg_of_mul_nonneg_left _ hr
  rw [add_mul,div_mul_cancel₀ _ hr.ne']
  linarith only [h,i,hr,v.pos,mul_le_mul_of_nonneg_right he hr.le,
    mul_le_mul_of_nonpos_left i l,
    mul_nonpos_of_nonpos_of_nonneg (v.box _ hr).2 hr.le,
    mul_le_mul_of_nonneg_right (cos_le_one (2 * (startAngle k + -c))) hr.le]

theorem top_cut (v : Electric z V Z) (h : (2 - a) * R + z ≤ |k| * sin (2 * c))
    (l : a ≤ 0) (he : e ≤ 1 - a) (hr : 0 < r) (i : r ≤ R) :
    phaseField k e V r (startAngle k + c) ≤ 0 := by
  have w := (v.box r hr).1
  rw [phaseField,div_mul_eq_mul_div,(start_turn k _).1]
  rw [point] at w
  field_simp at w ⊢
  linarith only [i,w,h,mul_le_mul_of_nonneg_left he hr.le,
    mul_le_mul_of_nonpos_right i l,
    mul_le_mul_of_nonneg_left (neg_one_le_cos (2 * (startAngle k + c))) hr.le]

theorem Electric.launch_wide (v : Electric z V Z) (hk : k ≤ -1 ∨ 1 ≤ k)
    (al : a ≤ 0) (he : e ∈ Icc a (1 - a))
    (p : 0 < c) (u : c < π / 4) (hR : 0 < R) (h : (2 - a) * R + z ≤ |k| * sin (2 * c)) :
    ∃ F, Shot k e V F ∧ ∀ r ∈ Ioc 0 R, F r ∈ Icc (startAngle k - c) (startAngle k + c) := by
  obtain ⟨f,i,d,t⟩ := phase_family k hR v.pos v.box v.cont
  let S := Icc (startAngle k - c) (startAngle k + c)
  let T := fun r : Ioc (0 : ℝ) R => {x : ℝ | f (e,x) r ∈ S}
  have j (r : Ioc (0 : ℝ) R) : IsClosed (T r) :=
    isClosed_Icc.preimage ((t _ r.property.1).comp (continuous_const.prodMk continuous_id))
  have n (l : Finset (Ioc (0 : ℝ) R)) : (S ∩ ⋂ r ∈ l, T r).Nonempty := by
    obtain ⟨a,ha,hl⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ R ∧ ∀ r ∈ l, a ≤ (r : ℝ) := by
      have e₁ : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ r ∈ l, a ≤ (r : ℝ) :=
        (eventually_all_finset l).mpr (fun r _ =>
          mem_nhdsWithin_of_mem_nhds (ge_mem_nhds r.property.1))
      obtain ⟨x,hx,xl⟩ := (e₁.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT hR))).exists
      exact ⟨_,xl.1,xl.2,hx⟩
    obtain ⟨F,o,b⟩ := phase_global k e ha v.pos v.box v.cont (startAngle k)
    have y (r : ℝ) (ar : a ≤ r) (j : r ≤ R) : F r ∈ S := by
      refine ⟨(phase_up ha ar b (fun x hx => bottom_cut v h al he.1
        (ha.trans_le hx.1) (hx.2.trans j))).1 ?_,
        (phase_down ha ar b (fun x hx => top_cut v h al he.2 (ha.trans_le hx.1)
          (hx.2.trans j))).1 ?_⟩ <;>
        rw [o] <;> linarith only [p]
    refine ⟨F R,y R hl.1 le_rfl,mem_iInter₂.mpr ?_⟩
    intro r hr
    change f (e,F R) r ∈ S
    rw [ray_phase_unique hR (d _) b (i _) r.property.1]
    exact y _ (hl.2 r hr) r.property.2
  obtain ⟨x,_,b⟩ := isCompact_Icc.inter_iInter_nonempty T j n
  refine ⟨f (e,x),⟨hk,d _,c,p,u,?_⟩,fun r hr => ?_⟩
  case refine_2 =>
    have y : f (e,x) r ∈ S := mem_iInter.mp b ⟨r,hr⟩
    exact y
  filter_upwards [Ioc_mem_nhdsGT hR] with r hr
  have y : f (e,x) r ∈ S := mem_iInter.mp b ⟨r,hr⟩
  exact abs_le.mpr ⟨by linarith only [y.1],by linarith only [y.2]⟩

theorem Electric.launch_band (v : Electric z V Z) (hk : k ≤ -1 ∨ 1 ≤ k)
    (al : a ≤ 0) (he : e ∈ Icc a 1)
    (p : 0 < c) (u : c < π / 4) (hR : 0 < R) (h : (2 - a) * R + z ≤ |k| * sin (2 * c)) :
    ∃ F, Shot k e V F ∧ ∀ r ∈ Ioc 0 R, F r ∈ Icc (startAngle k - c) (startAngle k + c) :=
  v.launch_wide hk al ⟨he.1,he.2.trans (by linarith only [al])⟩ p u hR h

theorem Electric.launch_cut (v : Electric z V Z) (hk : k ≤ -1 ∨ 1 ≤ k) (he : e ∈ Icc 0 1)
    (p : 0 < c) (u : c < π / 4) (hR : 0 < R) (h : 2 * R + z ≤ |k| * sin (2 * c)) :
    ∃ F, Shot k e V F ∧ ∀ r ∈ Ioc 0 R, F r ≤ startAngle k + c := by
  obtain ⟨F,s,i⟩ := v.launch_band hk le_rfl he p u hR (by simpa using h)
  exact ⟨F,s,fun _ hr => (i _ hr).2⟩

theorem Electric.launch (v : Electric z V Z) (hk : k ≤ -1 ∨ 1 ≤ k) (he : e ∈ Icc 0 1) :
    ∃ F, Shot k e V F := by
  obtain ⟨_,_,p,u,hR,h⟩ := phase_cut hk v.subcritical
  obtain ⟨F,y,_⟩ := v.launch_cut hk he p u hR h
  exact ⟨F,y⟩

end Zitter.BoundElectron.Parity
