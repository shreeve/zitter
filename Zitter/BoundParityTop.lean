/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityLadder

/-!
# Accumulation at the positive rest energy and the lower phase barrier
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {n : ℕ}

theorem Ion.limit (v : Ion z V Z) (hk : k ≤ -1 ∨ 1 ≤ k) :
    Tendsto (energyAt k V) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    let y := max x 0
    have p : y ∈ Ico (0 : ℝ) 1 := ⟨le_max_right _ _,max_lt hx one_pos⟩
    obtain ⟨F,h⟩ := v.launch hk ⟨p.1,p.2.le⟩
    obtain ⟨R,a⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
      (v.vanish.eventually (lt_mem_nhds (sub_neg.mpr p.2))))
    obtain ⟨m,i⟩ := exists_nat_gt (F R / π)
    have b (r : ℝ) (hr : R ≤ r) : F r ≤ m * π := by
      refine (phase_down (a R le_rfl).1 hr h.step (fun s hs => ?_)).1
        ((div_lt_iff₀ pi_pos).mp i).le
      rw [← zero_add ((m : ℝ) * π),shift_field,phaseField]
      simp only [mul_zero,sin_zero,cos_zero,add_zero]
      linarith only [(a s hs.1).2]
    filter_upwards [eventually_ge_atTop m] with n hn
    obtain ⟨_,g⟩ := v.mode hk n
    refine lt_of_le_of_lt (le_max_left x 0) ?_
    by_contra! t
    have j := le_of_tendsto g.far (by
      filter_upwards [eventually_ge_atTop R] with r hr using
        (g.order h t ((a r hr).1)).trans (b _ hr))
    have l : (m : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [j,(edge_bounds g.energy).1,mul_le_mul_of_nonneg_right l pi_pos.le]
  intro y hy
  filter_upwards with n
  obtain ⟨_,g⟩ := v.mode hk n
  exact g.energy.2.trans hy

theorem Mode.exceeds (h : Mode k n e V F) (v : Electric z V Z)
    (w : Shot k E V G) (p : e < E) (u : E < 1) (M : ℝ) :
    ∃ x, M ≤ x ∧ π / 4 + n * π ≤ G x := by
  by_contra! j
  have g : Mode k n E V G := by
    refine ⟨w,⟨h.energy.1.trans p.le,u⟩,tail_limit v n w.step ?_⟩
    have b : (n : ℝ) * π < edge e + n * π := by linarith only [(edge_bounds h.energy).1]
    filter_upwards [eventually_ge_atTop M,eventually_gt_atTop 0,
      h.far.eventually (lt_mem_nhds b)] with r hr hx i
    exact ⟨i.le.trans (h.order w p.le hx),(j r hr).le⟩
  exact p.ne (h.unique g)

theorem Mode.bounds (h : Mode k n e V F) (v : Electric z V Z) (hr : 0 < r) :
    startAngle k ≤ F r ∧ -(π / 2) < F r ∧ F r ≤ π / 4 + n * π := by
  obtain ⟨c,R,p,u,q,l⟩ := phase_cut h.index v.subcritical
  obtain ⟨y,a,b⟩ := exists_between h.energy.2
  have s : y ∈ Icc 0 1 := ⟨h.energy.1.trans a.le,b.le⟩
  obtain ⟨L,o⟩ := v.launch h.index s
  obtain ⟨E,i,_,G,d,w⟩ := v.select h.index n s o (h.exceeds v o a b)
    (fun i => (b.ne i).elim) l p u q
  have g : Mode k n E V G := by
    refine ⟨⟨h.index,d,c,p,u,?_⟩,i,tail_limit v n d ?_⟩
    · filter_upwards [Ioc_mem_nhdsGT q] with x hx
      have a := w _ hx.1
      exact abs_le.mpr ⟨by linarith only [a.1.1,p],by linarith only [a.2.2 hx.2]⟩
    filter_upwards [eventually_gt_atTop 0,v.vanish.eventually
      (lt_mem_nhds (sub_neg.mpr i.2))] with x hx a
    exact ⟨(w x hx).2.1.resolve_right (by linarith only [a]), (w x hx).1.2⟩
  have j := h.unique g
  rw [le_antisymm (h.order g.toShot j.le hr) (g.order h.toShot j.ge hr)]
  exact ⟨(w _ hr).1.1,phase_open (v.phase _ h.index) i.1 d (fun _ t => (w _ t).1.1) hr,
    (w _ hr).1.2⟩

end Zitter.BoundElectron.Parity
