/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainPeak

/-!
# The exceptional eleventh power

Of the ten phase levels, nine lie below both reversals and the
highest is above them. The level sets are ordered even though the
phase itself is not monotone.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Mixed
open Cut


variable {u w v x α : ℝ} {n : ℕ}
variable (hu : u ∈ Icc (0.00483633159 : ℝ) 0.00483633181)
  (hw : w ∈ Icc (0.000287566 : ℝ) 0.000287604)

private theorem first :
    project 10.6 < cos (π/11) ∧ cos (π/11) ≤ project 11 := by
  have it : π/11 ∈ Icc (0 : ℝ) π := ⟨by positivity,by linarith [pi_pos]⟩
  constructor
  · have a : (0.959:ℝ) < cos 0.2857 := by dyadic_interval [prec := 22]
    refine (project_lt (b := 0.959) (by norm_num) (by norm_num) (by norm_num)).trans
      (a.trans_le ?_)
    exact strictAntiOn_cos.antitoneOn it ⟨by norm_num,by linarith [pi_gt_d6]⟩
      (by linarith [pi_lt_d6])
  have b : cos 0.2855 ≤ (0.96:ℝ) := by dyadic_interval [prec := 22]
  exact (strictAntiOn_cos.antitoneOn ⟨by norm_num,by linarith [pi_gt_d6]⟩
    it (by linarith [pi_gt_d6])).trans (b.trans
      (lt_project (by norm_num) (by norm_num) (by norm_num)).le)

private theorem separate {c : ℝ} (hc : c ∈ levels 10) :
    c ≤ project 4.9 ∨ project 10.6 < c ∧ c ≤ project 11 := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hc
  rcases Nat.eq_zero_or_pos k with rfl|kpos
  · right
    rw [show ((↑(0:ℕ):ℝ)+1)*π/((↑(10:ℕ):ℝ)+1) = π/11 by norm_num]
    exact first
  left
  have h : (k:ℝ) < 10 := by exact_mod_cast Finset.mem_range.mp hk
  have m : (1:ℝ) ≤ k := by exact_mod_cast (show (1:ℕ) ≤ k from kpos)
  have a : cos 0.5711 ≤ (0.8415:ℝ) := by dyadic_interval [prec := 22]
  have b : 0.5711 ≤ ((k:ℝ)+1)*π/((↑(10:ℕ):ℝ)+1) := by
    push_cast
    nlinarith [pi_gt_d6]
  have d : ((k:ℝ)+1)*π/((↑(10:ℕ):ℝ)+1) ≤ π := by
    push_cast
    nlinarith [pi_pos]
  exact (strictAntiOn_cos.antitoneOn ⟨by norm_num,by linarith [pi_gt_d6]⟩
    ⟨by positivity,d⟩ b).trans (a.trans
      (lt_project (by norm_num) (by norm_num) (by norm_num)).le)

/-- All ten required superlevels are initial intervals. -/
theorem eleven_ordered (hα : 0 < α) :
    ∀ c ∈ levels 10, ∀ t ∈ Ioo (0 : ℝ) (1 / 4), ∀ r ∈ Ioo (0 : ℝ) (1 / 4),
      t < r → c ≤ phase (combined (leptons hu hw) α) r →
        c ≤ phase (combined (leptons hu hw) α) t := by
  intro c hc t ht r hr h e
  obtain ⟨a,b⟩ := mass_box hu hw
  rw [phase_ratio hu hw hα hr] at e
  rw [phase_ratio hu hw hα ht]
  rcases separate hc with l|⟨lo,hi⟩
  · rcases le_total t 0.00125 with m|m
    · exact l.trans (project_mono (early a b ht.1 m)).le
    exact e.trans (project_mono.monotone (late a b ⟨m,ht.2⟩ ⟨m.trans h.le,hr.2⟩ h.le))
  have z : r < 0.000000002 := by
    by_contra! w
    exact (lo.trans_le e).not_ge (project_mono (below_high_level a (tau_box hw) w hr.2)).le
  let K := min (ratio (u^2) (w^2) r) 11
  have q : c ≤ project K := by
    unfold K
    rw [project_mono.monotone.map_min]
    exact le_min e hi
  exact q.trans (project_mono.monotone
    (high_order a (tau_box hw) ht.1 z h.le (min_le_right _ _) (min_le_left _ _)))

end Mixed

end Zitter.BubbleChain
