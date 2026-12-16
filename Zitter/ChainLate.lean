/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainEarly

/-!
# Phase order in the remaining interval

For v at least 1/800 only the electron density is active. The heavier
terms are negative and increasing, but the combined finite difference
is bounded by four times the displacement. The negative linear
term of the electron real part supplies precisely this slope.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Mixed
open Cut


variable {d e u v : ℝ}

private theorem pair_decreases (hu : 0 ≤ u) (le : u ≤ v) : pair 1 v ≤ pair 1 u := by
  have a := speed_range one_pos hu
  have b := speed_range one_pos (hu.trans le)
  have c : speed 1 v ≤ speed 1 u := Real.sqrt_le_sqrt (by linarith)
  have q : 0 ≤ 3 - speed 1 u ^ 2 - speed 1 u * speed 1 v - speed 1 v ^ 2 := by
    nlinarith [a.1,a.2,b.1,b.2,mul_le_mul a.2 b.2 b.1 zero_le_one]
  unfold pair
  nlinarith [mul_nonneg q (sub_nonneg.mpr c)]

private theorem heavy_step (hd : d ∈ Ioc (0 : ℝ) 1) {L : ℝ} (hl : 0 < L)
    (hu : u ∈ Ico (0.00125 : ℝ) (1 / 4)) (hv : v ∈ Ico (0.00125 : ℝ) (1 / 4)) (le : u ≤ v)
    (h : d / 4 ≤ 0.000006) (w : d / 5 ≤ L * (0.001244 ^ 2)) :
    hilbert (pair d) v - hilbert (pair d) u ≤ L * (v - u) := by
  have a := hu.1
  have b : d / 4 < u := by linarith
  have r : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith,by linarith [hu.2]⟩
  have s : v ∈ Ioo (0 : ℝ) 1 := ⟨r.1.trans_le le,by linarith [hv.2]⟩
  refine (inactive_step hd r s b le).trans ?_
  rw [div_mul_eq_mul_div, mul_comm (v - u), mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr le)
  rw [div_le_iff₀ (mul_pos (sub_pos.mpr b) (sub_pos.mpr (b.trans_le le)))]
  refine w.trans (mul_le_mul_of_nonneg_left ?_ hl.le)
  rw [pow_two]
  exact mul_le_mul (by linarith) (by linarith) (by norm_num) (sub_pos.mpr b).le

private def offset (d e u : ℝ) := -5/3-4*u + hilbert (pair d) u + hilbert (pair e) u

variable (hd : d ∈ Icc (0.00002339 : ℝ) 0.000023391) (he : e ∈ Ioc (0 : ℝ) 0.000000084)

include hd he in
private theorem late_expansion (hu : u ∈ Ico (0.00125 : ℝ) (1 / 4)) :
    ratio d e u = wave (speed 1 u) + offset d e u / pair 1 u ∧ offset d e u ≤ 0 := by
  have a := hu.1
  have m := mu_range hd
  have t := tau_range he
  have p : d / 4 ≤ u := by linarith [hd.2]
  have q : e / 4 ≤ u := by linarith [he.2]
  have u1 : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith,by linarith [hu.2]⟩
  have u2 : u ∈ Ioo (0 : ℝ) (1 / 4) := ⟨u1.1,hu.2⟩
  constructor
  · have z := pair_pos one_pos u2
    rw [ratio,total,density,(pair_ends m.1).2 _ p,(pair_ends t.1).2 _ q,
      add_zero,add_zero,active one_range u2,speed_sq one_pos hu.2.le,offset]
    field_simp
    ring
  unfold offset
  linarith [inactive_nonpos m u1 p,inactive_nonpos t u1 q]

include hd he in
/-- Beyond the two heavy thresholds the real corrections are too
small to overturn the monotonicity of the light pair phase. -/
theorem late : AntitoneOn (ratio d e) (Ico 0.00125 (1 / 4)) := by
  intro u hu v hv le
  obtain ⟨f,g⟩ := late_expansion hd he hu
  have p : 0 < u := by linarith [hu.1]
  have z : speed 1 v ≤ speed 1 u := Real.sqrt_le_sqrt (by linarith)
  rw [f,(late_expansion hd he hv).1]
  refine add_le_add (wave_mono (sqrt_nonneg _) (speed_lt_one one_pos p) z) ?_
  have c : offset d e v ≤ offset d e u := by
    have m := heavy_step (mu_range hd) (L := 3.9) (by norm_num) hu hv le
      (by linarith [hd.2]) (by linarith [hd.2])
    have t := heavy_step (tau_range he) (L := 0.1) (by norm_num) hu hv le
      (by linarith [he.2]) (by linarith [he.2])
    unfold offset
    linarith
  have h := pair_pos one_pos (show v ∈ Ioo (0 : ℝ) (1 / 4) from ⟨p.trans_le le,hv.2⟩)
  refine (div_le_div_of_nonneg_right c h.le).trans ?_
  have e := div_le_div_of_nonneg_left (neg_nonneg.mpr g) h (pair_decreases p.le le)
  rwa [neg_div,neg_div,neg_le_neg_iff] at e

end Mixed

end Zitter.BubbleChain
