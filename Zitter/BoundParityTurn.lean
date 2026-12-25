/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityLaunchSign

/-!
# Strict phase rotation in every positive-index bound state of a positive source
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


theorem middle_field (p : ConcaveOn ℝ (Ioi 0) (effective V)) (hx : 0 < x)
    (i : x < r) (j : r < y) (a : 0 < phaseField k e V x t)
    (b : 0 < phaseField k e V y t) : 0 < phaseField k e V r t := by
  by_contra! d
  have hr := hx.trans i
  have hy := hr.trans j
  have m := p.slope_anti_adjacent (mem_Ioi.mpr hx) hy i j
  have f := mul_pos hx a
  have g := mul_pos hy b
  have h := mul_nonpos_of_nonneg_of_nonpos hr.le d
  rw [scaled_field _ _ _ _ hx] at f
  rw [scaled_field _ _ _ _ hy] at g
  rw [scaled_field _ _ _ _ hr] at h
  have l : (effective V r - effective V x) / (r - x) < cos (2*t) - e := by
    rw [div_lt_iff₀ (sub_pos.mpr i)]
    linarith only [f,h]
  have u : cos (2*t) - e < (effective V y - effective V r) / (y - r) := by
    rw [lt_div_iff₀ (sub_pos.mpr j)]
    linarith only [g,h]
  exact u.not_ge (m.trans l.le)

/-- A positive spherical source forces the phase to turn strictly
forward at every radius. The conclusion includes all radial nodes. -/
theorem Mode.turn {n : ℕ} (h : Mode k n e V F) (v : Electric z V Z) (p : Source V)
    (c : ConcaveOn ℝ (Ioi 0) (effective V)) (hk : 0 < k) (hr : 0 < r) :
    0 < phaseField k e V r (F r) := by
  rcases le_or_gt (F r) (-(π / 4)) with i|i
  · exact h.early v p hk hr i
  by_contra! d
  obtain ⟨a,l,ha⟩ := ((h.low hk).and (Ioo_mem_nhdsGT hr)).exists
  obtain ⟨b,u,hb⟩ := ((eventually_gt_atTop r).and
    (h.far.eventually (lt_mem_nhds (h.under v hk hr)))).exists
  have s : ∃ x ∈ Icc a r, 0 < phaseField k e V x (F r) := by
    by_contra! m
    exact (l.trans i).not_ge ((phase_down ha.1 ha.2.le h.step m).2 le_rfl)
  have t : ∃ x ∈ Icc r b, 0 < phaseField k e V x (F r) := by
    by_contra! m
    exact hb.not_ge ((phase_down hr u.le h.step m).1 le_rfl)
  obtain ⟨x,hx,f⟩ := s
  obtain ⟨y,hy,g⟩ := t
  have j : x < r := hx.2.lt_of_ne (by intro w; subst x; exact f.not_ge d)
  have q : r < y := hy.1.lt_of_ne (by intro w; subst y; exact g.not_ge d)
  exact d.not_gt (middle_field c (ha.1.trans_le hx.1) j q f g)

end Zitter.BoundElectron.Parity
