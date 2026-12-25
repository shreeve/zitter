/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPairParameters

/-!
# Keeping the transported trial phase away from a pole
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem turnRatio_back (h : 0 ≤ x) (j : x ≤ t) :
    let d := turnRatio t x
    d ∈ Icc 0 t ∧ turnRatio t d = x ∧ (d = 0 → x = t) := by
  intro d
  have p := h.trans j
  have u : 0 < 1 + t * x := by positivity
  have l : 0 ≤ d := div_nonneg (sub_nonneg.mpr j) u.le
  refine ⟨⟨l, ?_⟩, ?_, ?_⟩
  · rw [show d = (t - x) / (1 + t * x) from rfl, div_le_iff₀ u]
    linarith only [h, mul_nonneg (sq_nonneg t) h]
  · rw [turnRatio, div_eq_iff (by positivity : 1 + t * d ≠ 0)]
    unfold d turnRatio
    field_simp
    ring
  intro a
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp a).resolve_right u.ne')).symm

theorem turnRatio_safe (hb : 0 < b) (hc : 0 < c)
    (w : t * c < b) (j : x ∈ Icc 0 t) (l : -(c / b) ≤ y) (p : y ≤ s) :
    0 < 1 + y * x ∧
      |turnRatio y x| ≤ (max (c / b) s + t) / (1 - t * (c / b)) := by
  have h : 0 < 1 - t * (c / b) := by
    rw [← mul_div_assoc]
    exact sub_pos.mpr ((div_lt_one hb).mpr w)
  have z := mul_le_mul_of_nonneg_right l j.1
  have v := mul_le_mul_of_nonneg_right j.2 (div_pos hc hb).le
  have g : 1 - t * (c / b) ≤ 1 + y * x := by linarith only [z,v]
  have i := h.trans_le g
  refine ⟨i, ?_⟩
  rw [turnRatio, abs_div, abs_of_pos i]
  refine (div_le_div_of_nonneg_left (abs_nonneg _) h g).trans
    (div_le_div_of_nonneg_right ?_ h.le)
  refine (abs_sub _ _).trans (add_le_add (abs_le.mpr
      ⟨(neg_le_neg (le_max_left _ _)).trans l, p.trans (le_max_right _ _)⟩) ?_)
  simpa only [abs_of_nonneg j.1] using j.2

theorem nodal_range (hg : 0 < b) (hc : 0 < c) (hs : 0 < s) (hr : 0 < r) (g v : ℝ) :
    dSmall g v s c r / dUpper g v b r = (s * r - c) / (r + b) ∧
    dSmall g v s c r / dUpper g v b r ∈ Icc (-(c / b)) s := by
  rw [dSmall, dUpper, mul_div_mul_left _ _ (coulombFactor_pos g v hr).ne']
  refine ⟨rfl, ?_, ?_⟩
  · field_simp
    linarith only [mul_pos hc hr, mul_pos hg (mul_pos hs hr)]
  rw [div_le_iff₀ (by positivity)]
  linarith only [hc,mul_pos hs hg]

end Zitter.BoundElectron
