/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundScreenSlope

/-!
# A reversed phase inequality with no tangent poles
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {Z q a₀ E₀ e₀ : ℝ} {W F G Y : ℝ → ℝ}

theorem turnRatio_flip (x y : ℝ) : turnRatio x y = -turnRatio y x := by
  rw [turnRatio,turnRatio,← neg_div,neg_sub,mul_comm]

theorem screen_rotation (a : 0 ≤ t) (h : t ≤ x) (i : x ≤ 1 / 3)
    (l : -(c / b) ≤ y) (j : y ≤ 1) :
    let d := turnRatio t x
    0 < 1 + t * x ∧ 0 < 1 + t * d ∧ 0 < 1 + y * d ∧
      turnRatio t d = x ∧ (d = 0 → x = t) ∧
      |turnRatio y d| ≤ (max (c / b) 1 + 1) / (2 / 3) ∧ y ≤ turnRatio y d := by
  intro d
  obtain ⟨o,_,_⟩ := turnRatio_back a h
  have p := a.trans h
  have dp : d = -turnRatio x t := turnRatio_flip _ _
  have v : -(1 / 3) ≤ d := (neg_le_neg (o.2.trans i)).trans dp.ge
  have q : d ≤ 0 := dp.le.trans (neg_nonpos.mpr o.1)
  have u : 2 / 3 ≤ 1 + y * d := by linarith only [v,mul_le_mul_of_nonpos_right j q]
  have w : 0 < 1 + y * d := by linarith only [u]
  have m : 0 < 1 + t * d := by
    have t₁ : t ≤ 1 := by linarith only [h,i]
    linarith only [v,mul_le_mul_of_nonpos_right t₁ q]
  have b₀ : 0 < 1 + t * x := by positivity
  refine ⟨b₀,m,w,?_,?_,?_,?_⟩
  · rw [turnRatio,div_eq_iff m.ne']
    unfold d turnRatio
    field_simp
    ring
  · intro y
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp y).resolve_right b₀.ne')).symm
  · rw [turnRatio,abs_div,abs_of_pos w]
    refine (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) u).trans
      (div_le_div_of_nonneg_right ?_ (by norm_num))
    exact (abs_sub _ _).trans (add_le_add (abs_le.mpr
      ⟨(neg_le_neg (le_max_left _ _)).trans l,j.trans (le_max_right _ _)⟩)
        (abs_le.mpr ⟨by linarith only [v],by linarith only [q]⟩))
  rw [turnRatio,le_div_iff₀ w]
  linarith only [q,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) q]

/-- Rotate into the upper half of the comparison instead of the lower
half. The slope margin is what makes the error nonpositive. -/
theorem screen_error (p : 0 < 1 + t * a) (h : 0 < 1 + y * a)
    (ha : a ≤ 0) (u : -a ≤ w) (l : spinTurn (-n) r t ≤ spinTurn k r y)
    (m : w * (spinTurn k r y - spinTurn (-n) r t) <
      spinLength (-n) r t - spinLength k r y) :
    let H := spinTurn (-n) r (turnRatio t a) - spinTurn k r (turnRatio y a) -
      (spinTurn (-n) r t - spinTurn k r y)
    H ≤ 0 ∧ (H = 0 → a = 0) := by
  intro H
  have f : H * (1 + a ^ 2) = 2 * a * ((spinLength (-n) r t - spinLength k r y) +
      a * (spinTurn k r y - spinTurn (-n) r t)) := by
    unfold H
    rw [turnRatio_rotate _ _ p,turnRatio_rotate _ _ h]
    field_simp
    ring
  have i : 0 < (spinLength (-n) r t - spinLength k r y) +
      a * (spinTurn k r y - spinTurn (-n) r t) := by
    linarith only [m,mul_le_mul_of_nonneg_right u (sub_nonneg.mpr l)]
  refine ⟨nonpos_of_mul_nonpos_left (f.le.trans
    (mul_nonpos_of_nonpos_of_nonneg (by linarith only [ha]) i.le)) (by positivity),?_⟩
  intro t₀
  rw [t₀,zero_mul] at f
  exact (mul_eq_zero.mp ((mul_eq_zero.mp f.symm).resolve_right i.ne')).resolve_left two_ne_zero

end Zitter.BoundElectron
