/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundShellTent

/-!
# Realization by spherical charges with zero net charge
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped unitInterval

variable {a b c d t z Z q k r ρ x y : ℝ} {U V W H F G : ℝ → ℝ}

theorem tent_identity {A B M X : ℝ} (h : B ≤ A) (e : M = (A + B) / 2) :
    max 0 (min (A - X) (X - B)) =
      2 * min X M - min X A - min X B := by
  rcases le_total X B with j|j
  · rw [max_eq_left (min_le_of_right_le (sub_nonpos.mpr j)),min_eq_left (by linarith : X ≤ M),
      min_eq_left (j.trans h),min_eq_left j]
    ring
  rcases le_total A X with l|l
  · rw [max_eq_left (min_le_of_left_le (sub_nonpos.mpr l)),
      min_eq_right (by linarith : M ≤ X),min_eq_right l,min_eq_right j]
    linarith
  rw [max_eq_right (le_min (sub_nonneg.mpr l) (sub_nonneg.mpr j)),
    min_eq_left l,min_eq_right j]
  rcases le_total X M with w|w
  · rw [min_eq_left w,min_eq_right (by linarith : X - B ≤ A - X)]
    ring
  rw [min_eq_right w,min_eq_left (by linarith : A - X ≤ X - B)]
  linarith

theorem inv_max_radius (hr : 0 < r) (ha : 0 < a) :
    (max r a)⁻¹ = min (1 / r) (1 / a) := by
  rcases le_total r a with i|i
  · rw [max_eq_right i,min_eq_right (one_div_le_one_div_of_le hr i),one_div]
  rw [max_eq_left i,min_eq_left (one_div_le_one_div_of_le ha i),one_div]

/-- Two charges ρ and one opposing 2ρ. The middle shell is at the
harmonic mean, so the potential change is zero on *both* sides. -/
theorem shellTent_charges (p : 0 < ρ) (ha : 0 < a) (i : a < b) :
    let m := 2 / (1 / a + 1 / b)
    m ∈ Ioo a b ∧ ∀ r, 0 < r → shellTent ρ a b r =
      shells (singleShell ρ a.toNNReal) r + shells (singleShell ρ b.toNNReal) r -
      shells (singleShell (2 * ρ) m.toNNReal) r := by
  intro m
  have hb := ha.trans i
  have mp : 0 < m := by unfold m; positivity
  have e : 1 / m = (1 / a + 1 / b) / 2 := by unfold m; field_simp
  have v := one_div_lt_one_div_of_lt ha i
  refine ⟨⟨(one_div_lt_one_div mp ha).mp (by linarith only [e,v]),
    (one_div_lt_one_div hb mp).mp (by linarith only [e,v])⟩,?_⟩
  intro r hr
  rw [simple_potential p ha.le,simple_potential p hb.le,
    simple_potential (mul_pos two_pos p) mp.le,inv_max_radius hr ha,
    inv_max_radius hr hb,inv_max_radius hr mp,shellTent,tent_identity v.le e]
  ring

end Zitter.BoundElectron
