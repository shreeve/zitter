/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCriticalSpinForm

/-!
# Strictly separated spin thresholds
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {n : ℕ}

theorem rim_trig (k r x : ℝ) (n : ℕ) :
    let y := arctan ((k + 1 - 1 / 2) / r)
    (2 * k + 1) * (cos (y + n * π) * cos x) / r - 2 * sin (y + n * π - x) =
      2 * cos y * sin (x - n * π) := by
  intro y
  have c : cos (y + n * π) * cos x = cos y * cos (x - n * π) := by
    rw [cos_add_nat_mul_pi,cos_sub_nat_mul_pi]
    ring
  have t : sin y = (k + 1 - 1 / 2) / r * cos y :=
    (div_eq_iff (cos_arctan_pos _).ne').mp (by rw [← tan_eq_sin_div_cos,tan_arctan])
  rw [c,show y + n * π - x = y - (x - n * π) by ring,sin_sub,t]
  ring

theorem SpinPair.point_rim (h : SpinPair k (1 - z / r) (point z) F G) (p : 0 < z)
    (u : z < 1) (hr : 0 < r) (w : G r = target (-(k + 1)) n r) :
    target k n r < F r := by
  rw [target_plus h.index]
  rw [target_minus (show 1 ≤ k + 1 by linarith only [h.index])] at w
  by_contra! a
  have q := arctan_pos.mpr (div_pos (show 0 < k + 1 - 1 / 2 by linarith only [h.index]) hr)
  have j := h.point_positive p u hr (by linarith only [q,w,a])
  have d := h.below (point_field p u).toElectric hr
  rw [spin_eq,w,factor,point,neg_div,show 1 + (1 - z / r) - -(z / r) = 2 by ring,
    rim_trig] at j
  exact j.not_ge (mul_nonpos_of_nonneg_of_nonpos (radiusProduct_pos _ _ _ _).le
    (mul_nonpos_of_nonneg_of_nonpos (mul_pos two_pos (cos_arctan_pos _)).le
      (sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr a) (by linarith only [q,w,d]))))

theorem critical_spin (p : 0 < z) (u : z < 1) (hk : 1 ≤ k) (n : ℕ) :
    critical z k n < critical z (-(k + 1)) n := by
  have a : -(k + 1) ≤ -1 ∨ 1 ≤ -(k + 1) := .inl (by linarith only [hk])
  obtain ⟨hr,i⟩ := critical_spec p u a n
  rw [critical_lt p u (.inr hk) hr]
  have v := point_field p u
  have e := sub_lt_self 1 (div_pos p hr)
  have b := sub_nonneg.mpr ((div_le_one hr).mpr (spin_far p u hk n))
  unfold rim at *
  exact SpinPair.point_rim
    ⟨hk,⟨b,e.le⟩,v.trial_spec (.inr hk) e.le,v.trial_spec a e.le⟩ p u hr i

end Zitter.BoundElectron.Parity
