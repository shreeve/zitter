/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTinJoin

/-!
# Matching the decaying solution outside the shell
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {r z : ℝ} {a : Orbital} {V : ℝ → ℝ}

/-- The variable in the comparison with the point solution. -/
def tinTrace (z : ℝ) (a : Orbital) (r : ℝ) :=
  ground 1 z r ^ 2 * (tilt z a.P a.Q r / parallelPart z a.P a.Q r)

def tinCorrected (z : ℝ) (a : Orbital) (r : ℝ) :=
  tinTrace z a r / (1 + tinAux (2 * root z) r * tinTrace z a r)

theorem Fits.tin_trace (f : Fits 1 z V a) (hr : 0 < r) :
    0 ≤ tinTrace z a r := by
  have k := frame_sign f.charge (f.pos r hr) (f.lower _ hr).1 (f.lower _ hr).2
  exact mul_nonneg (sq_nonneg _) (div_nonneg k.2.1 k.1.le)

theorem tin_mix (hz : z ∈ Icc 0.3648676 0.3648677)
    (e : a.E - root z ≤ 0.00000379) (hr : 0 < r)
    (v : V r = point z r) : mixing 1 a.E z V r ≤ 1.863 + 0.73 / r := by
  rw [mixing, v, point, neg_div, sub_neg_eq_add, one_mul, add_assoc, ← add_div]
  exact add_le_add (by linarith only [(tin_window hz).2.1, e])
    (div_le_div_of_nonneg_right (by linarith only [hz.2]) hr.le)

theorem Fits.tin_close (f : Fits 1 z V a)
    (hz : z ∈ Icc 0.3648676 0.3648677) (e : a.E - root z ≤ 0.00000379)
    (hr : 0 < r) (u : r ≤ 5) (v : V r = point z r) :
    ∃ y, HasDerivAt (tinCorrected z a) y r ∧ -(0.0000037916 * ground 1 z r ^ 2) ≤ y := by
  obtain ⟨l, j, _⟩ := tin_window hz
  have k := frame_sign f.charge (f.pos _ hr) (f.lower _ hr).1 (f.lower _ hr).2
  have s := (tin_mix hz e hr v).trans (tin_slope_bound hz hr u)
  refine quotient_lower (H := tinTrace z a)
    (f.radial.riccati_comparison f.charge f.subcritical hr k.1)
    (tin_aux_deriv _ hr) (f.tin_trace hr) (tin_aux_pos l j hr u)
    (by positivity) ?_
  rw [v, one_mul, sub_self, tinTrace]
  linarith only [mul_le_mul_of_nonneg_right s
    (sq_nonneg (ground 1 z r * (tilt z a.P a.Q r / parallelPart z a.P a.Q r))),
    mul_le_mul_of_nonneg_right e (sq_nonneg (ground 1 z r)), sq_nonneg (ground 1 z r)]

theorem Fits.tin_far (f : Fits 1 z V a)
    (hz : z ∈ Icc 0.3648676 0.3648677) (e : a.E - root z ≤ 0.00000379)
    (u : 5 ≤ r) (v : V r = point z r) :
    ∃ y, HasDerivAt (tinTrace z a) y r ∧ -(0.0000037916 * ground 1 z r ^ 2) ≤ y := by
  have hr : 0 < r := by linarith
  have k := frame_sign f.charge (f.pos _ hr) (f.lower _ hr).1 (f.lower _ hr).2
  have ma : majorant (1 * z) r ≤ 2.698 := by
    rw [majorant, one_mul]
    have x := hz.1
    have z0 := f.charge
    calc
      _ ≤ (1 : ℝ) + 2 / (0.3648676 * 5) + 2 / (0.3648676 * 5) ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  have t := f.radial.tilt_control f.regular f.source f.pos f.mass f.charge f.subcritical
    f.floor f.bound f.bounds hr
  rw [div_one] at t
  have y : tilt z a.P a.Q r / parallelPart z a.P a.Q r ≤ 0.00002804 := by
    have l := mul_le_mul e ma (by have := f.charge; unfold majorant; positivity) (by norm_num)
    rw [div_le_iff₀ k.1]
    linarith only [t, mul_le_mul_of_nonneg_right l k.1.le,
      mul_le_mul_of_nonneg_right hz.1 k.2.1, k.1]
  have b : mixing 1 a.E z V r ≤ 2.009 := (tin_mix hz e hr v).trans (by
    have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 0.73) (by norm_num) u
    linarith only [h])
  have q := mul_le_mul b (pow_le_pow_left₀ (div_nonneg k.2.1 k.1.le) y 2)
    (sq_nonneg _) (by norm_num)
  refine ⟨_, f.radial.riccati_comparison f.charge f.subcritical hr k.1, ?_⟩
  rw [v, one_mul, sub_self]
  linarith only [mul_le_mul_of_nonneg_right q (sq_nonneg (ground 1 z r)),
    mul_le_mul_of_nonneg_right e (sq_nonneg (ground 1 z r)), sq_nonneg (ground 1 z r)]

end Zitter.BoundElectron
