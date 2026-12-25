/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTinCubic

/-!
# Three passes on the interior ratio
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {z L U : ℝ} {a : Orbital} {V : ℝ → ℝ}

theorem tin_inside
    (hz : z ∈ Icc 0.3648676 0.3648677)
    (e : a.E - root z ≤ 0.00000379)
    (v : ∀ r, 0 < r → r ≤ tinR → V r = -(z * tinR⁻¹))
    (r : ℝ) (hr : 0 < r) (h : r ≤ tinR) :
    a.E - 1 - V r + (1 + a.E - V r) * (a.Q r / a.P r) ^ 2 ≤
      30.3962 + 32.3962 * (a.Q r / a.P r) ^ 2 := by
  have t := (tin_window hz).2.1
  have s : a.E - 1 - V r ≤ 30.3962 := by
    rw [v r hr h, tinR]
    linarith only [t, e, hz.2]
  exact add_le_add s (mul_le_mul_of_nonneg_right (by linarith only [s]) (sq_nonneg _))

theorem Fits.tin_refine (f : Fits 1 z V a)
    (hz : z ∈ Icc 0.3648676 0.3648677)
    (e : a.E - root z ≤ 0.00000379)
    (v : ∀ r, 0 < r → r ≤ tinR → V r = -(z * tinR⁻¹))
    (t : ∀ r, 0 < r → r ≤ tinR → a.Q r / a.P r ≤ L * r)
    (i : 32.3962 * L ^ 2 ≤ 5 * U) (u : 0 ≤ U)
    (r : ℝ) (hr : 0 < r) (h : r ≤ tinR) :
    a.Q r / a.P r ≤ (10.13207 + U * tinR ^ 2) * r := by
  have w (s : ℝ) (hs : 0 < s) (x : s ≤ tinR) :
      a.E - 1 - V s + (1 + a.E - V s) * (a.Q s / a.P s) ^ 2 ≤
        3 * 10.13207 + 5 * U * s ^ 2 := by
    have n := div_nonneg (f.lower _ hs).1 (f.pos _ hs).le
    linarith only [tin_inside hz e v s hs x, pow_le_pow_left₀ n (t _ hs x) 2,
      mul_le_mul_of_nonneg_right i (sq_nonneg s)]
  linarith only [f.inner_cubic w r hr h,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h 2) (mul_nonneg u hr.le)]

theorem Fits.tin_boundary (f : Fits 1 z V a)
    (hz : z ∈ Icc 0.3648676 0.3648677)
    (e : a.E - root z ≤ 0.00000379)
    (v : ∀ r, 0 < r → r ≤ tinR → V r = -(z * tinR⁻¹)) :
    0.064928 ≤ tilt z a.P a.Q tinR / parallelPart z a.P a.Q tinR := by
  have k := (tin_window hz).2.2
  have t (r : ℝ) (hr : 0 < r) (h : r ≤ tinR) :
      a.Q r / a.P r ≤ 10.518 * r := by
    have w (s : ℝ) (hs : 0 < s) (x : s ≤ tinR) :
        a.E - 1 - V s + (1 + a.E - V s) * (a.Q s / a.P s) ^ 2 ≤
          3 * 10.518 + 5 * 0 * s ^ 2 := by
      have n := div_nonneg (f.lower _ hs).1 (f.pos _ hs).le
      have d := (div_le_iff₀ (f.pos _ hs)).mpr (f.lower _ hs).2
      linarith only [tin_inside hz e v s hs x, pow_le_pow_left₀ n (d.trans k.2) 2]
    simpa only [zero_mul, add_zero] using f.inner_cubic w r hr h
  have t' := f.tin_refine hz e v t (U := 717) (by norm_num) (by norm_num)
  have t'' := f.tin_refine hz e v t' (U := 679) (by norm_num [tinR]) (by norm_num)
  have b : a.Q tinR / a.P tinR ≤ 0.122515 :=
    (t'' tinR tinR_pos le_rfl).trans (by norm_num [tinR])
  have p := f.pos _ tinR_pos
  have q := f.lower _ tinR_pos
  rw [le_div_iff₀ (frame_sign f.charge p q.1 q.2).1, tilt, parallelPart]
  linarith only [(div_le_iff₀ p).mp b, mul_le_mul_of_nonneg_right k.1 p.le,
    mul_le_mul_of_nonneg_right k.2 q.1, p]

end Zitter.BoundElectron
