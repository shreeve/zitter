/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTinOuter

/-!
# An upper bound paid for by the second moment alone
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z w r R p q x : ℝ}

/-- A tangent bound on the fractional power gives the opposite comparison
inside the cutoff. The linear function is larger there. -/
theorem tin_inner (h : 0 < x) (d : x ≤ 0.002525) (l : 0.1375 ≤ q) (j : q ≤ 1) :
    0.127575 * (x / 0.002525) ^ q ≤ 0.12 + 3 * x := by
  have a : x / 0.002525 ≤ 1 := (div_le_one (by norm_num)).mpr d
  have k := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ x / 0.002525 - 1 by linarith [show 0 < x / 0.002525 by positivity])
    (by linarith : 0 ≤ q) j
  rw [show 1 + (x / 0.002525 - 1) = x / 0.002525 by ring] at k
  linarith only [k, mul_le_mul_of_nonpos_right l (sub_nonpos.mpr a), d, a,
    show (0.002525 : ℝ) * (x / 0.002525) = x by ring]

theorem tin_cut (hr : 0 < r) (hR : 0 < R) (e : m * z * R = 0.002525) (p : ℝ) :
    0.127575 * (m * z * r / 0.002525) ^ (2 - p) * r ^ (p - 1) =
      0.127575 / R ^ (2 - p) * r := by
  have i : m * z * r / 0.002525 = r / R := by
    rw [div_eq_div_iff (by norm_num) hR.ne']
    linarith only [congrArg (· * r) e]
  rw [i, Real.div_rpow hr.le hR.le,
    show 0.127575 * (r ^ (2 - p) / R ^ (2 - p)) * r ^ (p - 1) =
      0.127575 / R ^ (2 - p) * (r ^ (2 - p) * r ^ (p - 1)) by ring,
    ← Real.rpow_add hr, show 2 - p + (p - 1) = 1 by ring, rpow_one]

/-- Inner replacement for the normalized weight. -/
def tinCore (m z p r : ℝ) := (0.12 + 3 * (m * z * r)) * r ^ (p - 1)

/-- The price paid everywhere is a multiple of the known second moment.
Only inside the cutoff is a further term required. -/
def tinDual (m z R p : ℝ) (V : ℝ → ℝ) (r : ℝ) :=
  let a := 0.127575 / R ^ (2 - p)
  a * (missing z V r * r) +
    z * (Ioc 0 R).indicator (fun t => tinCore m z p t - a * t) r

theorem tin_dual (hm : 0 < m) (hz : 0 < z) (hr : 0 < r) (hR : 0 < R)
    (e : m * z * R = 0.002525) (l : 1.862 ≤ 2 * root z) (j : 2 * root z ≤ 1.8625)
    {V : ℝ → ℝ} (v : point z r ≤ V r ∧ V r ≤ 0) :
    m * z * (tinWeight (m * z * r) * missing z V r * ground m z r ^ 2) +
      0.12 * ((V r - point z r) * ground m z r ^ 2) ≤ tinDual m z R (2 * root z) V r := by
  let p := 2 * root z
  let w := missing z V r
  let x := m * z * r
  have q : 0.1375 ≤ 2 - p := by unfold p; linarith
  have i : 2 - p ≤ 1 := by unfold p; linarith
  have t : 0 < x := by unfold x; positivity
  have n : 0 ≤ w := (missing_strength hr v).1
  have a : w ≤ z := (missing_strength hr v).2
  have eq : V r - point z r = w / r := by
    unfold w missing effective point
    field_simp
    ring
  rw [ground_sq m z hr, eq]
  have f : r ^ (2 * root z) = r ^ (p - 1) * r := by
    rw [rpow_sub_one hr.ne', div_mul_cancel₀ _ hr.ne']
  rw [f, show 2 * (m * z) * r = 2 * x by unfold x; ring]
  have k := tin_cut hr hR e p
  let B := 0.127575 * (x / 0.002525) ^ (2 - p)
  let L := 0.127575 / R ^ (2 - p)
  have g : B * r ^ (p - 1) = L * r := k
  calc
    _ = w * ((0.12 + x * tinWeight x) * exp (-(2 * x)) * r ^ (p - 1)) := by
      unfold x
      field_simp
      ring
    _ ≤ tinDual m z R (2 * root z) V r := by
      rcases le_or_gt r R with u|u
      · have c : x ≤ 0.002525 := (mul_le_mul_of_nonneg_left u (mul_pos hm hz).le).trans e.le
        have h : L * r ≤ tinCore m z p r := by
          rw [← g]
          exact mul_le_mul_of_nonneg_right (tin_inner t c q i) (by positivity)
        have y : (0.12 + x * tinWeight x) * exp (-(2 * x)) * r ^ (p - 1) ≤
            tinCore m z p r := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have o := tin_weight_range t
          refine (mul_le_of_le_one_right (by have := o.1; positivity)
            (Real.exp_le_one_iff.mpr (by linarith))).trans ?_
          change _ ≤ 0.12 + 3 * x
          linarith only [mul_le_mul_of_nonneg_left o.2 t.le]
        simp only [tinDual, indicator_of_mem (mem_Ioc.mpr ⟨hr, u⟩)]
        change _ ≤ L * (w * r) + z * (tinCore m z p r - L * r)
        linarith only [mul_le_mul_of_nonneg_left y n,
          mul_le_mul_of_nonneg_right a (sub_nonneg.mpr h)]
      · have c : 0.002525 ≤ x := e.ge.trans (mul_le_mul_of_nonneg_left u.le (mul_pos hm hz).le)
        have h : (0.12 + x * tinWeight x) * exp (-(2 * x)) ≤ B := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
          exact (tin_outer c q i).trans_eq (by unfold B; ring)
        simp only [tinDual, indicator_of_notMem (show r ∉ Ioc 0 R from fun s => u.not_ge s.2),
          mul_zero, add_zero]
        change _ ≤ L * (w * r)
        rw [mul_left_comm L, ← g]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by positivity)) n

end Zitter.BoundElectron
