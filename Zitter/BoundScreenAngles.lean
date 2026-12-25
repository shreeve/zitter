/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundScreenMinimum

/-!
# Trapping a screened circular wave between two Coulomb angles
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {Z q a₀ E₀ e₀ : ℝ} {W F G Y : ℝ → ℝ}

theorem ForceBand.reference (v : ForceBand Z z V) (hn : 1 ≤ n)
    (h : Channel (-n) 1 E V A D) (l : Regular A D) (a : E ∈ Ico (0 : ℝ) 1) :
    let q := circularCharge n E
    0 < q ∧ q ≤ Z ∧ E = root (q / n) := by
  intro q
  have np := zero_lt_one.trans_le hn
  have i := div_pos v.pos np
  have j := (div_lt_one np).mpr (v.subcritical.trans_le hn)
  have t := h.circular_floor l (by linarith only [a.1]) i j
    (by rw [mul_div_cancel₀ _ np.ne']; exact v.box)
  rw [one_mul] at t
  have ep := (root_pos i j).trans_le t
  have p := root_pos ep a.2
  unfold q circularCharge
  refine ⟨mul_pos np p,?_,?_⟩
  · rw [mul_comm,← le_div_iff₀ np]
    nlinarith only [root_sq i j, root_sq ep a.2, i,p,
      pow_le_pow_left₀ (root_pos i j).le t 2]
  rw [mul_div_cancel_left₀ _ np.ne',root_involution ep a.2]

/-- The shell-monotone correction bounds the circular component ratio
by that of the full central point. -/
theorem ForceBand.upper (v : ForceBand Z z V) (hn : 0 < n)
    (h : Channel (-n) 1 E V A D) (l : Regular A D)
    (p : ∀ r, 0 < r → 0 < A r ∧ 0 ≤ D r)
    (i : 0 < s) (j : s < 1) (a : n * s = Z) (hr : 0 < r) :
    D r / A r ≤ ratio s := by
  let C := coulombFactor (n * root s) s
  have q (x : ℝ) (hx : 0 < x) : 0 ≤ C x * (A x + ratio s * D x) :=
    mul_nonneg (coulombFactor_pos _ _ hx).le (add_nonneg (p x hx).1.le
      (mul_nonneg (ratio_pos i).le (p x hx).2))
  have w := coulombFactor_limits (mul_pos hn (root_pos i j)) i
  have y : 0 ≤ C r * (ratio s * A r - D r) := by
    rcases le_total (E - root s) (V r - point Z r) with t|t
    · apply from_left hr _ (fun _ hx => h.circular_cross i j hx)
      · intro x hx xr
        rw [a]
        exact mul_nonneg (q x hx) (sub_nonneg.mpr (t.trans (v.correction hx hr xr)))
      simpa using! w.1.mul ((l.leftP.const_mul (ratio s)).sub l.leftQ)
    apply from_right hr _ (fun _ hx => h.circular_cross i j hx)
    · intro x xr
      have hx := hr.trans_le xr
      rw [a]
      exact mul_nonpos_of_nonneg_of_nonpos (q x hx)
        (sub_nonpos.mpr ((v.correction hr hx xr).trans t))
    simpa using! w.2.mul ((l.rightP.const_mul (ratio s)).sub l.rightQ)
  exact (div_le_iff₀ (p r hr).1).mpr
    (sub_nonneg.mp (nonneg_of_mul_nonneg_right y (coulombFactor_pos _ _ hr)))

/-- Compare instead to the point matching E. A decreasing effective
charge reverses the comparison at every radius. -/
theorem Screened.lower (v : Screened Z z V) (hn : 0 < n)
    (h : Channel (-n) 1 E V A D) (l : Regular A D)
    (p : ∀ r, 0 < r → 0 < A r ∧ 0 ≤ D r)
    (i : 0 < t) (j : t < 1) (a : E = root t) (hr : 0 < r) :
    ratio t ≤ D r / A r := by
  let C := coulombFactor (n * root t) t
  have q (x : ℝ) (hx : 0 < x) : 0 ≤ C x * (A x + ratio t * D x) :=
    mul_nonneg (coulombFactor_pos _ _ hx).le (add_nonneg (p x hx).1.le
      (mul_nonneg (ratio_pos i).le (p x hx).2))
  have w := coulombFactor_limits (mul_pos hn (root_pos i j)) i
  have b (x : ℝ) (hx : 0 < x) :
      (V x - point (n * t) x - (E - root t)) * x = n * t - effective V x := by
    rw [a,sub_self,sub_zero,point,effective]
    field_simp
    ring
  have y : 0 ≤ -(C r * (ratio t * A r - D r)) := by
    rcases le_total (n * t) (effective V r) with u|u
    · apply from_left hr _ (fun _ hx => (h.circular_cross i j hx).neg)
      · intro x hx xr
        refine neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (q x hx)
          (nonpos_of_mul_nonpos_left ?_ hx))
        rw [b x hx]
        exact sub_nonpos.mpr (u.trans (v.decreasing hx hr xr))
      simpa using! (w.1.mul ((l.leftP.const_mul (ratio t)).sub l.leftQ)).neg
    apply from_right hr _ (fun _ hx => (h.circular_cross i j hx).neg)
    · intro x xr
      have hx := hr.trans_le xr
      refine neg_nonpos.mpr (mul_nonneg (q x hx) (nonneg_of_mul_nonneg_left ?_ hx))
      rw [b x hx]
      exact sub_nonneg.mpr ((v.decreasing hr hx xr).trans u)
    simpa using! (w.2.mul ((l.rightP.const_mul (ratio t)).sub l.rightQ)).neg
  exact (le_div_iff₀ (p r hr).1).mpr
    (sub_nonpos.mp (nonpos_of_mul_nonpos_right (neg_nonneg.mp y) (coulombFactor_pos _ _ hr)))

end Zitter.BoundElectron
