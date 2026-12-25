/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundDoubletSign

/-!
# A single crossing relative to the Coulomb potential
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {Z q a₀ E₀ e₀ : ℝ} {W F G Y : ℝ → ℝ}

/-- The difference V - W may go from positive to negative, with zeros
anywhere. It cannot take a negative value followed by a positive one. -/
def NoRise (V W : ℝ → ℝ) : Prop :=
  ∀ x y, 0 < x → x ≤ y → V x < W x → V y ≤ W y

theorem NoRise.either_side (u : NoRise V W) (r : ℝ) :
    (∀ x, 0 < x → x ≤ r → W x ≤ V x) ∨ (∀ y, r ≤ y → V y ≤ W y) := by
  by_cases b : ∀ x, 0 < x → x ≤ r → W x ≤ V x
  · exact Or.inl b
  push Not at b
  obtain ⟨x,hx,i,j⟩ := b
  exact Or.inr (fun y hy => u _ _ hx (i.trans hy) j)

theorem Channel.side_angle (h : Channel (-n) 1 E V A D) (l : Regular A D)
    (p : ∀ r, 0 < r → 0 < A r ∧ 0 ≤ D r)
    (hn : 0 < n) (i : 0 < s) (j : s < 1) (a : E = root s) (d : n * s = q)
    (hr : 0 < r) :
    ((∀ x, 0 < x → x ≤ r → point q x ≤ V x) ∨ (∀ y, r ≤ y → V y ≤ point q y) →
      D r / A r ≤ ratio s) ∧
    ((∀ x, 0 < x → x ≤ r → V x ≤ point q x) ∨ (∀ y, r ≤ y → point q y ≤ V y) →
      ratio s ≤ D r / A r) := by
  let C := coulombFactor (n * root s) s
  let W := fun r => C r * (ratio s * A r - D r)
  have m (x : ℝ) (hx : 0 < x) : 0 ≤ C x * (A x + ratio s * D x) :=
    mul_nonneg (coulombFactor_pos _ _ hx).le (add_nonneg (p x hx).1.le
      (mul_nonneg (ratio_pos i).le (p x hx).2))
  have w := coulombFactor_limits (mul_pos hn (root_pos i j)) i
  have lo : Tendsto W (𝓝[>] 0) (𝓝 0) := by
    simpa using! w.1.mul ((l.leftP.const_mul (ratio s)).sub l.leftQ)
  have hi : Tendsto W atTop (𝓝 0) := by
    simpa using! w.2.mul ((l.rightP.const_mul (ratio s)).sub l.rightQ)
  have deriv (x : ℝ) (hx : 0 < x) :
      HasDerivAt W (C x * (A x + ratio s * D x) * (V x - point q x)) x := by
    simpa only [a,sub_self,sub_zero,d] using h.circular_cross i j hx
  constructor
  · intro u
    have y : 0 ≤ W r := by
      rcases u with t|t
      · exact from_left hr lo deriv (fun x hx b => mul_nonneg (m x hx)
          (sub_nonneg.mpr (t x hx b)))
      exact from_right hr hi deriv (fun x b => mul_nonpos_of_nonneg_of_nonpos
        (m x (hr.trans_le b)) (sub_nonpos.mpr (t x b)))
    exact (div_le_iff₀ (p r hr).1).mpr
      (sub_nonneg.mp (nonneg_of_mul_nonneg_right y (coulombFactor_pos _ _ hr)))
  intro u
  have y : 0 ≤ -W r := by
    rcases u with t|t
    · exact from_left (H := -W) hr (by simpa using! lo.neg) (fun _ hx => (deriv _ hx).neg)
        (fun x hx b => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (m x hx)
          (sub_nonpos.mpr (t x hx b))))
    exact from_right (H := -W) hr (by simpa using! hi.neg) (fun _ hx => (deriv _ hx).neg)
      (fun x b => neg_nonpos.mpr (mul_nonneg (m x (hr.trans_le b)) (sub_nonneg.mpr (t x b))))
  exact (le_div_iff₀ (p r hr).1).mpr
    (sub_nonpos.mp (nonpos_of_mul_nonpos_right (neg_nonneg.mp y) (coulombFactor_pos _ _ hr)))

end Zitter.BoundElectron
