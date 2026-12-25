/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSpinOrbit

/-!
# A cancellation-free formula for evaluating the sharp interval
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Rationalizing twice exposes the fourth power of the coupling that
is difficult to see when subtracting two energies close to one. -/
theorem pointGap_product (hk : 1 ≤ k) (hz : 0 < z) (hu : z < 1)
    (hg : 0 < g) (hp : 0 < u)
    (a : g ^ 2 = k ^ 2 - z ^ 2) (d : u ^ 2 = k ^ 2 + 1 + 2 * g) :
    pointGap z k *
      (((k + g) * (k + 1) ^ 2 * u ^ 2) * (root (z / (k + 1)) + (g + 1) / u)) =
      2 * z ^ 4 := by
  have kp := zero_lt_one.trans_le hk
  have j : (1 - ((g + 1) / u) ^ 2) * u ^ 2 = z ^ 2 := by
    field_simp
    linear_combination d - a
  have w : (1 - root (z / (k + 1)) ^ 2) * (k + 1) ^ 2 = z ^ 2 := by
    rw [root_sq (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))]
    field_simp
    ring
  have h : (k + g) * ((k + 1) ^ 2 - u ^ 2) = 2 * z ^ 2 := by
    linear_combination -2 * a - (k + g) * d
  unfold pointGap
  simp only [← a, ← d, Real.sqrt_sq hg.le, Real.sqrt_sq hp.le]
  linear_combination (k + g) * ((k + 1) ^ 2 * j - u ^ 2 * w) + z ^ 2 * h

theorem pointGap_roots (hk : 1 ≤ k) (hz : 0 < z) (hu : z < 1) :
    ∃ g u : ℝ, 0 < g ∧ 0 < u ∧ g ^ 2 = k ^ 2 - z ^ 2 ∧ u ^ 2 = k ^ 2 + 1 + 2 * g ∧
      pointGap z k *
      (((k + g) * (k + 1) ^ 2 * u ^ 2) * (root (z / (k + 1)) + (g + 1) / u)) =
      2 * z ^ 4 := by
  have h : 0 < k ^ 2 - z ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ (hu.trans_le hk) hz.le (by decide))
  have b : 0 < k ^ 2 + 1 + 2 * √(k ^ 2 - z ^ 2) := by positivity
  exact ⟨_,_, Real.sqrt_pos_of_pos h, Real.sqrt_pos_of_pos b, Real.sq_sqrt h.le,
    Real.sq_sqrt b.le, pointGap_product hk hz hu (Real.sqrt_pos_of_pos h)
      (Real.sqrt_pos_of_pos b) (Real.sq_sqrt h.le) (Real.sq_sqrt b.le)⟩

end Zitter.BoundElectron
