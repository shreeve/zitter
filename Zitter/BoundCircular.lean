/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCircularFloor

/-!
# First circular state in every attractive Coulomb channel of negative index
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k m z E e u v g b c s t r : ℝ} {V P Q A D : ℝ → ℝ}

def coulombFactor (g u r : ℝ) := r ^ g * exp (-u * r)

theorem coulombFactor_pos (g u : ℝ) (hr : 0 < r) : 0 < coulombFactor g u r := by
  unfold coulombFactor
  positivity

theorem coulombFactor_slope (g u : ℝ) (hr : 0 < r) :
    HasDerivAt (coulombFactor g u) ((g / r - u) * coulombFactor g u r) r := by
  refine ((Real.hasDerivAt_rpow_const (p := g) (Or.inl hr.ne')).mul
    (((hasDerivAt_id' r).const_mul (-u)).exp)).congr_deriv ?_
  rw [Real.rpow_sub_one hr.ne']
  unfold coulombFactor
  ring

theorem coulombFactor_limits (hg : 0 < g) (hu : 0 < u) :
    Tendsto (coulombFactor g u) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (coulombFactor g u) atTop (𝓝 0) := by
  have c : ContinuousAt (coulombFactor g u) 0 :=
    (Real.continuousAt_rpow_const _ _ (Or.inr hg.le)).mul (by fun_prop)
  have h : coulombFactor g u 0 = 0 := by simp [coulombFactor, Real.zero_rpow hg.ne']
  exact ⟨by simpa only [h] using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) c.tendsto,
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ hu⟩

/-- A regular, nodeless solution. In physical applications k is a positive integer. -/
theorem circular_state (hk : 1 ≤ k) (hm : 0 < m) (hs : 0 < s) (hu : s < 1) :
    let P := coulombFactor (k * root s) (m * s)
    let Q := fun x => ratio s * P x
    Channel (-k) m (m * root s) (point (k * s)) P Q ∧ Regular P Q ∧
      ∀ r, 0 < r → 0 < P r := by
  intro P Q
  have l := coulombFactor_limits (mul_pos (zero_lt_one.trans_le hk) (root_pos hs hu))
    (mul_pos hm hs)
  have p (r : ℝ) (hr : 0 < r) : 0 < P r := coulombFactor_pos _ _ hr
  have d (r : ℝ) (hr : 0 < r) :
      HasDerivAt P ((k * root s / r - m * s) * P r) r := coulombFactor_slope _ _ hr
  refine ⟨⟨Or.inl (by linarith), ?_, ?_⟩, ⟨l.1, by simpa using l.1.const_mul (ratio s),
    l.2, by simpa using l.2.const_mul (ratio s), 1, one_pos, Or.inl (p 1 one_pos).ne'⟩, p⟩
  · intro r hr
    refine (d r hr).congr_deriv ?_
    unfold Q point
    field_simp
    linear_combination k * P r * ratio_left hs hu + m * r * P r * ratio_right s
  intro r hr
  refine ((d r hr).const_mul (ratio s)).congr_deriv ?_
  unfold Q point
  field_simp
  linear_combination k * P r * ratio_right s - m * r * P r * ratio_left hs hu

end Zitter.BoundElectron
