/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSpinOrbitPos

/-!
# Sharp, shape-free spin-orbit bounds for a Dirac particle
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- For every nonzero subcritical finite positive spherical charge, the
lowest Dirac spin-orbit interval is strictly positive. It is largest
precisely for a point charge. The two levels are defined by minima over
regular solutions, without imposing radial node counts. -/
theorem spinOrbit_extremum (hk : 1 ≤ k) (hz : 0 < μ.real univ) (hu : μ.real univ < 1) :
    spinOrbitGap μ k ∈ Ioc 0 (pointGap (μ.real univ) k) ∧
      (spinOrbitGap μ k = pointGap (μ.real univ) k ↔
        μ = singleShell (μ.real univ) 0) := by
  have kp := zero_lt_one.trans_le hk
  have h : 0 < k ^ 2 - μ.real univ ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ (hu.trans_le hk) hz.le (by decide))
  have b : 0 < k ^ 2 + 1 + 2 * √(k ^ 2 - μ.real univ ^ 2) := by positivity
  have v := spinOrbit_max_aux hk hz hu (μ := μ) rfl
    (Real.sqrt_pos_of_pos h) (Real.sqrt_pos_of_pos b) (Real.sq_sqrt h.le) (Real.sq_sqrt b.le)
  exact ⟨⟨spinOrbit_pos hk hz hu, v.1⟩, v.2⟩

theorem spinOrbit_point (hk : 1 ≤ k) (hz : 0 < z) (hu : z < 1) :
    spinOrbitGap (singleShell z 0) k = pointGap z k ∧ 0 < pointGap z k := by
  have t := single_total hz.le 0
  have g := spinOrbit_extremum hk (μ := singleShell z 0) (by rwa [t]) (by rwa [t])
  rw [t] at g
  exact ⟨g.2.mpr rfl, g.1.1.trans_le g.1.2⟩

theorem spinOrbit_shell (hk : 1 ≤ k) (hz : 0 < z) (hu : z < 1)
    {R : ℝ≥0} (hr : 0 < R) :
    spinOrbitGap (singleShell z R) k ∈ Ioo 0 (pointGap z k) := by
  have t := single_total hz.le R
  have g := spinOrbit_extremum hk (μ := singleShell z R) (by rwa [t]) (by rwa [t])
  rw [t] at g
  refine ⟨g.1.1,g.1.2.lt_of_ne (fun e => ?_)⟩
  have j := congrArg (fun ν => ∫ x : ℝ≥0, (x : ℝ) ∂ν) (g.2.mp e)
  rw [single_eval hz.le, single_eval hz.le, NNReal.coe_zero, mul_zero] at j
  exact (mul_pos hz (show 0 < (R : ℝ) from hr)).ne' j

end Zitter.BoundElectron
