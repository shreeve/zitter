/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundShells

/-!
# Both outcomes occur for genuine electron states in the shell model
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

namespace Diffuse

/-- Positive charge per unit radius, with total charge 4k/(1+k^2). -/
def shellDensity (k r : ℝ) :=
  8 * k * r * ((1 + k ^ 2) * (1 - k ^ 2) * r ^ 3 + 3 * (1 + k ^ 2) * r ^ 2 +
    3 * (1 + k ^ 2) * r + 1) / den k r ^ 3

theorem limits {k : ℝ} (hk : 0 < k) :
    Tendsto (enclosed k) atTop (𝓝 (4 * k / (1 + k ^ 2))) ∧
    Tendsto (potential k) atTop (𝓝 0) := by
  let D := fun x => (1 + k ^ 2) + 2 * x + x ^ 2
  let N := fun x => (1 + k ^ 2) + 2 * (1 + k ^ 2) * x + x ^ 2
  have cd : Continuous D := by unfold D; fun_prop
  have cn : Continuous N := by unfold N; fun_prop
  have h : D 0 ≠ 0 := by simp only [D]; positivity
  have n : ContinuousAt (fun x => 4 * k * N x / D x ^ 2) 0 :=
    (continuousAt_const.mul cn.continuousAt).div (cd.continuousAt.pow 2) (pow_ne_zero _ h)
  have v : ContinuousAt (fun x => -4 * k * (x + x ^ 2) / D x) 0 := by
    have v' : Continuous (fun x : ℝ => -4 * k * (x + x ^ 2)) := by fun_prop
    exact v'.continuousAt.div cd.continuousAt h
  have n0 : 4 * k * N 0 / D 0 ^ 2 = 4 * k / (1 + k ^ 2) := by
    unfold D N
    field_simp
    ring
  have v0 : -4 * k * (0 + 0 ^ 2) / D 0 = 0 := by simp
  constructor
  · have t := n.tendsto.comp tendsto_inv_atTop_zero
    rw [n0] at t
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hx' : D x⁻¹ ≠ 0 := by unfold D; positivity
    have := den_pos hk x
    change 4 * k * N x⁻¹ / D x⁻¹ ^ 2 = enclosed k x
    unfold enclosed
    field_simp
    unfold D N den
    field_simp
  · have t := v.tendsto.comp tendsto_inv_atTop_zero
    rw [v0] at t
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hx' : D x⁻¹ ≠ 0 := by unfold D; positivity
    have := den_pos hk x
    change -4 * k * (x⁻¹ + (x⁻¹) ^ 2) / D x⁻¹ = potential k x
    unfold potential
    field_simp
    unfold D den
    field_simp

theorem realization {k : ℝ} (hk : 0 < k) (hu : k < 1) :
    let μ := shellMeasure (shellDensity k)
    IsFiniteMeasure μ ∧ μ.real univ = 4 * k / (1 + k ^ 2) ∧
    EqOn (shells μ) (potential k) (Ioi 0) ∧ μ (Ioi 0) ≠ 0 := by
  have c : Continuous (shellDensity k) := by
    have cn : Continuous (fun r : ℝ => 8 * k * r * ((1 + k ^ 2) * (1 - k ^ 2) * r ^ 3 +
        3 * (1 + k ^ 2) * r ^ 2 + 3 * (1 + k ^ 2) * r + 1)) := by fun_prop
    have cd : Continuous (den k) := by unfold den; fun_prop
    exact cn.div (cd.pow 3) (fun r => pow_ne_zero 3 (den_pos hk r).ne')
  have p (r : ℝ) (hr : 0 < r) : 0 ≤ shellDensity k r := by
    have : 0 < 1 - k ^ 2 := by nlinarith
    have := den_pos hk r
    unfold shellDensity
    positivity
  have u := limits hk
  obtain ⟨massEq, fieldEq⟩ := shell_reconstruction c (charge_deriv hk) p
    (fun _ hr => potential_deriv hk hr) (by simp [enclosed]) u.1 u.2
  have : IsFiniteMeasure (shellMeasure (shellDensity k)) :=
    ⟨by rw [massEq]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨inferInstance, ?_, fieldEq, ?_⟩
  · rw [Measure.real, massEq, ENNReal.toReal_ofReal (by positivity)]
  · intro z
    exact different hk _ (fieldEq.symm.trans (shells_supported_zero _ z))

/-- A whole family strictly below the ceiling, with a finite electric shell
measure, an explicit energy and convergent Cartesian matrix elements. -/
theorem strict_probe {k b : ℝ} (hk : 0 < k) (hk' : k ≤ 1 / 5) (hb : b ≠ 0) :
    let μ := shellMeasure (shellDensity k)
    let g := readout (mass k) b (shells μ) (big k) (little k)
    IsLeast (levels (mass k) (shells μ)) (energy k) ∧
    4 / 3 < g ∧ g < 2 ∧ hyperfine (mass k) (fun _ => 1)
      (spinor (big k) (little k) spinUp) < ceiling g := by
  have hu : k < 1 := by linarith
  obtain ⟨fin, w, ep, nz⟩ := realization hk hu
  let μ := shellMeasure (shellDensity k)
  have hz : 0 < μ.real univ := by unfold μ; rw [w]; positivity
  have hs : 4 * (μ.real univ) ^ 2 < 3 := by
    have q : μ.real univ ≤ 4 / 5 := by
      unfold μ
      rw [w, div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have hm : 0 < mass k := by unfold mass; positivity
  have h : Radial (mass k) (energy k) (shells μ) (big k) (little k) := by
    constructor
    · intro r hr
      rw [ep hr]
      exact (radial hk).upper r hr
    · intro r hr
      rw [ep hr]
      exact (radial hk).lower r hr
  have t := electron_two_probes μ hz hs hm ((neg_lt_zero.mpr hm).trans (energies hk hu).1)
    hb (h.eigen upper_up) (regular hk) (fun _ hr => positive k hr)
  exact ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.2.1.lt_of_ne (mt t.2.2.2.2.2.mp nz)⟩

end Diffuse

end Zitter.BoundElectron
