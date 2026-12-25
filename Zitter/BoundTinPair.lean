/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundInverseSupport
import Zitter.BoundTailTest
import Zitter.BoundTinAttainable

/-!
# A sharp separation of pair consistency from radius consistency
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

/-- Every point in the low tin rectangle is attainable if only charge
and the two electronic readings are specified. Every such point admits
an attaining two-shell source with minimal outer radius. This radius
exceeds 50 fm, and the rms radius necessarily exceeds 4.627 fm. Here the
unit of length is the reduced Compton wavelength. -/
theorem tin_pair {d Δ G B : ℝ} (hd : d ∈ Icc 137.035999 137.036001)
    (t : Δ ∈ Icc 0.000003782 0.000003790) (v : G ∈ Icc 0.00001410 0.00001412)
    (hB : B ≠ 0) :
    let z := 50 / d
    ∃ H : ℝ≥0, 50 / 386.15 < (H : ℝ) ∧ ∃ w ∈ Ioc 0 z,
      let ν := endpoints z w H
      ν.real univ = z ∧ finiteShift ν 1 = Δ ∧ magneticG ν B 1 - diracG z = G ∧
      z * (4.627 / 386.15) ^ 2 < w * (H : ℝ) ^ 2 ∧
      ∀ μ : Measure ℝ≥0, IsFiniteMeasure μ → μ.real univ = z →
        Δ ≤ finiteShift μ 1 → magneticG μ B 1 - diracG z ≤ G →
        ∀ S : ℝ≥0, (∀ᵐ r ∂μ, r ≤ S) → H ≤ S ∧ (H = S → μ = ν) := by
  let z := 50 / d
  have nd : 0 < d := by linarith only [hd.1]
  have c : z ∈ Icc 0.36485 0.36488 := by
    rw [mem_Icc, show z = 50 / d by rfl, le_div_iff₀ nd, div_le_iff₀ nd]
    exact ⟨by linarith only [hd.2], by linarith only [hd.1]⟩
  obtain ⟨hz, hs, _, _⟩ := tin_coupling c.1 c.2
  have hu := (subcritical hz hs).1
  obtain ⟨μ, m, q, _, _, e, k⟩ := tin_attainable hd (c := 386.16) (by constructor <;> norm_num) t
  let E := root z + Δ
  have a : (orbital μ 1).E = E := by
    rw [finiteShift, div_one, q] at e
    unfold E z
    linarith only [e]
  have g := (k B hB).1
  rw [q] at g
  have h := orbital_spec μ one_pos (by rwa [q]) (by rwa [q])
  have l : 1 * root z < E := by unfold E; linarith only [t.1]
  obtain ⟨R, ⟨p, r⟩, _⟩ := shell_calibration one_pos hz hu l (a ▸ h.bound)
  have j : diracG z + G ∈ Ioc (2 / 3 * (1 + 2 * (E / 1))) (shellG 1 z B R) := by
    refine ⟨?_, le_trans (b := magneticG μ B 1) ?_ ?_⟩
    · unfold diracG E
      linarith only [t.2, v.1]
    · unfold z
      linarith only [g, v.2]
    exact (energy_magnetic_range one_pos hB hz hu l p r).mp ⟨μ, m, q, a, rfl⟩ |>.2
  obtain ⟨H, _, w, b, i, x, y, _, u⟩ := inverse_support one_pos hB hz hu l p r j
  let ν := endpoints z w H
  have e' : finiteShift ν 1 = Δ := by rw [finiteShift, div_one, i, x]; exact add_sub_cancel_left _ _
  have g' : magneticG ν B 1 - diracG z = G := sub_eq_iff_eq_add'.mpr y
  have c' : ν.real univ ∈ Icc 0.36485 0.36488 := by rwa [i]
  have v' : magneticG ν B 1 - diracG (ν.real univ) ∈ Icc 0.00001410 0.00001412 := by rwa [i, g']
  have t' : finiteShift ν 1 ∈ Icc 0.000003782 0.000003790 := by rwa [e']
  have f := endpoints_int z w H (fun R => (R : ℝ) ^ 2)
  have o := tin_tail_radius ν one_pos hB c' f (endpoints_int _ _ _ _) t' v'.2
  unfold ν at o
  rw [mul_one, endpoints_square b.1.le b.2, endpoints_eval b.1.le b.2, NNReal.coe_zero,
    zero_pow (by decide : 3 ≠ 0), mul_zero, zero_add] at o
  refine ⟨H, ?_, w, b, i, e', g', ?_, ?_⟩
  · by_contra! le
    linarith only [o, mul_le_mul_of_nonneg_right le
      (mul_nonneg b.1.le (sq_nonneg (H : ℝ)))]
  · by_contra! le
    apply tin_exclusion ν one_pos hB c' f _ t' v'
    rw [i, mul_one]
    exact (endpoints_square b.1.le b.2 H).trans_le le
  intro ρ l' q' x' y'
  apply u ρ l' q' _ (sub_le_iff_le_add'.mp y')
  rw [finiteShift, div_one, q'] at x'
  unfold E
  linarith only [x']

end Zitter.BoundElectron
