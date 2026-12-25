/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundVolumeLower

/-!
# A finite change and an infinitesimal change of nuclear size
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B E G u v t : ℝ} {μ ν ω : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω]

variable {s H r : ℝ} {a b : Orbital}

theorem compress_field (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (a : 0 ≤ s) (b : s ≤ 1) (hr : 0 < r) :
    shells (dilate μ s) r ≤ shells μ r := by
  rw [dilate_kernel μ s hr, shells, neg_le_neg_iff]
  have i := shell_int (dilate μ s) hr
  rw [dilate, integrable_map_measure (by fun_prop) (by fun_prop)] at i
  simp only [Function.comp_def, NNReal.coe_mul] at i
  refine integral_mono (shell_int μ hr) i ?_
  intro R
  dsimp only
  apply inv_anti₀ (hr.trans_le (le_max_left _ _))
  rw [Real.coe_toNNReal _ a]
  gcongr
  exact mul_le_of_le_one_left (NNReal.coe_nonneg R) b

theorem compress_volume (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (a : 0 < s) (p : 0 < H) :
    volumeExcess (dilate μ s) H = s ^ 2 * volumeExcess μ (H / s) := by
  have i := area_int (dilate μ s) p
  rw [volumeExcess, volumeExcess, dilate, integral_map (by fun_prop) i.aestronglyMeasurable,
    ← mul_div_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun R => ?_)
  dsimp only
  have e : ((s.toNNReal * R : ℝ≥0) : ℝ) = s * R := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ a.le]
  rcases le_total (R : ℝ) (H / s) with h|h
  · rw [area_outside (by rw [e, mul_comm]; exact (le_div_iff₀ a).mp h), area_outside h, e]
    ring
  rw [area_inside p (by rw [e, mul_comm]; exact (div_le_iff₀ a).mp h),
    area_inside (div_pos p a) h, e]
  have := (div_pos p a).trans_le h
  field_simp

theorem compress_derivative (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (p : 0 < H) :
    HasDerivAt (fun s => volumeExcess (dilate μ s) H)
      (2 * volumeExcess μ H - H ^ 3 * (shells μ H - point (μ.real univ) H)) 1 := by
  have d := (hasDerivAt_id' (1 : ℝ))
  have k := (volume_derivative μ (div_pos p one_pos)).comp (1 : ℝ)
    ((hasDerivAt_const (1 : ℝ) H).div d one_ne_zero)
  refine ((d.pow 2).mul k).congr_of_eventuallyEq
    (f₁ := fun s => volumeExcess (dilate μ s) H)
    (by filter_upwards [lt_mem_nhds (one_pos : (0 : ℝ) < 1)] with x hx
        using compress_volume μ hx p) |>.congr_deriv ?_
  simp only [Function.comp_apply, Pi.pow_apply, div_one, Nat.cast_ofNat]
  ring

theorem compress_energy (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) :
    let a := orbital μ m
    HasDerivAt (fun s => (orbital (dilate μ s) m).E)
      (m * betaMean a.P a.Q - a.E) 1 := by
  intro a
  have d := hasDerivAt_id' (1 : ℝ)
  have h := (mass_derivative μ (mul_pos one_pos hm) hz hu).comp (1 : ℝ) (d.mul_const m)
  refine (h.div d one_ne_zero).congr_of_eventuallyEq
    (f₁ := fun s => (orbital (dilate μ s) m).E)
    (by filter_upwards [lt_mem_nhds (one_pos : (0 : ℝ) < 1)] with x hx
        using energy_dilate μ hm hz hu hx) |>.congr_deriv ?_
  simp only [Function.comp_apply, a, one_mul, mul_one, one_pow, div_one, mul_comm]

end Zitter.BoundElectron
