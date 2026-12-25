/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFermiSlope

/-!
# Normalized two-parameter Fermi charge distributions
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m n a b c d z u v x y r : ℝ}

/-- Radial charge per dr, with the factor 4 pi absorbed into the scale. -/
def fermiRadial (u a c r : ℝ) := r ^ 2 / fermiInverse u a c r

def fermiScale (z a c : ℝ) := (∫ r in Ioi (0 : ℝ), fermiRadial 1 a c r) / z

/-- Positive charge z and positive diffuseness a are required. The zero
measure is returned outside the physical domain. -/
def fermiSource (z a c : ℝ) :=
  if 0 < z ∧ 0 < a then shellMeasure (fermiRadial (fermiScale z a c) a c) else 0

theorem fermi_cont (hu : 0 < u) (a c : ℝ) : Continuous (fermiRadial u a c) := by
  unfold fermiRadial
  have j : Continuous (fermiInverse u a c) := by unfold fermiInverse; fun_prop
  exact (continuous_id.pow 2).div j
    (fun _ => (fermiInverse_pos hu _ _ _).ne')

theorem fermi_pos (hu : 0 < u) (a c : ℝ) (hr : 0 < r) : 0 < fermiRadial u a c r :=
  div_pos (sq_pos_of_pos hr) (fermiInverse_pos hu _ _ _)

theorem fermi_envelope (hu : 0 < u) (a c r : ℝ) :
    fermiRadial u a c r ≤ exp (c / a) / u * (r ^ 2 * exp (-(1 / a) * r)) := by
  have k : exp (c / a) * exp (-(1 / a) * r) = (exp ((r - c) / a))⁻¹ := by
    rw [← exp_add, ← exp_neg]
    congr 1
    ring
  rw [fermiRadial, fermiInverse]
  refine le_trans (b := r ^ 2 / (u * exp ((r - c) / a)))
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr; linarith)) ?_
  refine le_of_eq ?_
  calc
    _ = r ^ 2 / u * (exp (c / a) * exp (-(1 / a) * r)) := by
      rw [k, div_mul_eq_div_div, div_eq_mul_inv (r ^ 2 / u)]
    _ = _ := by ring

theorem fermi_int (hu : 0 < u) (ha : 0 < a) (c : ℝ) :
    IntegrableOn (fermiRadial u a c) (Ioi 0) := by
  have p := power_int (s := 2) (by norm_num) (one_div_pos.mpr ha)
  refine (p.integrable.const_mul (exp (c / a) / u)).mono'
    (fermi_cont hu _ _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_of_nonneg (fermi_pos hu a c (mem_Ioi.mp hr)).le]
  change fermiRadial u a c r ≤ exp (c / a) / u * (r ^ (2 : ℝ) * exp (-(1 / a) * r))
  rw [Real.rpow_two]
  exact fermi_envelope hu a c r

theorem fermi_scale_pos (hz : 0 < z) (ha : 0 < a) (c : ℝ) :
    0 < fermiScale z a c := by
  apply div_pos _ hz
  apply (integral_pos_iff_support_of_nonneg_ae _ (fermi_int one_pos ha c)).mpr
  · rw [Measure.restrict_apply' measurableSet_Ioi]
    exact Measure.measure_pos_of_mem_nhds volume (x := 1)
      (inter_mem ((fermi_cont one_pos a c).continuousAt.eventually_ne
        (fermi_pos one_pos a c one_pos).ne') (lt_mem_nhds one_pos))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using
    (fermi_pos one_pos a c (mem_Ioi.mp hr)).le

theorem fermi_norm (hz : 0 < z) (ha : 0 < a) (c : ℝ) :
    (∫ r in Ioi (0 : ℝ), fermiRadial (fermiScale z a c) a c r) = z := by
  have h := fermi_scale_pos hz ha c
  have k (r : ℝ) : fermiRadial (fermiScale z a c) a c r =
      fermiRadial 1 a c r / fermiScale z a c := by
    rw [fermiRadial, fermiRadial, fermiInverse, fermiInverse, one_mul, mul_comm,
      div_mul_eq_div_div]
  simp_rw [k]
  rw [integral_div, div_eq_iff h.ne', fermiScale]
  field_simp

instance fermi_finite (z a c : ℝ) : IsFiniteMeasure (fermiSource z a c) := by
  unfold fermiSource
  split
  next h =>
    have u := fermi_scale_pos h.1 h.2 c
    exact shell_finite (fermi_int u h.2 c) (fun _ hr => (fermi_pos u a c hr).le)
  infer_instance

theorem fermi_total (hz : 0 < z) (ha : 0 < a) (c : ℝ) :
    (fermiSource z a c).real univ = z := by
  have u := fermi_scale_pos hz ha c
  rw [fermiSource, ite_eq_left ⟨hz, ha⟩, measureReal_def,
    shellMeasure_total (fermi_int u ha c) (fun _ hr => (fermi_pos u a c hr).le),
    fermi_norm hz ha, ENNReal.toReal_ofReal hz.le]

theorem zero_fermi (a c : ℝ) : fermiSource 0 a c = 0 := by simp [fermiSource]

end Zitter.BoundElectron
