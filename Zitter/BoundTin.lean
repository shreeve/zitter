/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTinArithmetic

/-!
# A quantitative check on the tin-116 finite-size correction
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m B : ℝ}

/-- Static 1s shifts for the same positive spherical charge. The bounds on the
coupling, second moment and energy are hypotheses. Quoted uncertainties
in published calculations do not by themselves impose hard bounds. -/
theorem tin_consistency (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m) (hB : B ≠ 0)
    (hc : μ.real univ ∈ Icc 0.36485 0.36488)
    (i : Integrable (fun S : ℝ≥0 => (S : ℝ) ^ 2) μ)
    (r : (∫ S : ℝ≥0, (S : ℝ) ^ 2 ∂μ) ≤ μ.real univ * (4.627 / (386.15 * m)) ^ 2)
    (t : finiteShift μ m ∈ Icc 0.000003782 0.000003790) :
    magneticG μ B m - diracG (μ.real univ) ∈ Ioo 0.00001413 0.00001447 := by
  let z := μ.real univ
  let a := orbital μ m
  let Δ := a.E / m - root z
  obtain ⟨hz, hs, l, j⟩ := tin_coupling hc.1 hc.2
  have hu := (subcritical hz hs).1
  have h := orbital_spec μ hm hz hu
  have nz : 0 < z := hz
  let R := 0.002525 / (m * z)
  have hR : 0 < R := by unfold R; positivity
  have e : m * z * R = 0.002525 := by unfold R; field_simp
  have rc : (4.627 / (386.15 * m)) ^ 2 ≤ 3 * R ^ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (m * z) ^ 2 by positivity)
    rw [← mul_pow, mul_left_comm _ 3, ← mul_pow, e,
      show m * z * (4.627 / (386.15 * m)) = z * (4.627 / 386.15) by field_simp]
    have u : z ≤ 0.36488 := hc.2
    linarith only [pow_le_pow_left₀ nz.le u 2]
  have p : 0 < 2 * root z := mul_pos two_pos (root_pos hz hu)
  have q := tin_integral μ m hR p i (r.trans (mul_le_mul_of_nonneg_left rc hz.le))
  have d : 6 * Δ ≤ 0.00018 * z ^ 2 := by
    have y : Δ ≤ 0.000003790 := t.2
    have v : 0.36485 ≤ z := hc.1
    linarith only [y, pow_le_pow_left₀ (by norm_num) v 2]
  have v := (h.tin_total l j hR e d q.1).trans q.2
  have k := radialMass_pos hm hz hu
  have x := tin_scale hm hz hu hR e
  change z * R ^ (2 * root z) / (m * radialMass m z) = _ at x
  have c : (z * (R ^ (2 * root z) *
      (0.12 / (2 * root z) + 3 * (m * z * R) / (2 * root z + 1)))) /
      (m * radialMass m z) ≤ 0.0000005506 := by
    rw [e, ← mul_assoc, mul_div_right_comm, x]
    exact tin_cap hz hc.2 l j
  have b := ((le_div_iff₀ (mul_pos hm k)).mpr v).trans c
  have eq := h.radial.charge_virial h.regular h.localized hm h.bounds h.concave
  have sg := (orbital_sign μ hz hs hm hB).1
  have ng := (one_probe_probability μ hz hu hm h.above hB h.cartesian h.regular h.pos).2.1
  refine tin_reading l j t.1 t.2 ng (sub_nonpos.mp sg) ?_ ?_ b
  · rw [magneticG, h.radial.inferred_mean h.regular h.localized hm hB]
  · unfold finiteShift
    linarith only [eq]

/-- In particular this excludes even the upper edge of the interval
[1.410, 1.412] in units of ten to the minus five. -/
theorem tin_exclusion (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m) (hB : B ≠ 0)
    (hc : μ.real univ ∈ Icc 0.36485 0.36488)
    (i : Integrable (fun S : ℝ≥0 => (S : ℝ) ^ 2) μ)
    (r : (∫ S : ℝ≥0, (S : ℝ) ^ 2 ∂μ) ≤ μ.real univ * (4.627 / (386.15 * m)) ^ 2)
    (t : finiteShift μ m ∈ Icc 0.000003782 0.000003790) :
    magneticG μ B m - diracG (μ.real univ) ∉ Icc 0.00001410 0.00001412 := by
  intro g
  linarith only [(tin_consistency μ hm hB hc i r t).1, g.2]

end Zitter.BoundElectron
