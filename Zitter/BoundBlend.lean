/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPotential

/-!
# Continuous interpolation between charge distributions
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

/-- Move a fraction t of the charge from one given profile to another. -/
def blend (μ ν : Measure ℝ≥0) (t : ℝ) : Measure ℝ≥0 :=
  ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν

instance blend_finite (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (t : ℝ) : IsFiniteMeasure (blend μ ν t) := by
  have := μ.smul_finite (c := ENNReal.ofReal (1 - t)) ENNReal.ofReal_ne_top
  have := ν.smul_finite (c := ENNReal.ofReal t) ENNReal.ofReal_ne_top
  unfold blend
  infer_instance

variable {m z t r : ℝ} {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem blend_eval {F : ℝ≥0 → ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (i : Integrable F μ) (j : Integrable F ν) :
    Integrable F (blend μ ν t) ∧ (∫ R, F R ∂blend μ ν t) =
      (1 - t) * (∫ R, F R ∂μ) + t * (∫ R, F R ∂ν) := by
  have a := i.smul_measure (c := ENNReal.ofReal (1 - t)) ENNReal.ofReal_ne_top
  have b := j.smul_measure (c := ENNReal.ofReal t) ENNReal.ofReal_ne_top
  refine ⟨a.add_measure b, ?_⟩
  rw [blend, integral_add_measure a b, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), ENNReal.toReal_ofReal ht.1, smul_eq_mul,
    smul_eq_mul]

theorem blend_total (ht : t ∈ Icc (0 : ℝ) 1) (a : μ.real univ = z) (b : ν.real univ = z) :
    (blend μ ν t).real univ = z := by
  have i := (blend_eval (μ := μ) (ν := ν) ht (integrable_const 1) (integrable_const 1)).2
  simp only [integral_const, smul_eq_mul, mul_one, a, b] at i
  linarith

theorem blend_potential (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ht : t ∈ Icc (0 : ℝ) 1) (hr : 0 < r) :
    shells (blend μ ν t) r = (1 - t) * shells μ r + t * shells ν r := by
  unfold shells
  rw [(blend_eval ht (shell_int μ hr) (shell_int ν hr)).2]
  ring

theorem blend_continuous (hm : 0 < m) (hz : 0 < z) (hu : z < 1)
    (a : μ.real univ = z) (b : ν.real univ = z) :
    ContinuousOn (fun t => (orbital (blend μ ν t) m).E) (Icc (0 : ℝ) 1) := by
  let L : ℝ≥0 := ⟨m * z / root z * z, by have := root_pos hz hu; positivity⟩
  refine LipschitzOnWith.continuousOn (K := L) (lipschitzOnWith_iff_dist_le_mul.mpr ?_)
  intro x hx y hy
  have i := blend_total hx a b
  have j := blend_total hy a b
  have e (r : ℝ) (hr : 0 < r) :
      |shells (blend μ ν x) r - shells (blend μ ν y) r| ≤ 0 + (z * |x - y|) / r := by
    have u := shells_above_point μ _ hr
    have v := shells_above_point ν _ hr
    rw [a, point, neg_div] at u
    rw [b, point, neg_div] at v
    have k : |shells ν r - shells μ r| ≤ z / r := abs_le.mpr
      ⟨by linarith, by linarith⟩
    rw [blend_potential _ _ hx hr, blend_potential _ _ hy hr,
      show (1 - x) * shells μ r + x * shells ν r - ((1 - y) * shells μ r + y * shells ν r)
        = (shells ν r - shells μ r) * (x - y) by ring, abs_mul, zero_add]
    exact (mul_le_mul_of_nonneg_right k (abs_nonneg _)).trans_eq (by ring)
  have h := potential_stability (blend μ ν y) (blend μ ν x) hm
    (by rwa [j]) (by rwa [j]) (i.trans j.symm) (by positivity) e
  rw [j, zero_add, ← mul_assoc] at h
  rw [Real.dist_eq, Real.dist_eq]
  exact h

theorem blend_energy {E : ℝ} (hm : 0 < m) (hz : 0 < z) (hu : z < 1)
    (a : μ.real univ = z) (b : ν.real univ = z)
    (l : (orbital μ m).E ≤ E) (u : E ≤ (orbital ν m).E) :
    ∃ t ∈ Icc (0 : ℝ) 1, (orbital (blend μ ν t) m).E = E := by
  apply intermediate_value_Icc zero_le_one (blend_continuous hm hz hu a b)
  simpa [blend] using (show E ∈ Icc (orbital μ m).E (orbital ν m).E from ⟨l, u⟩)

end Zitter.BoundElectron
