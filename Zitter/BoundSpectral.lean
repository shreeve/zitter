/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFiniteLevels

/-!
# Strict concavity stated directly on the separated spectrum
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m t : ℝ}

theorem finite_energy (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hm : 0 < m) (hz : 0 < μ.real univ) (hu : μ.real univ < 1) :
    let L := finiteLevels m (shells μ)
    sInf L = (orbital μ m).E ∧ sInf L ∈ L ∧
      sInf L ∈ Ioo (-m) m ∧ sInf L = sInf (partialLevels m (shells μ)) := by
  have f := orbital_spec μ hm hz hu
  have h := f.finite_least
  exact ⟨h.csInf_eq, h.csInf_eq.symm ▸ h.1,
    h.csInf_eq.symm ▸ (show (orbital μ m).E ∈ Ioo (-m) m from ⟨f.above, f.bound⟩),
    h.csInf_eq.trans f.least_all.csInf_eq.symm⟩

/-- Compare the infima of three nonempty sets defined directly by the radial
Dirac equation in all integer angular channels with finite probability and
finite Coulomb integral. No input eigenvalue, solution, trial function,
moment, tail radius, or perturbative approximation. -/
theorem spectral_strict_concavity (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : 0 < m) (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (hz' : 0 < ν.real univ) (hu' : ν.real univ < 1) (hn : μ ≠ ν) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (1 - t) * sInf (finiteLevels m (shells μ)) + t * sInf (finiteLevels m (shells ν)) <
      sInf (finiteLevels m (shells (blend μ ν t))) := by
  have j := (blend_eval (μ := μ) (ν := ν) (Ioo_subset_Icc_self ht)
    (integrable_const 1) (integrable_const 1)).2
  simp only [integral_const, smul_eq_mul, mul_one] at j
  have v := sub_pos.mpr ht.2
  have p := ht.1
  have g := finite_energy (blend μ ν t) hm (by rw [j]; positivity) (by
    rw [j]
    linarith only [mul_lt_mul_of_pos_left hu v, mul_lt_mul_of_pos_left hu' p])
  rw [(finite_energy μ hm hz hu).1, (finite_energy ν hm hz' hu').1, g.1]
  exact energy_strict_concave μ ν hm hz hu hz' hu' hn ht

end Zitter.BoundElectron
