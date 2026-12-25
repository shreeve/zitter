/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSmallPiece

/-!
# Moving a small part of the charge while keeping the background unchanged
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B E G u v t : ℝ} {μ ν ω : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω]

variable {M r : ℝ} {H : ℝ≥0}

theorem add_charge (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ + ν).real univ = μ.real univ + ν.real univ := by
  rw [measureReal_def, add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  rfl

theorem add_field (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : 0 < r) :
    shells (μ + ν) r = shells μ r + shells ν r := by
  rw [shells, integral_add_measure (shell_int μ h) (shell_int ν h), shells, shells, neg_add]

theorem replace_total (h : ν.real univ = μ.real univ) :
    (ω + ν).real univ = (ω + μ).real univ := by rw [add_charge, add_charge, h]

theorem replace_error (ω : Measure ℝ≥0) [IsFiniteMeasure ω] (h : ν.real univ = μ.real univ) :
    ChargeError (ω + μ) (ω + ν) (μ.real univ) := by
  intro F c j
  have a := charge_test ω c j
  have b := charge_test μ c j
  have i := charge_test ν c j
  rw [integral_add_measure a.1 i.1, integral_add_measure a.1 b.1, add_sub_add_left_eq_sub]
  exact abs_le.mpr ⟨by linarith only [i.2.1, b.2.2], by linarith only [b.2.1, i.2.2, h]⟩

theorem replace_small (h : ν.real univ = μ.real univ)
    (p : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) (ω + μ))
    (q : nuclearSecond (ω + μ) + μ.real univ * (H : ℝ) ^ 2 < M)
    (b : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) ν)
    (i : nuclearSecond ν ≤ μ.real univ * (H : ℝ) ^ 2) :
    Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) (ω + ν) ∧
      nuclearSecond (ω + ν) < M ∧ ChargeError (ω + μ) (ω + ν) (μ.real univ) := by
  have a := p.left_of_add_measure
  refine ⟨a.add_measure b, ?_, replace_error ω h⟩
  have u : nuclearSecond (ω + μ) = nuclearSecond ω + nuclearSecond μ :=
    integral_add_measure a p.right_of_add_measure
  rw [show nuclearSecond (ω + ν) = nuclearSecond ω + nuclearSecond ν from
    integral_add_measure a b]
  linarith only [i, u, q, second_nonnegative μ]

theorem strict_field_order (hm : 0 < m) (hz : 0 < μ.real univ)
    (hu : μ.real univ < 1) (j : ν.real univ = μ.real univ)
    (a : ∀ r, 0 < r → shells μ r ≤ shells ν r) (h : μ ≠ ν) :
    (orbital μ m).E < (orbital ν m).E := by
  have f := orbital_spec μ hm hz hu
  have g := orbital_spec ν hm (by rwa [j]) (by rwa [j])
  have p := g.offset_order f (fun r hr => sub_nonpos.mpr (a r hr))
  exact (sub_nonpos.mp p.1).lt_of_ne fun e => h (shells_injective μ ν
    (fun r hr => sub_eq_zero.mp (p.2 (sub_eq_zero.mpr e) _ hr)))

theorem strict_edge (hm : 0 < m) (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (j : ν.real univ = μ.real univ) (a : ∀ r, 0 < r → shells μ r ≤ shells ν r)
    (e : (orbital μ m).E < (orbital ν m).E) (i : t ∈ Ico (0 : ℝ) 1) :
    (orbital (blend μ ν t) m).E < (orbital ν m).E := by
  have p := Ico_subset_Icc_self i
  have q := blend_total p rfl j
  refine strict_field_order hm (by rwa [q]) (by rwa [q]) (j.trans q.symm) ?_ ?_
  · intro r hr
    rw [blend_potential _ _ p hr]
    linarith only [mul_le_mul_of_nonneg_left (a r hr) (sub_nonneg.mpr i.2.le)]
  intro h
  have u : μ = ν := by
    apply shells_injective
    intro r hr
    have k := blend_potential μ ν p (mem_Ioi.mp hr)
    rw [h] at k
    apply mul_left_cancel₀ (sub_pos.mpr i.2).ne'
    linarith only [k]
  exact e.ne (by rw [u])

end Zitter.BoundElectron
