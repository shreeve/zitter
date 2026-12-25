/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMagneticCompare

/-!
# Recovering a radial charge measure from its electrostatic potential
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

/-- Secant electric fields bound the enclosed charge from both sides.
The endpoints can be atoms, including at zero. -/
theorem charge_secant (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {r s : ℝ≥0}
    (hr : 0 < (r : ℝ)) (h : r < s) :
    let d := (r : ℝ)⁻¹ - (s : ℝ)⁻¹
    μ.real (Iic r) * d ≤ shells μ s - shells μ r ∧
    shells μ s - shells μ r ≤ μ.real (Iic s) * d := by
  let d := (r : ℝ)⁻¹ - (s : ℝ)⁻¹
  have t : (r : ℝ) < s := h
  have hs := hr.trans t
  let F := fun R : ℝ≥0 => (max (r : ℝ) (R : ℝ))⁻¹ - (max (s : ℝ) (R : ℝ))⁻¹
  have i : Integrable F μ := (shell_int μ hr).sub (shell_int μ hs)
  have e : shells μ s - shells μ r = ∫ R, F R ∂μ := by
    rw [shells, shells, neg_sub_neg]
    exact (integral_sub (shell_int μ hr) (shell_int μ hs)).symm
  let L := fun x : ℝ≥0 => (Iic x).indicator (fun _ => d)
  have j (x : ℝ≥0) : Integrable (L x) μ := (integrable_const d).indicator measurableSet_Iic
  have k (x : ℝ≥0) : (∫ R, L x R ∂μ) = μ.real (Iic x) * d := by
    unfold L
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul]
  have a : L r ≤ F := by
    intro R
    unfold L F
    by_cases u : R ∈ Iic r
    · rw [indicator_of_mem u, max_eq_left (show (R : ℝ) ≤ r from u),
        max_eq_left (show (R : ℝ) ≤ s from (mem_Iic.mp u).trans h.le)]
    rw [indicator_of_notMem u]
    exact sub_nonneg.mpr (inv_anti₀ (hr.trans_le (le_max_left _ _)) (max_le_max t.le le_rfl))
  have b : F ≤ L s := by
    intro R
    unfold L F
    by_cases u : R ∈ Iic s
    · rw [indicator_of_mem u, max_eq_left (show (R : ℝ) ≤ s from u)]
      exact sub_le_sub (inv_anti₀ hr (le_max_left (r : ℝ) (R : ℝ))) le_rfl
    have v : (s : ℝ) < R := not_le.mp u
    rw [indicator_of_notMem u, max_eq_right v.le, max_eq_right (t.trans v).le, sub_self]
  change _ * d ≤ _ ∧ _ ≤ _ * d
  rw [e, ← k r, ← k s]
  exact ⟨integral_mono (j _) i a, integral_mono i (j _) b⟩

theorem potential_enclosed (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : MonotoneOn (fun r => shells ν r - shells μ r) (Ioi 0)) (A : ℝ≥0) :
    μ (Iic A) ≤ ν (Iic A) := by
  have k : (⋂ R > A, Iic R) = Iic A := by
    ext x
    simp only [mem_iInter, mem_Iic]
    exact ⟨fun g => le_of_forall_gt_imp_ge_of_dense g, fun g _ t => g.trans t.le⟩
  have v := tendsto_measure_biInter_gt (μ := ν) (a := A) (s := Iic)
    (fun _ _ => nullMeasurableSet_Iic) (fun _ _ _ t => Iic_subset_Iic.mpr t)
    ⟨A + 1, by simp, measure_ne_top _ _⟩
  rw [k] at v
  apply ge_of_tendsto v
  filter_upwards [self_mem_nhdsWithin] with S hs
  obtain ⟨R, l, u⟩ := exists_between (mem_Ioi.mp hs)
  have p : 0 < (R : ℝ) := (NNReal.coe_nonneg A).trans_lt l
  have x : (R : ℝ) < S := u
  have b : shells ν R - shells μ R ≤ shells ν S - shells μ S := h p (p.trans x) x.le
  have e := (charge_secant μ p u).1
  have q := (charge_secant ν p u).2
  have c : μ.real (Iic R) ≤ ν.real (Iic S) := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr (inv_strictAnti₀ p x))
    linarith only [e, b, q]
  exact (measure_mono (Iic_subset_Iic.mpr l.le)).trans
    ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp c)

theorem shells_injective (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : EqOn (shells μ) (shells ν) (Ioi 0)) : μ = ν := by
  exact Measure.ext_of_Iic μ ν (fun A => le_antisymm
    (potential_enclosed μ ν (fun _ a _ b _ => by simp only [h a, h b, sub_self, le_refl]) A)
    (potential_enclosed ν μ (fun _ a _ b _ => by simp only [h a, h b, sub_self, le_refl]) A))

end Zitter.BoundElectron
