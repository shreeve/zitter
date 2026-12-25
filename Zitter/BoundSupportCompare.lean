/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundShellMagnetic

/-!
# The least magnetic response at fixed energy and outer radius
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m B z w r : ℝ} {H : ℝ≥0}

theorem shells_outside (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (s : ∀ᵐ R ∂μ, R ≤ H) (u : (H : ℝ) ≤ r) :
    shells μ r = point (μ.real univ) r := by
  have h : (fun R : ℝ≥0 => (max r (R : ℝ))⁻¹) =ᵐ[μ] fun _ => r⁻¹ := by
    filter_upwards [s] with R v
    rw [max_eq_left ((show (R : ℝ) ≤ H from v).trans u)]
  rw [shells, integral_congr_ae h, integral_const, smul_eq_mul, point, neg_div, div_eq_mul_inv]

theorem endpoints_potential (p : 0 ≤ w) (q : w ≤ z) (H : ℝ≥0) (hr : 0 < r) :
    shells (endpoints z w H) r = -((z - w) * r⁻¹ + w * (max r (H : ℝ))⁻¹) := by
  rw [shells, endpoints_eval p q, NNReal.coe_zero, max_eq_left hr.le]

theorem endpoints_outside (p : 0 ≤ w) (q : w ≤ z) (hr : 0 < r) (u : (H : ℝ) ≤ r) :
    shells (endpoints z w H) r = point z r := by
  rw [endpoints_potential p q H hr, max_eq_left u, point, neg_div, div_eq_mul_inv]
  ring

theorem endpoints_inside {V : ℝ → ℝ} (p : 0 ≤ w) (q : w ≤ z) (hr : 0 < r)
    (u : r ≤ H) (E : ℝ) :
    E + V r - shells (endpoints z w H) r < 0 ↔
      (z - w) + (E + w * (H : ℝ)⁻¹) * r < effective V r := by
  rw [endpoints_potential p q H hr, max_eq_right u, effective]
  field_simp
  simp only [div_eq_mul_inv]
  constructor <;> intro t <;> linarith only [t]

/-- Endpoint comparison needs only the energy ordering and support.
The inner fraction of the nuclear charge is otherwise unrestricted. -/
theorem support_magnetic (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (u : 0 < (H : ℝ)) (p : 0 ≤ w) (q : w ≤ μ.real univ)
    (j : (orbital (endpoints (μ.real univ) w H) m).E ≤ (orbital μ m).E)
    (s : ∀ᵐ R ∂μ, R ≤ H) :
    let ν := endpoints (μ.real univ) w H
    magneticG ν B m ≤ magneticG μ B m ∧ (magneticG ν B m = magneticG μ B m ↔ μ = ν) := by
  let ν := endpoints (μ.real univ) w H
  have t := endpoints_total p q H
  let E := (orbital ν m).E - (orbital μ m).E
  have a : E ≤ 0 := sub_nonpos.mpr j
  have h : ∀ x y, 0 < x → x ≤ y → E + shells μ x - shells ν x < 0 →
      E + shells μ y - shells ν y ≤ 0 := by
    intro x y hx xy g
    have hy := hx.trans_le xy
    rcases le_total (H : ℝ) y with d|d
    · unfold ν
      rw [shells_outside μ s d, endpoints_outside p q hy d, add_sub_cancel_right]
      exact a
    have l := (endpoints_inside (V := shells μ) p q hx (xy.trans d) E).mp g
    have b : (μ.real univ - w) + (E + w * (H : ℝ)⁻¹) * H ≤ effective (shells μ) H := by
      rw [effective, shells_outside μ s (H := H) le_rfl, point]
      field_simp
      linarith only [mul_nonpos_of_nonpos_of_nonneg a u.le]
    have c := affine_bridge (spherical_source μ).2 hx xy d l.le b
    unfold ν
    rw [endpoints_potential p q H hy, max_eq_right d]
    rw [effective] at c
    apply le_of_mul_le_mul_right _ hy
    rw [zero_mul]
    field_simp at c ⊢
    linarith only [c]
  have v := spherical_magnetic_compare ν μ hm hB (by unfold ν; rwa [t]) (by unfold ν; rwa [t])
    hz hu h
  exact ⟨v.1, v.2.trans eq_comm⟩

end Zitter.BoundElectron
