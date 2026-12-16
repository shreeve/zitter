/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AxialRatio
import Zitter.CompactSignal

/-!
# Local mass readings by smooth windows

Only the weights are differentiated. The spacetime version
requires no stationarity or spatial falloff. On a single slice
we assume that the time derivative of the axial time component
vanishes at the time in question.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
private abbrev β₀ := CorrelationCircle.B
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}
variable {t d c : ℝ} {y : Space}

theorem axial_window_balance (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    {w : Spacetime → ℝ} (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w) :
    2 * m * (∫ z, w z * pseudoDensity (ψ z)) +
      (∑ i, ∫ z, firstD w i z * axialCurrent (ψ z) i) = 0 := by
  have h := compact_divergence_pairing
    (F := fun i z => axialCurrent (ψ z) i) (fun i => (smooth_axial 1 i).comp hψ)
    hw hc (axial_divergence eq hψ)
  simp only [mul_left_comm (w _) (2*m), integral_const_mul] at h
  exact eq_neg_iff_add_eq_zero.mp h

/-- A nonzero P allows a compact measurement in any prescribed
neighborhood. The derivatives of the window are supported there as
well. In the ratio both inputs are linear in the density matrix. -/
theorem local_axial_mass (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (nz : pseudoDensity (ψ x) ≠ 0) {S : Set Spacetime} (hx : S ∈ 𝓝 x) :
    ∃ w : ContDiffBump x, tsupport w ⊆ S ∧ (∀ i, tsupport (firstD w i) ⊆ S) ∧
      axialRatio (∑ i, ∫ z, firstD w i z * axialCurrent (ψ z) i)
        (∫ z, w z * pseudoDensity (ψ z)) = some m := by
  obtain ⟨w, hs, hp⟩ := localized_signal ((smooth_pseudo 1).continuous.comp hψ.continuous) nz hx
  exact ⟨w, hs, fun i => (tsupport_fderiv_apply_subset ℝ (basis i)).trans hs,
    axialRatio_eq (axial_window_balance eq hψ w.contDiff w.hasCompactSupport) hp⟩

theorem axial_snapshot_balance (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (ht : ∀ z, firstD (fun w => axialCurrent (ψ w) 0) 0 (slice t z) = 0)
    {w : Space → ℝ} (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w) :
    2 * m * (∫ z, w z * pseudoDensity (ψ (slice t z))) +
      (∑ i : Fin 3, ∫ z, pd w i z * axialCurrent (ψ (slice t z)) i.succ) = 0 := by
  have h := test_divergence
    (F := fun i z => axialCurrent (ψ (slice t z)) i.succ)
    (fun i => (smooth_axial 1 i.succ).comp (hψ.comp (smooth_slice t))) hw hc (axial_slice eq hψ ht)
  simp only [mul_left_comm (w _) (2*m), integral_const_mul] at h
  exact eq_neg_iff_add_eq_zero.mp h

/-- A local snapshot needs only spin and pseudoscalar when the
axial time component is momentarily stationary. -/
theorem local_snapshot_mass (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (ht : ∀ z, firstD (fun w => axialCurrent (ψ w) 0) 0 (slice t z) = 0)
    (nz : pseudoDensity (ψ (slice t y)) ≠ 0) {S : Set Space} (hy : S ∈ 𝓝 y) :
    ∃ w : ContDiffBump y, tsupport w ⊆ S ∧ (∀ i, tsupport (pd w i) ⊆ S) ∧
      axialRatio (∑ i : Fin 3, ∫ z, pd w i z * axialCurrent (ψ (slice t z)) i.succ)
        (∫ z, w z * pseudoDensity (ψ (slice t z))) = some m := by
  have c := (smooth_pseudo 1).continuous.comp (hψ.continuous.comp (smooth_slice t).continuous)
  obtain ⟨w, hs, hp⟩ := localized_signal c nz hy
  exact ⟨w, hs, fun i => (tsupport_fderiv_apply_subset ℝ (Pi.single i 1)).trans hs,
    axialRatio_eq (axial_snapshot_balance eq hψ ht w.contDiff w.hasCompactSupport) hp⟩

end Zitter.SelfField
