/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LossClock

/-!
# A visible and a silent magnetic zero mode

The normalized pair determines the mass even in an unknown real
electromagnetic potential. A single sector in the very same field
shows why the readout needs a nonzero arm.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

private abbrev β₀ := CorrelationCircle.B
variable {x : Spacetime} {z w : ℂ}
open Real


theorem overlap_visible {u : Col} (h : sectorOverlap u ≠ 0) :
    ∃ i j, clockArm u i j ≠ 0 := by
  have e : clockArm u 2 0 + clockArm u 3 1 = -2 * sectorOverlap u := by
    change β₀.mulVec u 2 * star (u 0) - u 2 * star (β₀.mulVec u 0) +
      (β₀.mulVec u 3 * star (u 1) - u 3 * star (β₀.mulVec u 1)) = _
    simp [sectorOverlap, β₀, CorrelationCircle.B, standardCoeffs, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]
    ring
  by_contra! z
  rw [z,z,add_zero] at e
  exact (mul_ne_zero (by norm_num) h) e.symm

theorem lossClock_readout (m : ℝ) (x : Spacetime) :
    (∃ i j, clockArm (lossClock m x) i j ≠ 0) ∧
    ∀ i j, clockSignal (lossClock m) x i j = m • clockArm (lossClock m x) i j := by
  have nz : lossClock m x ≠ 0 := by
    intro e
    have h := lossClock_density_pos m x
    simp [e, waveCurrent] at h
  refine ⟨overlap_visible (lossClock_overlap m x), ?_⟩
  apply (clock_readout_iff ((lossClock_smooth m).of_le (by decide)) nz 1 m
    (lossPotential 1)).mpr
  exact ⟨0, by rw [lossClock, loss_time, zero_smul, zero_add]⟩

/-- Once calibrated, the relative phase fixes m even when both the
potential and the charge parameter are allowed to change. -/
theorem lossClock_mass {n : ℝ} (hm : m ≠ 0)
    (eq : DiracMatrixA n 1 q a (lossClock m)) : n = m := by
  obtain ⟨i,j,hu⟩ := (lossClock_readout m (slice 1 0)).1
  have hr : (0:ℝ) ∈ Icc 0 2 := ⟨le_rfl, by norm_num⟩
  have hx : (slice 1 0) 0 ∈ Ioo (0:ℝ) 2 := by norm_num [slice]
  refine readout_mass eq (lossClock_smooth m) hm (fun z _ => (lossClock_readout m z).2)
    hr ?_ hx hu
  apply Integrable.of_integral_ne_zero
  exact ((profile_charge (lossClock m) 0).trans (lossClock_charge m 0)).trans_ne one_ne_zero

/-- A control in the same field. At unit charge the upper half
alone solves Dirac but passes every putative clock rate because
both sides of the readout vanish. -/
theorem silent_loss_mode (hq : q ≠ 0) (m : ℝ) :
    let ψ := lossWave m ((π : ℂ)⁻¹) 0
    DiracMatrixA m 1 q (lossPotential q) ψ ∧
    (∀ t, chargeAt ψ t = 1) ∧
    ∀ x i j, clockArm (ψ x) i j = 0 ∧ clockSignal ψ x i j = 0 := by
  intro φ
  refine ⟨loss_dirac hq m _ _, fun t => ?_, fun x i j => ?_⟩
  · simp only [φ, loss_charge, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 pi_pos.ne')]
  have h : β₀.mulVec (φ x) = φ x := by
    funext j
    fin_cases j <;> simp [φ, lossWave, lossSeed, β₀, CorrelationCircle.B, standardCoeffs,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have nz : φ x ≠ 0 := by
    intro e
    have d : waveCurrent (φ x) 0 = 0 := by simp [e,waveCurrent]
    unfold φ at d
    rw [loss_density] at d
    have p := lossDen_pos x
    simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos] at d
    revert d
    exact ne_of_gt (by positivity)
  have e := (clock_readout_iff ((lossWave_smooth m _ _).of_le (by decide)) nz q m
    (lossPotential q)).mpr ⟨0, by rw [loss_time, zero_smul, zero_add]⟩ i j
  have v : clockArm (φ x) i j = 0 := by rw [clockArm, h, sub_self]
  rw [v, smul_zero] at e
  exact ⟨v,e⟩

end Zitter.SelfField
