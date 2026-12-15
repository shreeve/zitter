/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScaleSelection

/-!
# Controls for the scale tests

The block columns are trial densities and currents. They need not
satisfy either field equation. They test absolute and relative
calibration independently of the nonlinear existence question.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}


private theorem cube_arm :
    (∫ x : Space, (Icc (0:Space) 1).indicator (fun y => y 0) x) = 1/2 := by
  let U := Icc (0:Space) 1
  let f := U.indicator (fun y => y 0)
  have hi : Integrable f := by
    rw [show f = _ from rfl, integrable_indicator_iff measurableSet_Icc]
    exact (continuous_apply 0).continuousOn.integrableOn_compact isCompact_Icc
  have hc : Integrable (U.indicator (fun _ => (1:ℝ))) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const isCompact_Icc.measure_lt_top.ne
  have e (x : Space) : 1 - x ∈ U ↔ x ∈ U := by
    simp [U, sub_nonneg, and_comm]
  have eq : (fun x => f (1-x)) = fun x => U.indicator (fun _ => (1:ℝ)) x - f x := by
    funext x
    by_cases h : x ∈ U <;> simp [f, indicator, e, h]
  have h := integral_sub_left_eq_self f volume 1
  rw [eq, integral_sub hc hi, integral_indicator_const _ measurableSet_Icc] at h
  simp [Measure.real, Real.volume_Icc_pi] at h
  change (∫ x, f x) = _
  linarith

/-- A normalized block flowing in the y direction has nonzero
dipole about the specified origin. A rest column on the same block
has exactly the same charge distribution and zero dipole. -/
theorem dipole_controls :
    ∃ ψ φ : Spinor, (∀ t, chargeAt ψ t = 1) ∧
      (∀ x, waveCurrent (ψ x) 0 = waveCurrent (φ x) 0) ∧
      (∫ x, dipoleDensity ψ 0 x) = 1/2 ∧ (∀ t x, dipoleDensity φ t x = 0) := by
  classical
  let u : Col := (Real.sqrt (1/2)) • ![1, 0, 0, -Complex.I]
  have hu : waveCurrent u = ![1, 0, 1, 0] := by
    unfold u
    rw [current_smul, Real.sq_sqrt (by norm_num)]
    funext i
    fin_cases i <;> norm_num [waveCurrent, A, standardCoeffs, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Complex.mul_re, Complex.mul_im]
  let U := Icc (0:Space) 1
  let block : Col → Spinor := fun v x => if (fun i : Fin 3 => x i.succ) ∈ U then v else 0
  have hx (t : ℝ) (x : Space) : (fun i : Fin 3 => slice t x i.succ) = x := by
    funext i
    fin_cases i <;> rfl
  have zero : waveCurrent 0 = 0 := by funext i; fin_cases i <;> simp [waveCurrent]
  have rest : waveCurrent spinUp = ![1, 0, 0, 0] := by
    funext i
    fin_cases i <;> norm_num [waveCurrent, spinUp, A, standardCoeffs, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]
  refine ⟨block u, block spinUp, ?_, ?_, ?_, ?_⟩
  · intro t
    have e : (fun x => waveCurrent (profile (block u) (t,x)) 0) =
        U.indicator (fun _ => (1:ℝ)) := by
      funext x
      by_cases h : x ∈ U <;> simp [profile, block, hx, h, hu, zero, indicator]
    rw [← profile_charge, e, integral_indicator_const _ measurableSet_Icc]
    simp [Measure.real, Real.volume_Icc_pi]
  · intro x
    unfold block
    split <;> simp [hu, rest]
  · have e : dipoleDensity (block u) 0 = U.indicator (fun x => x 0) := by
      funext x
      by_cases h : x ∈ U <;> simp [dipoleDensity, block, hx, h, hu, zero, indicator]
    rw [e]
    exact cube_arm
  · intro t x
    by_cases h : x ∈ U <;> simp [dipoleDensity, block, hx, h, rest, zero]

/-- Both signs and zero occur, even with the orbital arm zero. -/
theorem angular_controls (q : ℝ) (a : Pot) :
    angularDensity q a (fun _ => spinUp) 0 0 = 1/2 ∧
    angularDensity q a (fun _ => ![0, 1, 0, 0]) 0 0 = -1/2 ∧
    angularDensity q a 0 0 0 = 0 := by
  simp [angularDensity, spinProjection, sigmaZ_examples.1, sigmaZ_examples.2]

/-- Normalization gives a unique half reading, and a different
dilation with that same external ruler must miss it. -/
theorem ruler_controls :
    ∃ (ψ : Spinor) (k : ℝ), chargeAt ψ 0 = 1 ∧ 0 < k ∧
      weightedCharge (fun x => waveCurrent (ψ (slice 0 x)) 0) k = 1/2 ∧
      weightedCharge (fun x => waveCurrent (dilateWave 2 ψ (slice 0 x)) 0) k > 1/2 := by
  obtain ⟨ψ, n⟩ := charge_examples.1
  have h : (∫ x, waveCurrent (ψ (slice 0 x)) 0) = 1 := (profile_charge ψ 0).trans (n _)
  obtain ⟨k, ⟨hk, he⟩, _⟩ := weightedCharge_unique h (fun _ => density_nonneg _)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine ⟨ψ, k, n 0, hk, he, ?_⟩
  rw [dilate_weightedCharge _ (by norm_num : (0:ℝ) < 2), ← he]
  exact weightedCharge_strict h (fun _ => density_nonneg _)
    (show 0 ≤ k/2 by positivity) hk.le (by linarith)

end Zitter.SelfField
