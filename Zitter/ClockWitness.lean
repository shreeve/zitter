/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ClockReadout
import Zitter.RelativeControls

/-!
# Two readings can falsify all rigid nonzero rates

The two real coordinates of a complex entry may be inspected
separately. A single reading then fixes the only possible trial
rate. A second is sufficient to bound the discrepancy from below.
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
variable {c d b : ℝ}
variable {x : Spacetime}
variable {t r : ℝ} {y : Space}

private theorem real_reading (u v : ℂ) (hv : v ≠ 0) :
    ∃ a b : ℝ, b ≠ 0 ∧ ∀ d : ℝ, |a - d * b| ≤ ‖u - d • v‖ := by
  by_cases h : v.re = 0
  · have e : v.im ≠ 0 := fun z => hv (Complex.ext h z)
    refine ⟨u.im, v.im, e, fun d => ?_⟩
    simpa only [Complex.sub_im, Complex.smul_im, smul_eq_mul] using
      Complex.abs_im_le_norm (u - d • v)
  refine ⟨u.re, v.re, h, fun d => ?_⟩
  simpa only [Complex.sub_re, Complex.smul_re, smul_eq_mul] using
    Complex.abs_re_le_norm (u - d • v)

private theorem two_entry_bound {a b : ℝ} {u v p q : ℂ} (ha : a ≠ 0)
    (hn : b • u - a • v ≠ 0) (first : ∀ d : ℝ, |a - d * b| ≤ ‖p - d • q‖) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ,
      ε * |d| ≤ max ‖p - d • q‖ ‖u - d • v‖ := by
  have pos : 0 < |a| + ‖u‖ := by positivity
  refine ⟨‖b • u - a • v‖ / (|a| + ‖u‖), div_pos (norm_pos_iff.mpr hn) pos, ?_⟩
  intro d
  rw [div_mul_eq_mul_div, div_le_iff₀ pos, mul_comm, ← Real.norm_eq_abs, ← norm_smul]
  have e : d • (b • u - a • v) = a • (u - d • v) - (a - d*b) • u := by module
  rw [e]
  apply le_trans (norm_sub_le _ _)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_add, mul_comm _ |a|]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_right ((first d).trans (le_max_left _ _)) (norm_nonneg _)

/-- Fix two events and matrix entries before the trial rate is chosen.
For every real d at least one of their observable residuals is at
least ε times |d|. The positive constant depends on the solution
and interval. The two readings are allowed to coincide. -/
theorem two_clock_readings (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (hP : 0 < P) (hr : r ∈ Icc 0 P) (charge : chargeAt ψ r ≠ 0) :
    ∃ x : Spacetime, x 0 ∈ Ioo 0 P ∧ ∃ y : Spacetime, y 0 ∈ Ioo 0 P ∧
    ∃ (i j k l : Fin 4) (ε : ℝ), 0 < ε ∧ ∀ d : ℝ,
      ε * |d| ≤ max ‖clockSignal ψ x i j - d • clockArm (ψ x) i j‖
        ‖clockSignal ψ y k l - d • clockArm (ψ y) k l‖ := by
  obtain ⟨x,hx,i,j,h⟩ := nonzero_clock_arm eq src ha hψ hq hP hr charge
  obtain ⟨a₁,b₁,nb,first⟩ := real_reading (clockSignal ψ x i j) _ h
  by_cases ha₁ : a₁ = 0
  · refine ⟨x,hx,x,hx,i,j,i,j,|b₁|,abs_pos.mpr nb,fun d => ?_⟩
    rw [max_self, mul_comm]
    simpa [ha₁,abs_mul] using first d
  have fail := no_density_matrix_clock eq src ha hψ hq (div_ne_zero ha₁ nb) hP hr charge
  push Not at fail
  obtain ⟨y,hy,k,l,n⟩ := fail
  refine ⟨x,hx,y,hy,i,j,k,l,two_entry_bound ha₁ ?_ first⟩
  intro z
  apply n
  apply (smul_right_injective ℂ nb)
  dsimp only
  rw [smul_smul, mul_div_cancel₀ _ nb]
  exact sub_eq_zero.mp z

/-- The free pair passes every entry test at d = m. -/
theorem paired_readout (hm : 0 < m) (x : Spacetime) (i j : Fin 4) :
    clockSignal (pairedWave m 1 0) x i j =
      m • clockArm (pairedWave m 1 0 x) i j := by
  have e : pairedWave m 1 0 x ≠ 0 := by
    intro h
    have j₀ := congrFun (paired_rest_current m x) 0
    norm_num [h,waveCurrent,zitterVel] at j₀
  apply (clock_readout_iff ((paired_smooth m).of_le (by decide)) e 0 m 0).mpr _ i j
  exact ⟨0, by simpa using (paired_rest_clock hm).2.1 x⟩

/-- A constant column and the unit-mass free pair have the
same column at the origin and different time signals there. -/
theorem signal_examples :
    pairedWave 1 1 0 0 = ![1,0,0,-Complex.I] ∧
    clockSignal (fun _ => ![1,0,0,-Complex.I]) 0 0 3 = 0 ∧
    clockSignal (pairedWave 1 1 0) 0 0 3 = 2 * Complex.I := by
  have w : pairedWave 1 1 0 0 = ![1,0,0,-Complex.I] := by
    funext i
    fin_cases i <;> norm_num [pairedWave, columnWave, rotated_eq, A, standardCoeffs,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  refine ⟨w, by simp [clockSignal,firstD], ?_⟩
  rw [paired_readout one_pos, w]
  change (1:ℝ) • (β₀.mulVec ![1,0,0,-Complex.I] 0 * star (-Complex.I) -
    1 * star (β₀.mulVec ![1,0,0,-Complex.I] 3)) = _
  norm_num [β₀, CorrelationCircle.B, standardCoeffs, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four]
  ring

end Zitter.SelfField
