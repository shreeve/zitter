/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ColumnScale
import Zitter.DensityJet

/-!
# Amplitude and unit changes of Maxwell–Dirac observations

Scaling the wave and its potential by the same nonzero real
constant divides the charge by that constant while leaving the
mass fixed. The familiar change of spacetime units acts differently.
These are exact symmetries conditional on a solution.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}
variable {t d c : ℝ} {y : Space}
variable {r g k : ℝ}

theorem densityMatrix_smul_real (k : ℝ) (v : Col) :
    densityMatrix (k • v) = k ^ 2 • densityMatrix v := by
  ext i j
  simp only [densityMatrix_entry,coherence,Pi.smul_apply,Matrix.smul_apply,star_smul,
    star_trivial,sq,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem densityMatrix_dilate (hr : 0 < r) (ψ : Spinor) (x : Spacetime) :
    densityMatrix (dilateWave r ψ x) = r ^ 3 • densityMatrix (ψ (r • x)) := by
  rw [dilateWave,densityMatrix_smul_real,mul_pow,Real.sq_sqrt hr.le,pow_succ r 2]

/-- Real rescaling at fixed units. A negative scale includes
simultaneous reversal of the charge and of the potential. -/
theorem coupled_gain (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ) (hk : k ≠ 0) :
    DiracMatrixA m 1 (q/k) (k • a) (k • ψ) ∧ MaxwellSource (q/k) (k • a) (k • ψ) := by
  constructor
  · intro x
    obtain ⟨D,u,h⟩ := smul_column_dirac eq k x
    refine ⟨D,u,?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum]
    rw [smul_smul,div_mul_cancel₀ _ hk]
    exact h
  obtain ⟨D,u⟩ := src
  refine ⟨fun i => k • D i,fun x => ?_⟩
  obtain ⟨E,h,d,w⟩ := u x
  refine ⟨k • E,fun i => ⟨(h i).1.const_smul k,(h i).2.const_smul k⟩,?_,?_⟩
  · simp only [Pi.smul_apply,← Finset.smul_sum,d,smul_zero]
  simp only [Pi.smul_apply,smul_comm (η _) k,← Finset.smul_sum,w,current_smul]
  rw [smul_smul,smul_smul,show q/k*k^2 = k*q by field_simp]

/-- The charge sign is invisible to the full wave if the
potential can reverse with it. The wave itself is unchanged. -/
theorem coupled_sign (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ) :
    DiracMatrixA m 1 (-q) (-a) ψ ∧ MaxwellSource (-q) (-a) ψ := by
  have e : DiracMatrixA m 1 (-q) (-a) ψ := by
    intro x
    obtain ⟨D,u,h⟩ := eq x
    exact ⟨D,u,by simpa only [Pi.neg_apply,neg_smul,Finset.sum_neg_distrib,smul_neg,neg_neg]
      using h⟩
  obtain ⟨_,v⟩ := coupled_gain eq src (neg_ne_zero.mpr one_ne_zero)
  simp only [neg_smul,one_smul,div_neg,div_one] at v
  obtain ⟨D,h⟩ := v
  refine ⟨e,D, fun x => ?_⟩
  have w : waveCurrent ((-ψ) x) = waveCurrent (ψ x) := by
    rw [Pi.neg_apply,← neg_one_smul ℝ (ψ x),current_smul]
    norm_num
  simpa only [w] using h x

/-- Simultaneous spacetime zoom and amplitude change. The
density gain is k²r³ and the new squared charge is q²/k². -/
theorem coupled_zoom_gain (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hr : 0 < r) (hk : k ≠ 0) :
    let b := k • dilatePotential r a
    let φ := k • dilateWave r ψ
    DiracMatrixA (r*m) 1 (q/k) b φ ∧ MaxwellSource (q/k) b φ ∧
      ContDiff ℝ 2 b ∧ ContDiff ℝ 2 φ ∧
      ∀ z, densityMatrix (φ z) = (k ^ 2 * r ^ 3) • densityMatrix (ψ (r • z)) := by
  intro b φ
  obtain ⟨e,h⟩ := coupled_gain (dilate_dirac eq r) (src.dilate hr) hk
  refine ⟨e,h,(dilate_smooth ha r r).const_smul k,
    (dilate_smooth hψ (r * √r) r).const_smul k,fun z => ?_⟩
  simp only [φ,Pi.smul_apply,densityMatrix_smul_real,densityMatrix_dilate hr,smul_smul]

end Zitter.SelfField
