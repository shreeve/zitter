/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.MomentumVirial

/-!
# Checks on the observables entering the charge bounds

Use test columns, a uniform electric field and compact unit-charge
profiles. These are checks on definitions, not existence assertions
for a normalized solution of the nonlinear system.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

/-- The displacement can have either sign and can saturate its
pointwise bound. The positive rest column has zero displacement. -/
theorem displacement_examples :
    columnPair spinUp spinUp = 1 ∧ columnPair spinUp ![0, 1, 0, 0] = 0 ∧
    displacementFlux 0 spinUp = 0 ∧
    displacementFlux 0 ![1, 0, 0, -Complex.I] = 1 ∧
    displacementFlux 0 ![1, 0, 0, Complex.I] = -1 := by
  norm_num [columnPair, spinUp, displacementFlux, K, A, CorrelationCircle.B,
    standardCoeffs, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Complex.mul_re, Complex.mul_im]

/-- A constant potential can act on a constant test spinor.
The covariant spatial action is sensitive to the potential even
when the field strength vanishes. -/
theorem action_examples :
    let ψ : Spinor := fun _ => spinUp
    let a : Pot := fun _ => basis 1
    spatialAction 1 0 ψ 0 = 0 ∧ spatialAction 1 a ψ 0 ≠ 0 ∧
    actionDensity 1 0 ψ 0 = 0 ∧ actionDensity 1 a ψ 0 = 1 := by
  intro ψ a
  have h (x) : spatialAction 1 0 ψ x = 0 := by
    simp [spatialAction, kineticColumn, firstD, ψ]
  have k (x) : spatialAction 1 a ψ x = ![0, 0, 0, 1] := by
    funext i
    fin_cases i <;> norm_num [spatialAction, kineticColumn, firstD, ψ, a, basis, spinUp,
      current_entries, A, standardCoeffs, η, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_four, Pi.single_apply]
  refine ⟨h 0, fun e => ?_, ?_, ?_⟩
  · rw [k] at e
    exact one_ne_zero (congrFun e 3)
  · simp [actionDensity, profile, h, waveCurrent]
  · norm_num [actionDensity, profile, k, waveCurrent, dotProduct, Fin.sum_univ_four]

/-- Vanishing field and a uniform unit electric field, respectively. -/
theorem field_examples :
    fieldDensity 0 0 = 0 ∧ fieldDensity (fun x => x 1 • basis 0) 0 = 1/2 := by
  let A : Pot := fun x => x 1 • basis 0
  have e (i x) : firstD A i x = basis i 1 • basis 0 := by
    have c : Differentiable ℝ (fun x : Spacetime => x 1) := differentiable_apply 1
    have d : Differentiable ℝ A := c.smul (differentiable_const (basis 0))
    have h : HasDerivAt (fun s : ℝ => (x + s • basis i) 1) (basis i 1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (basis i 1)).const_add (x 1)
    exact (first_line d x i).unique (h.smul_const (basis 0))
  have z (i x) : firstD (0 : Pot) i x = 0 := by simp [firstD]
  have p := radiation_energy 0 (slice 0 0)
  have r := radiation_energy A (slice 0 0)
  norm_num [strength, z, e, η, basis, Pi.single_apply] at p r
  change radiationStress 0 0 0 (slice 0 0) = 0 ∧ radiationStress A 0 0 (slice 0 0) = 1/2
  constructor <;> linarith

theorem virial_zero (T : Tensor) (P : ℝ)
    (ret : ∀ (i : Fin 3) x, T 0 i.succ P x = T 0 i.succ 0 x) :
    virialChange T P = 0 := by simp [virialChange, ret]

private theorem block_test (u : Col) :
    ∃ ψ : Spinor, (∀ t, chargeAt ψ t = waveCurrent u 0) ∧
    ∀ (f : Col → ℝ), f 0 = 0 → (∫ z, f (profile ψ z) ∂slab 1) = f u := by
  classical
  let U : Set Space := Icc 0 1
  let ψ : Spinor := fun x => if (fun i : Fin 3 => x i.succ) ∈ U then u else 0
  have e (f : Col → ℝ) (hf : f 0 = 0) (t : ℝ) (x : Space) :
      f (profile ψ (t, x)) = U.indicator (fun _ => f u) x := by
    have hx : (fun i : Fin 3 => slice t x i.succ) = x := by funext i; fin_cases i <;> rfl
    by_cases h : x ∈ U <;> simp [profile, ψ, hx, h, indicator, hf]
  have int (b : ℝ) : (∫ x, U.indicator (fun _ => b) x) = b := by
    rw [integral_indicator_const _ measurableSet_Icc]
    simp [Measure.real, Real.volume_Icc_pi]
  refine ⟨ψ, ?_, ?_⟩
  · intro t
    rw [← profile_charge]
    simp_rw [e (fun v => waveCurrent v 0) (by simp [waveCurrent])]
    exact int _
  · intro f hf
    have hi : Integrable (U.indicator (fun _ => f u)) := by
      rw [integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const isCompact_Icc.measure_lt_top.ne
    have w : Integrable (fun z => f (profile ψ z)) (slab 1) := by
      have h : (fun z => f (profile ψ z)) =
          fun z : ℝ × Space => U.indicator (fun _ => f u) z.2 :=
        funext fun z => e f hf z.1 z.2
      rw [h]
      exact hi.comp_snd _
    apply Eq.trans (slab_constant zero_le_one w (C := f u) ?_) (one_mul _)
    intro t _
    simp_rw [e f hf]
    exact int _

/-- Two normalized trial profiles on a unit cube, at rest and with
a null current. They test travel and the trace error at m = E = 1. -/
theorem travel_examples :
    (∃ ψ : Spinor, (∀ t, chargeAt ψ t = 1) ∧ travel ψ 1 = 0 ∧ traceGap 1 1 ψ 1 = 0) ∧
    (∃ ψ : Spinor, (∀ t, chargeAt ψ t = 1) ∧ travel ψ 1 = 1 ∧ traceGap 1 1 ψ 1 = 1) := by
  have check (u : Col) (h : waveCurrent u 0 = 1) :
      ∃ ψ : Spinor, (∀ t, chargeAt ψ t = 1) ∧ travel ψ 1 = ‖current3 u‖ ∧
        traceGap 1 1 ψ 1 = |1 - scalarDensity u| := by
    obtain ⟨ψ, n, e⟩ := block_test u
    refine ⟨ψ, fun t => (n t).trans h, e (fun v => ‖current3 v‖) ?_, ?_⟩
    · exact (norm_nonneg _).antisymm' (by simpa [waveCurrent] using causal_current 0)
    · rw [traceGap, one_mul, one_mul, e scalarDensity (by simp [scalarDensity])]
  have rest := check spinUp (by norm_num [waveCurrent, spinUp, dotProduct, Fin.sum_univ_four])
  let u := (Real.sqrt 2 / 2) • (![1, 0, 0, -1] : Col)
  have j : waveCurrent u = ![1, 1, 0, 0] := by
    unfold u
    rw [current_smul, div_pow, Real.sq_sqrt (by norm_num)]
    funext i
    fin_cases i <;> norm_num [waveCurrent, A, standardCoeffs, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]
  have a : ‖current3 spinUp‖ = 0 := by
    have e := current3_sq spinUp
    norm_num [PositiveRing.spatialSq, waveCurrent, A, standardCoeffs, spinUp,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four] at e
    exact norm_eq_zero.mpr e
  have b : ‖current3 u‖ = 1 := by
    have e := current3_sq u
    norm_num [PositiveRing.spatialSq, j] at e
    exact e.resolve_right (by linarith [norm_nonneg (current3 u)])
  have c : scalarDensity spinUp = 1 := by
    norm_num [scalarDensity, spinUp, CorrelationCircle.B, standardCoeffs, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four]
  have d : scalarDensity u = 0 := by
    norm_num [u, scalarDensity, star_smul, smul_dotProduct, Matrix.mulVec_smul,
      dotProduct_smul, CorrelationCircle.B, standardCoeffs, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Complex.mul_re, Complex.mul_im]
  constructor
  · simpa [a, c] using rest
  · simpa [b, d] using check u (by rw [j]; rfl)

end Zitter.SelfField
