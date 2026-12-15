/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.DensityJet
import Zitter.NullHelix

/-!
# The mass from a single local density matrix and its first derivatives

The readout acts on data, with no spinor, phase, potential or
charge as an input. On data from a Dirac solution it returns the
mass exactly, or reports that the event does not determine it.
A nonzero lightlike current always gives a reading.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
private abbrev β₀ := CorrelationCircle.B
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}

/-- Mass from the density matrix F and its four first derivatives Z.
The value is interpreted only for data from a Dirac solution.
At σ = 0 the second division is unnecessary, even at a flash. -/
def coherenceMass (F : M) (Z : Fin 4 → M) : Option ℝ :=
  let ρ := F.trace.re
  let E := fun i => (standardCoeffs i * F).trace.re
  let S := densityOperator Z * F
  let T := fun i => (standardCoeffs i * S).trace.re
  let g := ρ ^ 2 - ∑ i, E i * E i
  if ρ = 0 then none
  else if E 0 = 0 then some (T 0 / ρ ^ 2)
  else if g = 0 then none
  else some ((T 0 - E 0 * ((ρ * S.trace.re - ∑ i, E i * T i) / g)) / ρ ^ 2)

theorem density_trace_self (u : Col) :
    (densityMatrix u).trace.re = waveCurrent u 0 := by
  simpa only [one_mul, Matrix.one_mulVec, columnPair_self] using density_trace u 1

theorem density_moments (u : Col) (i : Fin 4) :
    (standardCoeffs i * densityMatrix u).trace.re = massMoments u i :=
  density_trace u (standardCoeffs i)

private theorem recover_coefficient {ρ σ g t r w : ℝ} (m : ℝ)
    (a : t = w * σ + ρ * m * ρ) (b : r = w * g) :
    (if ρ = 0 then none else if σ = 0 then some (t / ρ ^ 2)
     else if g = 0 then none else some ((t - σ * (r / g)) / ρ ^ 2)) =
    (if ρ ≠ 0 ∧ (σ = 0 ∨ g ≠ 0) then some m else none) := by
  rw [a, b]
  by_cases p : ρ = 0
  · simp [p]
  by_cases z : σ = 0
  · simp only [p, z, ↓reduceIte, mul_zero, zero_add, ne_eq, not_false_eq_true, true_or, and_self,
      Option.some.injEq]
    field_simp
  by_cases q : g = 0
  · simp [q, p, z]
  simp only [p, z, q, ↓reduceIte, mul_div_cancel_right₀ _ q, ne_eq, not_false_eq_true, false_or,
    and_self, Option.some.injEq]
  field_simp
  ring

/-- Solve the five real coefficient equations from a single jet
without dividing by the current square. -/
theorem coherenceMass_column (u : Col) (Z : Fin 4 → M) (m : ℝ) (w : Spacetime)
    (h : (densityOperator Z).mulVec u = columnSource (waveCurrent u 0 * m) w u) :
    coherenceMass (densityMatrix u) Z =
      if waveCurrent u 0 ≠ 0 ∧ (scalarDensity u = 0 ∨ Q (waveCurrent u) ≠ scalarDensity u ^ 2)
      then some m else none := by
  let c : Spacetime :=
    Fin.cons (α := fun _ => ℝ) (waveCurrent u 0 * m) (fun i => -w i.succ)
  let v := (densityOperator Z).mulVec u
  have d : v = w 0 • u + massFrame c u := h
  have e := massFrame_residual u v (w 0) c d
  have f : columnPair v ((standardCoeffs 0).mulVec u) =
      w 0 * scalarDensity u + waveCurrent u 0 * m * waveCurrent u 0 := by
    rw [d, (massFrame_expansion u (w 0) c).2, massMoments_zero]
    rfl
  have g := recover_coefficient m f e
  rw [columnPair_swap v u] at g
  simp only [coherenceMass, density_trace_self, density_moments, density_column,
    massMoments_zero, massMoments_gap]
  simp only [density_trace, ne_eq, sub_eq_zero]
  simpa only [ne_eq, sub_eq_zero] using g

/-- Exact inverse test for any real minimally coupled potential.
No assumption on the spatial action, magnetic lines, recurrence,
localization or field equations enters. -/
theorem coherenceMass_dirac (e : DiracMatrixA m 1 q a ψ) (x : Spacetime) :
    coherenceMass (densityMatrix (ψ x)) (densityJet (densityMatrix ∘ ψ) x) =
      if waveCurrent (ψ x) 0 ≠ 0 ∧ (scalarDensity (ψ x) = 0 ∨
        Q (waveCurrent (ψ x)) ≠ scalarDensity (ψ x) ^ 2)
      then some m else none := by
  obtain ⟨w, h⟩ := densityOperator_source e x
  exact coherenceMass_column _ _ _ w h

/-- At a nonzero lightlike current the Gram gap and scalar density
both vanish. The scalar projection alone recovers the mass. -/
theorem flash_coherence_mass (e : DiracMatrixA m 1 q a ψ) (h : NullAt ψ x) :
    coherenceMass (densityMatrix (ψ x)) (densityJet (densityMatrix ∘ ψ) x) = some m := by
  rw [coherenceMass_dirac e, ite_eq_left]
  refine ⟨h.1.ne', Or.inl ?_⟩
  have z := h.2
  rw [current_square] at z
  exact (sq_eq_zero_iff.mp ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp z).1)

/-- Equal density data to first order at one point with a reading
suffice for mass equality. The two potentials, charges and phases
are allowed to differ. -/
theorem density_jet_unique_mass (e : DiracMatrixA m 1 q a ψ) (f : DiracMatrixA n 1 p b φ)
    (read : waveCurrent (ψ x) 0 ≠ 0 ∧ (scalarDensity (ψ x) = 0 ∨
      Q (waveCurrent (ψ x)) ≠ scalarDensity (ψ x) ^ 2))
    (val : densityMatrix (ψ x) = densityMatrix (φ x))
    (jet : densityJet (densityMatrix ∘ ψ) x = densityJet (densityMatrix ∘ φ) x) : m = n := by
  have r := coherenceMass_dirac e x
  rw [ite_eq_left read, val, jet, coherenceMass_dirac f] at r
  split at r
  · exact Option.some.inj r.symm
  · contradiction

/-- Equal entire histories allow every mass exactly when no event
returns a reading. At nonzero target charge p the alternative
spinor may even be taken identical to ψ. The target potential
ranges over arbitrary real functions, with no boundary or Maxwell
condition. The quantifier also covers the original mass. -/
theorem density_mass_spectrum (e : DiracMatrixA m 1 q a ψ) (hp : p ≠ 0) (n : ℝ) :
    (∃ (b : Pot) (φ : Spinor), DiracMatrixA n 1 p b φ ∧
      densityMatrix ∘ ψ = densityMatrix ∘ φ) ↔
    n = m ∨ ∀ y, coherenceMass (densityMatrix (ψ y)) (densityJet (densityMatrix ∘ ψ) y) =
      none := by
  constructor
  · rintro ⟨b, φ, f, obs⟩
    by_cases h : n = m
    · exact Or.inl h
    refine Or.inr fun y => ?_
    rw [coherenceMass_dirac e]
    split
    next ok =>
      exact (h (density_jet_unique_mass e f ok (congrFun obs y)
        (congrFun (congrArg densityJet obs) y)).symm).elim
    · rfl
  rintro (rfl | h)
  · refine ⟨fun y => p⁻¹ • q • a y, ψ, ?_, rfl⟩
    rw [same_spinor_iff e]
    intro y
    simp [smul_inv_smul₀ hp]
  · have away : ∀ y, waveCurrent (ψ y) 0 ≠ 0 → scalarDensity (ψ y) ≠ 0 ∧
        Q (waveCurrent (ψ y)) = scalarDensity (ψ y) ^ 2 := by
      intro y pos
      have k := h y
      rw [coherenceMass_dirac e] at k
      by_contra! bad
      have ok : scalarDensity (ψ y) = 0 ∨ Q (waveCurrent (ψ y)) ≠ scalarDensity (ψ y) ^ 2 :=
        or_iff_not_imp_left.mpr bad
      simp [pos, ok] at k
    exact ⟨_, ψ, mass_reassignment e hp away n, rfl⟩

/-- If two different masses fit, no event has a reading. -/
theorem same_spinor_no_reading (e : DiracMatrixA m 1 q a ψ)
    (f : DiracMatrixA n 1 p b ψ) (hne : n ≠ m) (x : Spacetime) :
    coherenceMass (densityMatrix (ψ x)) (densityJet (densityMatrix ∘ ψ) x) = none := by
  rw [coherenceMass_dirac e]
  split
  next ok => exact (hne (density_jet_unique_mass e f ok rfl rfl).symm).elim
  · rfl

theorem smooth_scalar_order (k : WithTop ℕ∞) : ContDiff ℝ k scalarDensity := by
  apply Complex.reCLM.contDiff.comp (f := fun u : Col => star u ⬝ᵥ β₀.mulVec u)
  unfold Matrix.mulVec dotProduct
  have hs (i : Fin 4) : ContDiff ℝ k (fun u : Col => star u i) :=
    Complex.conjCLE.contDiff.comp (contDiff_apply ℝ (fun _ => ℂ) i)
  fun_prop

/-- Smoothness is retained if the correction has no zeros in its
denominator. The formula for the second potential contains no
derivatives of the original wave. -/
theorem smooth_mass_reassignment {k : WithTop ℕ∞} (ha : ContDiff ℝ k a)
    (hψ : ContDiff ℝ k ψ) (nz : ∀ y, scalarDensity (ψ y) ≠ 0) (m n q p : ℝ) :
    ContDiff ℝ k (fun y => p⁻¹ • (q • a y +
      ((m - n) / scalarDensity (ψ y)) • waveCurrent (ψ y))) := by
  have cur : ContDiff ℝ k (fun y => waveCurrent (ψ y)) :=
    contDiff_pi.mpr fun i => (smooth_current_order k i).comp hψ
  have sc : ContDiff ℝ k (fun y => scalarDensity (ψ y)) := (smooth_scalar_order k).comp hψ
  have cp (d : ℝ) : ContDiff ℝ k (fun _ : Spacetime => d) := contDiff_const
  exact (cp p⁻¹).smul (((cp q).smul ha).add (((cp (m - n)).div sc nz).smul cur))

end Zitter.SelfField
