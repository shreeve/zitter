/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CoherenceMass
import Zitter.MassOffset

/-!
# Sharp tests of the local mass readout

Use prescribed fields only. A fixed C² potential, finite total
charge and exact density matrices at all events need not suffice
to identify a mass. They do suffice at one flash to first order.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
private abbrev β₀ := CorrelationCircle.B
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}

/-- Even with a known potential one can keep the entire density
matrix history while changing the phase and the mass. -/
theorem one_sector_history (m n : ℝ) (z : ℂ) :
    densityMatrix ∘ lossWave m z 0 = densityMatrix ∘ lossWave n z 0 := by
  funext y
  have e (r : ℝ) : lossWave r z 0 y =
      Complex.exp (↑(-r*y 0) * Complex.I) • lossWave 0 z 0 y := by
    funext j
    fin_cases j <;> simp [lossWave, lossSeed, Complex.real_smul] <;> ring
  have h (r : ℝ) : Complex.exp (↑(-r*y 0) * Complex.I) *
      star (Complex.exp (↑(-r*y 0) * Complex.I)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp
  rw [Function.comp_apply, Function.comp_apply, e m, e n, densityMatrix_phase _ (h m),
    densityMatrix_phase _ (h n)]

/-- The offset example has a nonzero magnetic field and fails
the sourced Maxwell equations at all target masses. -/
theorem mass_offset_external (hq : q ≠ 0) (m n : ℝ) :
    let φ := lossWave m ((π : ℂ)⁻¹) 0
    let b := fun y => lossPotential q y + ((m - n) / q) • basis 0
    strength b 1 2 0 ≠ 0 ∧ ¬ MaxwellSource q b φ := by
  intro φ b
  obtain ⟨_, _, pos, all⟩ := one_spinor_all_masses hq m
  obtain ⟨hb, eq, _, _⟩ := all n
  constructor
  · rw [show strength b = _ from eq, (loss_magnetic hq 0).2.2]
    simp [lossDen, lossAxis, hq]
  · intro src
    have f := gauss_slice src hb 0 0
    have z (i : Fin 3) : pd (fun _ => 0) i 0 = 0 := by simp [pd]
    rw [show strength b = _ from eq] at f
    simp only [loss_electric hq, z, Finset.sum_const_zero] at f
    exact mul_ne_zero hq (pos _).ne' (neg_eq_zero.mp f.symm)

/-- At the initial slice even the exact spinor values agree across
all masses. Each first jet distinguishes them. The upper sector
alone has no reading anywhere. A node also returns none. -/
theorem coherenceMass_examples (m : ℝ) :
    (∀ y : Space, coherenceMass (densityMatrix (lossClock m (slice 0 y)))
      (densityJet (densityMatrix ∘ lossClock m) (slice 0 y)) = some m) ∧
    (∀ x, let φ := lossWave m ((π : ℂ)⁻¹) 0
          coherenceMass (densityMatrix (φ x)) (densityJet (densityMatrix ∘ φ) x) = none) ∧
    coherenceMass 0 0 = none := by
  refine ⟨fun y => flash_coherence_mass (lossClock_dirac one_ne_zero m)
    ⟨lossClock_density_pos _ _, lossClock_light _ _ rfl⟩, fun x => ?_, by simp [coherenceMass]⟩
  exact same_spinor_no_reading (silent_loss_mode one_ne_zero m).1
    ((one_spinor_all_masses one_ne_zero m).2.2.2 (m+1)).2.2.1 (by linarith) x

/-- The branch with both nonzero scalar and pseudoscalar is
realized by a finite-charge Dirac wave. -/
theorem mixed_mass_reading (m : ℝ) :
    let φ := lossWave m 1 (2 * Complex.I)
    scalarDensity (φ 0) = -3 ∧ Q (waveCurrent (φ 0)) = 25 ∧
    coherenceMass (densityMatrix (φ 0)) (densityJet (densityMatrix ∘ φ) 0) = some m := by
  intro φ
  have v : φ 0 = ![1,0,2*Complex.I,0] := by
    funext i
    fin_cases i <;> simp [φ, lossWave, lossSeed, lossFactor, lossDen]
  have d : waveCurrent (φ 0) 0 = 5 := by
    unfold φ
    norm_num [loss_density, norm_mul, lossDen]
  have s : scalarDensity (φ 0) = -3 := by
    rw [v]
    norm_num [scalarDensity, CorrelationCircle.B, standardCoeffs, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four]
  have k : Q (waveCurrent (φ 0)) = 25 := by
    rw [current_square, s, v]
    norm_num
  refine ⟨s, k, ?_⟩
  have eq : DiracMatrixA m 1 1 (lossPotential 1) φ := loss_dirac one_ne_zero m _ _
  rw [coherenceMass_dirac eq]
  norm_num [s, d, k]

end Zitter.SelfField
