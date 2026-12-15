/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.FreeDirac

/-!
# The free Dirac assumptions leave the mass undetermined

The Hamiltonian's coefficient matrices are held fixed.
The energy of the rest wave changes when the mass changes.
-/

namespace Zitter

/-- Any fixed coefficients admitting complete relativistic modes at one positive mass
admit them at every positive mass. -/
theorem change_mass {n : ℕ} {C : Fin 4 → SpinMatrix n} {m m' : ℝ}
    (hm : 0 < m) (hm' : 0 < m') (h : OnShellModes C m) : OnShellModes C m' := by
  have r := ((onShellModes_iff hm.ne').mp h).relations hm.ne'
  exact (onShellModes_iff hm'.ne').mpr (r.relativistic m')

/-- For every proposed positive mass, the same four-component coefficients work,
and there is a genuine nonzero solution of the corresponding free matrix equation. -/
theorem every_positive_mass {m ħ : ℝ} (hm : 0 < m) (hħ : ħ ≠ 0) :
    OnShellModes standardCoeffs m ∧
      ∃ Ψ, DiracMatrix m ħ Ψ ∧ Ψ 0 ≠ 0 := by
  refine ⟨(onShellModes_iff hm.ne').mpr (standard_relativistic m),
    _, (standard_rest_iff hm.ne' hħ m).mpr rfl, ?_⟩
  intro h
  simpa [columnWave, spinUp] using congrFun h 0

/-- Even requiring a nonzero solution and the standard minimal representation does
not select a unique positive mass. -/
theorem free_mass_not_unique {ħ : ℝ} (hħ : ħ ≠ 0) :
    ¬ ∃! m : ℝ, 0 < m ∧ OnShellModes standardCoeffs m ∧
      ∃ Ψ, DiracMatrix m ħ Ψ ∧ Ψ 0 ≠ 0 := by
  rintro ⟨m, ⟨hm, _⟩, unique⟩
  have h2 : 0 < 2 * m := by positivity
  have e := unique (2 * m) ⟨h2, every_positive_mass h2 hħ⟩
  linarith

end Zitter
