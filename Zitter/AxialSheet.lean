/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AxialSheetGlobal
import Zitter.AxialSheetRuler
import Zitter.AlignedMovie
import Zitter.PlanarMaxwell

/-!
# Exact fully polarized Maxwell--Dirac sheets

The electrostatic system yields genuine solutions on all spacetime.
Every transverse plane has constant density. This checks the role
of finite particle number in the strict spin theorem.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev State := Fin 4 → ℝ
variable {m q s : ℝ} {z : State} {u : ℝ → State}
private abbrev Col := Fin 4 → ℂ
variable {x : Spacetime}

/-- The spin-up column in phase quadrature. -/
def axialSheetColumn (z : State) : Col := ![↑(z 0), 0, Complex.I * ↑(z 1), 0]

/-- Electrostatic potential with h = -q A⁰. Use with q ≠ 0. -/
def axialSheetPotential (q : ℝ) (z : State) : Spacetime := ![-z 2 / q, 0, 0, 0]

theorem axial_sheet_examples (hq : q ≠ 0) :
    axialSheetColumn 0 = 0 ∧ axialSheetPotential q 0 = 0 ∧
    axialSheetColumn ![1, 0, 1, 0] ≠ 0 ∧ axialSheetPotential q ![1, 0, 1, 0] ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [axialSheetColumn]
  · funext i
    fin_cases i <;> simp [axialSheetPotential]
  · intro e
    have r := congrFun e 0
    simp [axialSheetColumn] at r
  intro e
  have r := congrFun e 0
  simp [axialSheetPotential, hq] at r

theorem axial_sheet_current (z : State) :
    waveCurrent (axialSheetColumn z) = ![z 0 ^ 2 + z 1 ^ 2, 0, 0, 0] := by
  funext i
  fin_cases i <;> simp [axialSheetColumn, waveCurrent, A, standardCoeffs, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four, Complex.mul_re, Complex.mul_im]
  ring

theorem axial_sheet_spin (z : State) :
    axialCurrent (axialSheetColumn z) 3 = waveCurrent (axialSheetColumn z) 0 := by
  have a : sigmaZ (axialSheetColumn z) = axialSheetColumn z := by
    funext i
    fin_cases i <;> simp [sigmaZ, axialSheetColumn]
  rw [axial_z, spinProjection, a, ← columnPair_self, columnPair]
  ring

theorem axial_sheet_regular (hu : ContDiff ℝ 2 u) (q : ℝ) :
    ContDiff ℝ 2 (fun x : Spacetime => axialSheetColumn (u (x 3))) ∧
    ContDiff ℝ 2 (fun x : Spacetime => axialSheetPotential q (u (x 3))) := by
  have h := hu.comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 3)
  constructor
  · apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_pi.mp h 0)
    · exact contDiff_const
    · exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_pi.mp h 1))
    · exact contDiff_const
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (contDiff_pi.mp h 2).neg.div_const q
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

private theorem axial_col_deriv (h : HasDerivAt u z s) :
    HasDerivAt (axialSheetColumn ∘ u) (axialSheetColumn z) s := by
  have d := hasDerivAt_pi.mp h
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (d 0).ofReal_comp
  · exact hasDerivAt_const _ _
  · exact (d 1).ofReal_comp.const_mul Complex.I
  · exact hasDerivAt_const _ _

private theorem sheet_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} (h : HasDerivAt f v (x 3)) (i : Fin 4) :
    HasDerivAt (fun r : ℝ => f ((x + r • basis i) 3)) (basis i 3 • v) 0 := by
  exact h.scomp_of_eq 0 (loss_coordinate_line x i 3) (by simp)

set_option maxHeartbeats 800000 in
-- Expand all four complex components of the Dirac operator.
private theorem axial_sheet_action (m : ℝ) (hq : q ≠ 0) (z : State) :
    ∑ i, (currentMatrix i).mulVec
      (Complex.I • (basis i 3 • axialSheetColumn (axialSheetFlow m q z))) =
        columnSource m (q • axialSheetPotential q z) (axialSheetColumn z) := by
  rw [columnSource_expand]
  change _ = m • CorrelationCircle.B.mulVec (axialSheetColumn z) +
    ∑ i, (η i * (q • axialSheetPotential q z) i) • (currentMatrix i).mulVec (axialSheetColumn z)
  funext i
  simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct]
  fin_cases i <;> apply Complex.ext <;>
    simp [current_entries, CorrelationCircle.B, A, standardCoeffs, axialSheetColumn, axialSheetFlow,
      axialSheetPotential, basis, η, Complex.real_smul, Complex.mul_re, Complex.mul_im] <;>
    field_simp <;> ring

/-- The electrostatic system solves the four-component equation for ℏ = 1. -/
theorem axial_sheet_dirac (hq : q ≠ 0)
    (d : ∀ y, HasDerivAt u (axialSheetFlow m q (u y)) y) :
    DiracMatrixA m 1 q (fun x => axialSheetPotential q (u (x 3)))
      (fun x => axialSheetColumn (u (x 3))) := by
  rw [dirac_column_iff]
  intro x
  exact ⟨_, fun i => sheet_line (axial_col_deriv (d (x 3))) i, axial_sheet_action m hq _⟩

private def slope (q : ℝ) (z : State) : Spacetime := ![-z 3 / q, 0, 0, 0]

private theorem first_potential (d : HasDerivAt u (axialSheetFlow m q (u s)) s) :
    HasDerivAt (axialSheetPotential q ∘ u) (slope q (u s)) s := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (axial_flow_parts d).2.2.1.neg.div_const q
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _

private theorem second_potential (hq : q ≠ 0)
    (d : HasDerivAt u (axialSheetFlow m q (u s)) s) :
    HasDerivAt (slope q ∘ u) ((-q) • waveCurrent (axialSheetColumn (u s))) s := by
  rw [axial_sheet_current]
  apply hasDerivAt_pi.mpr
  intro i
  simp only [Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · convert (axial_flow_parts d).2.2.2.neg.div_const q using 1
    · rfl
    change -q * (u s 0 ^ 2 + u s 1 ^ 2) = _
    field_simp
  all_goals
    change HasDerivAt (fun _ : ℝ => (0 : ℝ)) (-q * 0) s
    rw [mul_zero]
    exact hasDerivAt_const _ _

/-- The same static column sources the electrostatic field in Lorenz gauge. -/
theorem axial_sheet_maxwell (hq : q ≠ 0)
    (d : ∀ y, HasDerivAt u (axialSheetFlow m q (u y)) y) :
    MaxwellSource q (fun x => axialSheetPotential q (u (x 3)))
      (fun x => axialSheetColumn (u (x 3))) := by
  refine ⟨fun i x => basis i 3 • slope q (u (x 3)), fun x => ?_⟩
  refine ⟨_, fun i => ⟨sheet_line (first_potential (d (x 3))) i,
    (sheet_line (second_potential hq (d (x 3))) i).const_smul (basis i 3)⟩, ?_, ?_⟩
  · simp [basis, Fin.sum_univ_four, slope]
  · simp [basis, Fin.sum_univ_four, η]

end Zitter.SelfField
