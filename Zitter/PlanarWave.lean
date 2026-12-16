/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PlanarGlobal
import Zitter.SourceInverse

/-!
# A stationary planar solution of the matrix Dirac equation

The independent coordinate is x¹. The two real amplitudes occupy
slots zero and three, in relative phase i. The prescribed scalar
and transverse vector potentials will be sourced by this same wave.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev State := Fin 6 → ℝ
variable {m q s : ℝ} {z : State} {u : ℝ → State}
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {x : Spacetime}

/-- Spinor in terms of the sum and difference of its real amplitudes. -/
def planarColumn (z : State) : Col :=
  ![↑((z 0 + z 1) / 2), 0, 0, Complex.I * ↑((z 0 - z 1) / 2)]

/-- Contravariant potential in terms of h,k. Use with nonzero q. -/
def planarPotential (q : ℝ) (z : State) : Spacetime :=
  ![-(z 2 + z 3) / (2*q), 0, (z 3 - z 2) / (2*q), 0]

theorem planar_data_examples (m w : ℝ) (hq : q ≠ 0) :
    planarColumn 0 = 0 ∧ planarPotential q 0 = 0 ∧
    planarColumn (planarSeed m w) = ![1,0,0,0] ∧
    planarPotential q (planarSeed m w) 2 = 1 / (2*q) ∧ 1 / (2*q) ≠ 0 := by
  refine ⟨?_,?_,?_,?_,one_div_ne_zero (mul_ne_zero two_ne_zero hq)⟩
  · funext i
    fin_cases i <;> simp [planarColumn]
  · funext i
    fin_cases i <;> simp [planarPotential]
  · funext i
    fin_cases i <;> norm_num [planarColumn, planarSeed]
  · change (m + 1 - m) / (2*q) = _
    ring

theorem planar_current (z : State) :
    waveCurrent (planarColumn z) =
      ![(z 0 ^ 2 + z 1 ^ 2) / 2, 0, (z 1 ^ 2 - z 0 ^ 2) / 2, 0] := by
  funext i
  fin_cases i <;> simp [planarColumn, waveCurrent, A, standardCoeffs, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four, Complex.mul_re, Complex.mul_im, -Complex.ofReal_div] <;> ring

theorem planar_scalar (z : State) : scalarDensity (planarColumn z) = z 0 * z 1 := by
  simp [scalarDensity, planarColumn, CorrelationCircle.B, standardCoeffs, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four, Complex.mul_re, Complex.mul_im, -Complex.ofReal_div]
  ring

theorem planar_blind (z : State) :
    Q (waveCurrent (planarColumn z)) = scalarDensity (planarColumn z) ^ 2 := by
  rw [current_square]
  simp [planarColumn]

theorem planar_column_smooth : ContDiff ℝ 2 planarColumn := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ 2 fun z : State => (↑((z 0 + z 1) / 2) : ℂ)
    exact Complex.ofRealCLM.contDiff.comp (f := fun z : State => (z 0 + z 1) / 2) (by fun_prop)
  · exact contDiff_const
  · exact contDiff_const
  · change ContDiff ℝ 2 fun z : State => Complex.I * ↑((z 0 - z 1) / 2)
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (f := fun z : State => (z 0 - z 1) / 2) (by fun_prop))

theorem planar_potential_smooth (q : ℝ) : ContDiff ℝ 2 (planarPotential q) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ 2 fun z : State => -(z 2 + z 3) / (2*q)
    fun_prop
  · exact contDiff_const
  · change ContDiff ℝ 2 fun z : State => (z 3 - z 2) / (2*q)
    fun_prop
  · exact contDiff_const

theorem planar_column_deriv (h : HasDerivAt u z s) :
    HasDerivAt (planarColumn ∘ u) (planarColumn z) s := by
  have d := hasDerivAt_pi.mp h
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (((d 0).add (d 1)).div_const 2).ofReal_comp
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact (((d 0).sub (d 1)).div_const 2).ofReal_comp.const_mul Complex.I

theorem planar_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} (h : HasDerivAt f v (x 1)) (i : Fin 4) :
    HasDerivAt (fun r : ℝ => f ((x + r • basis i) 1)) (basis i 1 • v) 0 := by
  exact h.scomp_of_eq 0 (loss_coordinate_line x i 1) (by simp)

set_option maxHeartbeats 800000 in
-- Expand all four complex components of the Dirac operator.
private theorem planar_action (m : ℝ) (hq : q ≠ 0) (z : State) :
    ∑ i, (currentMatrix i).mulVec
      (Complex.I • (basis i 1 • planarColumn (planarSystem m q z))) =
        columnSource m (q • planarPotential q z) (planarColumn z) := by
  rw [columnSource_expand]
  change _ = m • CorrelationCircle.B.mulVec (planarColumn z) +
    ∑ i, (η i * (q • planarPotential q z) i) • (currentMatrix i).mulVec (planarColumn z)
  funext i
  simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct]
  fin_cases i <;>
    simp [current_entries, CorrelationCircle.B, A, standardCoeffs,
      planarColumn, planarSystem, planarPotential, basis, η,
      Complex.real_smul] <;>
    field_simp <;> ring_nf
  simp [Complex.I_sq]
  ring

/-- Exact matrix Dirac equation on all of spacetime, in units ℏ = 1. -/
theorem planar_dirac (hq : q ≠ 0) (d : ∀ y, HasDerivAt u (planarSystem m q (u y)) y) :
    DiracMatrixA m 1 q (fun y => planarPotential q (u (y 1)))
      (fun y => planarColumn (u (y 1))) := by
  rw [dirac_column_iff]
  intro y
  exact ⟨_,fun i => planar_line (planar_column_deriv (d (y 1))) i,planar_action m hq _⟩

end Zitter.SelfField
