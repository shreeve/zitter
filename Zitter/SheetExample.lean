/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SheetSharp
import Zitter.PlanarSharp

/-!
# Scalar density examples in the full field equations

Here the observable is an ordinary function of a single real
spatial coordinate. It is the zeroth component of the current
of a genuine Maxwell--Dirac solution, with no external field.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev State := Fin 6 → ℝ
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {m q : ℝ}

/-- Ordinary derivatives of the time component of the number
current along the normal to the plane at the origin. -/
def normalDensity (ψ : Spinor) (n : ℕ) : ℝ :=
  iteratedDeriv n (fun x : ℝ => waveCurrent (ψ (x • basis 1)) 0) 0

theorem normalDensity_planar (u : ℝ → State) :
    normalDensity (fun y => planarColumn (u (y 1))) = sheetDensity u := by
  funext n
  simp [normalDensity,basis,planar_current,sheetDensity]

theorem normalDensity_zero : normalDensity 0 = 0 := by
  have e : (fun y : Spacetime => planarColumn ((0 : ℝ → State) (y 1))) = 0 := by
    funext y
    exact (planar_data_examples 1 0 (q := 1) one_ne_zero).1
  rw [← e,normalDensity_planar,sheet_zero.1]

/-- Arbitrary m ≥ 1 with m q² = 4. The actual number density
of a coupled solution has the five common derivatives at zero,
and the sixth gives back the two parameters. -/
theorem sheet_five_solution (hm : 1 ≤ m) (hp : m * q ^ 2 = 4) :
    ∃ (ψ : Spinor) (a : Pot), ContDiff ℝ 2 ψ ∧ ContDiff ℝ 2 a ∧
      DiracMatrixA m 1 q a ψ ∧ MaxwellSource q a ψ ∧
      (∀ i j, strength a i j 0 = 0) ∧ waveCurrent (ψ 0) = ![1,0,0,0] ∧
      (∀ t : ℝ, ¬ Integrable (fun y : Fin 3 → ℝ => waveCurrent (ψ ![t,y 0,y 1,y 2]) 0)) ∧
      (let N := normalDensity ψ
       N 0 = 1 ∧ N 1 = 1 ∧ N 2 = 1 ∧ N 3 = 1 ∧ N 4 = -15 ∧ N 5 = -79 ∧
       N 6 = -255 + 4*q^4 ∧ sheetRead N = some (m,q^2)) := by
  have hq : q ≠ 0 := by intro r; rw [r] at hp; norm_num at hp
  obtain ⟨v,e,hv,d,g⟩ := sheet_five hm hp
  obtain ⟨hψ,ha⟩ := planar_regular hv q
  have p : v 0 4 = 0 := by rw [e]; rfl
  have l : v 0 5 = 0 := by rw [e]; rfl
  have z : v 0 0 ≠ 0 := by simp [e]
  refine ⟨_,_,hψ,ha,planar_dirac hq d,planar_maxwell hq d,
    planar_no_field hv p l (d 0),?_,fun _ => planar_not_integrable hv.continuous z,?_⟩
  · norm_num [planar_current,e]
  · rw [normalDensity_planar]
    exact g

/-- A symmetric profile with positive central density can fail
the scalar readout's domain test. This gives no nonuniqueness
claim for the complete profile. -/
theorem sheet_symmetric_control :
    ∃ (ψ : Spinor) (a : Pot), ContDiff ℝ 2 ψ ∧ ContDiff ℝ 2 a ∧
      DiracMatrixA 1 1 1 a ψ ∧ MaxwellSource 1 a ψ ∧
      normalDensity ψ 0 = 1 ∧ normalDensity ψ 1 = 0 ∧
      normalDensity ψ 2 = -4 ∧ sheetRead (normalDensity ψ) = none := by
  obtain ⟨v,e,hv,d⟩ := planar_global (z := ![1,1,2,2,0,0]) zero_le_one 1 two_pos two_pos rfl rfl
  obtain ⟨hψ,ha⟩ := planar_regular hv 1
  obtain ⟨a,b,c,_⟩ := sheet_derivatives e d
  norm_num at a b c
  refine ⟨_,_,hψ,ha,planar_dirac one_ne_zero d,planar_maxwell one_ne_zero d,?_⟩
  rw [normalDensity_planar]
  exact ⟨a,b,c,by norm_num [sheetRead,a,b,c]⟩

theorem fieldCurrent_zero : fieldCurrent 0 = 0 := by
  have v : ContDiff ℝ 2 (0 : Pot) := contDiff_const
  funext x
  simpa using fieldCurrent_combination v v 0 0 x

/-- The projected and chart potentials are nonzero on actual data.
The mass direction is the unit time vector here, whereas the
chart potential has a nonzero spatial component. -/
theorem density_data_nonzero :
    ∃ (ψ : Spinor) (a : Pot), DiracMatrixA 1 1 1 a ψ ∧ MaxwellSource 1 a ψ ∧
      (let D := densityMatrix ∘ ψ
       matrixCurrent (D 0) 0 = 1 ∧ massDirection (D 0) 0 = 1 ∧
       projectedPotential (D 0) (densityJet D 0) 2 = 1 / 2 ∧
       chartPotential D 0 0 2 = 1 / 2 ∧ fieldCurrent (chartPotential D 0) 0 2 = -1) := by
  obtain ⟨v,e,hv,d⟩ := planar_global (z := planarSeed 1 0) zero_le_one 1
    one_pos (by change (0:ℝ) < 1+1; norm_num) rfl (show -(0:ℝ) = 0 by simp)
  let ψ : Spinor := fun y => planarColumn (v (y 1))
  let a : Pot := fun y => planarPotential 1 (v (y 1))
  let D := densityMatrix ∘ ψ
  have eq : DiracMatrixA 1 1 1 a ψ := planar_dirac one_ne_zero d
  obtain ⟨hs,_,hj,_⟩ := planar_response e hv d
  change scalarDensity (ψ 0) = 1 at hs
  change waveCurrent (ψ 0) = ![1,0,0,0] at hj
  obtain ⟨w,u,f⟩ := dirac_column_iff.mp eq 0
  have w₂ : w 2 = 0 := by
    have r := planar_line (x := 0) (planar_column_deriv (d 0)) 2
    rw [show basis 2 1 = 0 by simp [basis],zero_smul] at r
    exact (u 2).unique r
  have p : projectedPotential (D 0) (densityJet D 0) 2 = 1 / 2 := by
    have h := projectedPotential_column _ _ _ _ (hs.trans_ne one_ne_zero)
      (densityOperator_action (a := a) (q := 1) u f)
    change projectedPotential (densityMatrix (ψ 0)) _ 2 = _
    rw [h,density_direction,hj,hs]
    norm_num [w₂,a,planarPotential,e,planarSeed]
  have z : densityJet D 0 2 = 0 := by
    rw [densityJet_value (u 2),w₂]
    ext i j
    simp [Matrix.vecMulVec]
  have r := (planar_reading one_ne_zero e hv d).2.2.1
  refine ⟨ψ,a,eq,planar_maxwell one_ne_zero d,?_,?_,p,?_,r⟩
  · simp [density_current,hj]
  · simp [density_direction,hs,hj]
  · change chartPotential D 0 0 2 = _
    simp only [chartPotential,z,zero_mul,Matrix.zero_apply,Complex.zero_im,zero_div,
      mul_zero,add_zero,p]

end Zitter.SelfField
