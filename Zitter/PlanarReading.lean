/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PlanarResponse

/-!
# A nonvacuous simultaneous mass and charge measurement

The entire first-derivative test fails throughout a neighborhood.
At its center the two relevant components of the Maxwell operator
applied to the density potential give q²-m and -m. Both parameters
are free inputs to the examples.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev State := Fin 6 → ℝ
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {m q w : ℝ} {u : ℝ → State}

/-- Evaluation of the density-only Maxwell formula in the full
planar family. No value of the potential or field is an input to
the two observables. The central density and length scale are fixed. -/
theorem planar_reading (hq : q ≠ 0) (e : u 0 = planarSeed m w) (hu : ContDiff ℝ 2 u)
    (d : ∀ y, HasDerivAt u (planarSystem m q (u y)) y) :
    let ψ : Spinor := fun y => planarColumn (u (y 1))
    let D := densityMatrix ∘ ψ
    let J := matrixCurrent (D 0)
    let C := fieldCurrent (massDirection ∘ D) 0
    let K := fieldCurrent (chartPotential D 0) 0
    (∀ᶠ y in 𝓝 (0 : Spacetime), coherenceMass (D y) (densityJet D y) = none) ∧
      J 0 * C 2 - J 2 * C 0 = -1 ∧ K 2 = -m ∧ K 0 - K 2 = q ^ 2 := by
  intro ψ D J C K
  have eq := planar_dirac hq d
  have src := planar_maxwell hq d
  obtain ⟨hψ,ha⟩ := planar_regular hu q
  obtain ⟨hs,hk,hj,_,hc⟩ := planar_response e hu d
  have s := hs.trans_ne one_ne_zero
  have k := hk.trans_ne one_ne_zero
  have data : K = q ^ 2 • J + m • C := density_source_identity eq src hψ ha s k
  have j : J = ![1,0,0,0] := (density_current _).trans hj
  have c : C = ![-1,0,-1,0] := hc
  constructor
  · filter_upwards [scalar_component_patch hψ.continuous s k] with y hy
    have h : scalarDensity (ψ y) ≠ 0 := hy.1
    change coherenceMass (densityMatrix (ψ y)) (densityJet (densityMatrix ∘ ψ) y) = none
    rw [coherenceMass_dirac eq]
    have g : Q (waveCurrent (ψ y)) = scalarDensity (ψ y) ^ 2 := planar_blind _
    simp only [ψ] at h g
    simp [h,g]
  rw [data, j, c]
  simp

/-- For every positive mass and nonzero charge there is a global
C² Maxwell--Dirac sheet with zero central field where this reading
works. The infinite planar extent precludes finite total number. -/
theorem exists_planar_reading (hm : 0 < m) (hq : q ≠ 0) :
    ∃ (ψ : Spinor) (a : Pot), ContDiff ℝ 2 ψ ∧ ContDiff ℝ 2 a ∧
      DiracMatrixA m 1 q a ψ ∧ MaxwellSource q a ψ ∧
      (∀ t : ℝ, ¬ Integrable (fun y : Fin 3 → ℝ => waveCurrent (ψ ![t,y 0,y 1,y 2]) 0)) ∧
      (∀ i j, strength a i j 0 = 0) ∧
      waveCurrent (ψ 0) = ![1,0,0,0] ∧
      (let D := densityMatrix ∘ ψ
       let K := fieldCurrent (chartPotential D 0) 0
       (∀ᶠ y in 𝓝 (0 : Spacetime), coherenceMass (D y) (densityJet D y) = none) ∧
       strength (massDirection ∘ D) 1 2 0 = -1 ∧
       fieldCurrent (massDirection ∘ D) 0 = ![-1,0,-1,0] ∧
       K 2 = -m ∧ K 0 - K 2 = q ^ 2) := by
  obtain ⟨u,e,hu,d⟩ := planar_global (z := planarSeed m 0) hm.le q hm
    (show 0 < m+1 by positivity) rfl (show -(0:ℝ) = 0 by simp)
  obtain ⟨hψ,ha⟩ := planar_regular hu q
  obtain ⟨_,_,hj,hf,hc⟩ := planar_response e hu d
  obtain ⟨b,_,k⟩ := planar_reading hq e hu d
  have p : u 0 4 = 0 := by rw [e]; rfl
  have l : u 0 5 = 0 := by simp [e,planarSeed]
  have x : u 0 0 ≠ 0 := by simp [e,planarSeed]
  exact ⟨_,_,hψ,ha,planar_dirac hq d,planar_maxwell hq d,
    fun _ => planar_not_integrable hu.continuous x,planar_no_field hu p l (d 0),hj,b,hf,hc,k⟩

end Zitter.SelfField
