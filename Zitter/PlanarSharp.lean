/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PlanarSpinorJet

/-!
# Why third derivatives are needed for the self-field reading

Fix w=m-1. An entire rectangle of charge magnitudes and masses
shares the same complex spinor and density two-jets at the origin.
Its pointwise Maxwell response still separates both parameters.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {m q n p : ℝ}

private theorem independent_data (hm : m ∈ Icc (1 : ℝ) (1 + 1 / 8192))
    (hq : |q| ∈ Icc (1 : ℝ) 2) :
    ∃ (ψ : Spinor) (a : Pot), ContDiff ℝ 2 ψ ∧ ContDiff ℝ 2 a ∧
      DiracMatrixA m 1 q a ψ ∧ MaxwellSource q a ψ ∧
      ψ 0 = ![1,0,0,0] ∧
      (∀ j, firstD ψ j 0 = basis j 1 • planarColumn ![-1,0,0,0,0,0]) ∧
      (∀ i j, secondD ψ i j 0 =
        basis j 1 • basis i 1 • planarColumn ![-1,-1,0,0,0,0]) ∧
      (let D := densityMatrix ∘ ψ
       let K := fieldCurrent (chartPotential D 0) 0
       fieldCurrent (massDirection ∘ D) 0 = ![-1,0,-1,0] ∧
       K 2 = -m ∧ K 0 - K 2 = q ^ 2) := by
  have h : |m-1| ≤ 1 / 8192 := abs_le.mpr ⟨by linarith [hm.1],by linarith [hm.2]⟩
  have z : q ≠ 0 := abs_pos.mp (by linarith [hq.1])
  obtain ⟨u,e,hu,d⟩ := planar_perturbed_global ⟨hm.1,by linarith [hm.2]⟩ hq h
  obtain ⟨hψ,ha⟩ := planar_regular hu q
  obtain ⟨v,f,g⟩ := planar_spinor_jet e hu d
  obtain ⟨_,_,_,_,c⟩ := planar_response e hu d
  obtain ⟨_,_,k⟩ := planar_reading z e hu d
  rw [show m-1-m = -1 by ring] at g
  exact ⟨_,_,hψ,ha,planar_dirac z d,planar_maxwell z d,v,f,g,c,k⟩

/-- Sharp local ambiguity. At fixed nonzero charge one may vary
the mass, at fixed mass the charge magnitude, or both. All sheets
are global C² solutions, with infinite transverse extent. No field
measurement is included in the matching data. -/
theorem planar_two_jet_alias (hm : m ∈ Icc (1 : ℝ) (1 + 1 / 8192))
    (hn : n ∈ Icc (1 : ℝ) (1 + 1 / 8192))
    (hq : |q| ∈ Icc (1 : ℝ) 2) (hp : |p| ∈ Icc (1 : ℝ) 2) :
    ∃ (ψ φ : Spinor) (a b : Pot), ContDiff ℝ 2 ψ ∧ ContDiff ℝ 2 φ ∧
      ContDiff ℝ 2 a ∧ ContDiff ℝ 2 b ∧
      DiracMatrixA m 1 q a ψ ∧ MaxwellSource q a ψ ∧
      DiracMatrixA n 1 p b φ ∧ MaxwellSource p b φ ∧
      ψ 0 = ![1,0,0,0] ∧ ψ 0 = φ 0 ∧
      (∀ j, firstD ψ j 0 = firstD φ j 0) ∧
      (∀ i j, secondD ψ i j 0 = secondD φ i j 0) ∧
      (let D := densityMatrix ∘ ψ
       let G := densityMatrix ∘ φ
       let K := fieldCurrent (chartPotential D 0) 0
       let V := fieldCurrent (chartPotential G 0) 0
       D 0 = G 0 ∧ densityJet D 0 = densityJet G 0 ∧
       (∀ j, densityJet (fun y => densityJet D y j) 0 =
         densityJet (fun y => densityJet G y j) 0) ∧
       fieldCurrent (massDirection ∘ D) 0 = ![-1,0,-1,0] ∧
       fieldCurrent (massDirection ∘ G) 0 = ![-1,0,-1,0] ∧
       K 2 = -m ∧ K 0 - K 2 = q ^ 2 ∧ V 2 = -n ∧ V 0 - V 2 = p ^ 2) := by
  obtain ⟨ψ,a,hψ,ha,e,s,x,d,f,c,k,l⟩ := independent_data hm hq
  obtain ⟨φ,b,hφ,hb,r,t,y,g,h,j,v,z⟩ := independent_data hn hp
  have eq := x.trans y.symm
  have eq₁ (i) := (d i).trans (g i).symm
  have eq₂ (i j) := (f i j).trans (h i j).symm
  obtain ⟨u,b₁,b₂⟩ := density_two_jet hψ hφ eq eq₁ eq₂
  exact ⟨ψ,φ,a,b,hψ,hφ,ha,hb,e,s,r,t,x,eq,eq₁,eq₂,u,b₁,b₂,c,j,k,l,v,z⟩
end Zitter.SelfField
