/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PlanarReading
import Zitter.PlanarSlope

/-!
# The central two-jet of a planar sheet

Every first derivative of the spinor at zero is fixed. All second
derivatives depend only on w-m. In particular, equality of this
one scalar matches even the full complex columns through order two.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev State := Fin 6 → ℝ
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
variable {m q s w : ℝ} {u : ℝ → State} {ψ : Spinor} {x : Spacetime}

private abbrev slots (a b : ℝ) := planarColumn ![a,b,0,0,0,0]

private theorem slots_line {a b : ℝ → ℝ} {p l : ℝ} (h : HasDerivAt a p s)
    (k : HasDerivAt b l s) :
    HasDerivAt (fun y => slots (a y) (b y)) (slots p l) s := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact ((h.add k).div_const 2).ofReal_comp
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact ((h.sub k).div_const 2).ofReal_comp.const_mul Complex.I

/-- Values of all coordinate derivatives through order two, including
mixed space-time derivatives. -/
theorem planar_spinor_jet (e : u 0 = planarSeed m w) (hu : ContDiff ℝ 2 u)
    (d : ∀ y, HasDerivAt u (planarSystem m q (u y)) y) :
    let ψ : Spinor := fun y => planarColumn (u (y 1))
    ψ 0 = ![1,0,0,0] ∧
    (∀ j, firstD ψ j 0 = basis j 1 • planarColumn ![-1,0,0,0,0,0]) ∧
    (∀ i j, secondD ψ i j 0 =
      basis j 1 • basis i 1 • planarColumn ![w-m,w-m,0,0,0,0]) := by
  intro ψ
  let a := fun y => u y 0
  let b := fun y => u y 1
  let P := fun y => slots (deriv a y) (deriv b y)
  have hψ : ContDiff ℝ 2 ψ := (planar_regular hu q).1
  have f (y) : HasDerivAt (planarColumn ∘ u) (P y) y :=
    slots_line (planar_components (d y)).1.differentiableAt.hasDerivAt
      (planar_components (d y)).2.1.differentiableAt.hasDerivAt
  have g (x : Spacetime) (j) : firstD ψ j x = basis j 1 • P (x 1) :=
    (first_line (hψ.differentiable (by decide)) x j).unique (planar_line (f (x 1)) j)
  obtain ⟨p,l,v,r⟩ := planar_amplitude_jet e d
  refine ⟨?_,?_,?_⟩
  · change planarColumn (u 0) = _
    rw [e]
    exact (planar_data_examples m w (q := 1) one_ne_zero).2.2.1
  · intro j
    exact (first_line (hψ.differentiable (by decide)) 0 j).unique
      (planar_line (x := 0) (slots_line p l) j)
  · intro i j
    have t := second_line hψ 0 i j
    simp only [g] at t
    exact t.unique ((planar_line (x := 0) (slots_line v r) i).const_smul (basis j 1))

/-- Second derivatives of the density matrix from the spinor two-jet. -/
theorem densityJet_second (hψ : ContDiff ℝ 2 ψ) (i j : Fin 4) (x : Spacetime) :
    densityJet (fun y => densityJet (densityMatrix ∘ ψ) y j) x i =
      Matrix.vecMulVec (secondD ψ i j x) (star (ψ x)) +
      Matrix.vecMulVec (firstD ψ j x) (star (firstD ψ i x)) +
      (Matrix.vecMulVec (firstD ψ i x) (star (firstD ψ j x)) +
      Matrix.vecMulVec (ψ x) (star (secondD ψ i j x))) := by
  have d := hψ.differentiable (by decide)
  have e (y) := densityJet_value (first_line d y j)
  have a := hasDerivAt_pi.mp (first_line d x i)
  have b := hasDerivAt_pi.mp (second_line hψ x i j)
  ext k l
  have f := (((b k).mul (a l).star).add ((a k).mul (b l).star)).deriv
  simp only [zero_smul,add_zero] at f
  simp only [e]
  exact f

/-- If two spinors and their derivatives through order two agree,
the two full density matrices agree through the same order. -/
theorem density_two_jet {φ : Spinor} (hψ : ContDiff ℝ 2 ψ) (hφ : ContDiff ℝ 2 φ)
    (v : ψ x = φ x) (d : ∀ j, firstD ψ j x = firstD φ j x)
    (e : ∀ i j, secondD ψ i j x = secondD φ i j x) :
    let D := densityMatrix ∘ ψ
    let G := densityMatrix ∘ φ
    D x = G x ∧ densityJet D x = densityJet G x ∧
      ∀ j, densityJet (fun y => densityJet D y j) x = densityJet (fun y => densityJet G y j) x := by
  refine ⟨congrArg densityMatrix v,?_,?_⟩
  · funext j
    rw [densityJet_value (first_line (hψ.differentiable (by decide)) x j),
      densityJet_value (first_line (hφ.differentiable (by decide)) x j),v,d]
  · intro j
    funext i
    rw [densityJet_second hψ,densityJet_second hφ,v,d,d,e]

end Zitter.SelfField
