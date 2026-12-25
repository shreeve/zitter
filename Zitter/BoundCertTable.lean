/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaResult
import Zitter.BoundCertOneS
import Zitter.BoundCertTwoPHigher
import Zitter.BoundCertThreeDHigher
import Zitter.BoundCertFourFHigher
import Zitter.BoundCertFiveGHigher

/-!
# Certified Debye lengths and directly testable binding decisions
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

variable {σ δ w X : ℝ} {n m l : ℕ}


open Cert

theorem iron_intervals (h : Iron z) :
    scaledLength z (-1) 0 ∈ Ico (0.83574 : ℝ) 0.835743 ∧
    scaledLength z (-1) 1 ∈ Ico (3.195833 : ℝ) 3.195836 ∧
    scaledLength z 1 0 ∈ Ico (4.506577 : ℝ) 4.50658 ∧
    scaledLength z (-2) 0 ∈ Ico (4.535342 : ℝ) 4.535345 ∧
    scaledLength z (-2) 1 ∈ Ico (8.854952 : ℝ) 8.854955 ∧
    scaledLength z (-3) 0 ∈ Ico (10.941473 : ℝ) 10.941476 :=
  ⟨⟨oneSLower_bound h,oneSUpper_bound h⟩,
    ⟨twoSLower_bound h,twoSUpper_bound h⟩,
    ⟨twoPLower_bound h,twoPUpper_bound h⟩,
    ⟨twoPHigherLower_bound h,twoPHigherUpper_bound h⟩,
    ⟨threePHigherLower_bound h,threePHigherUpper_bound h⟩,
    ⟨threeDHigherLower_bound h,threeDHigherUpper_bound h⟩⟩

/-- A nontrivial switch of binding decisions, stated with the
Cartesian Dirac equation and radial node counts. Units are scaled.
The four tests concern 1S, 2S, 2P(1/2), and 2P(3/2), respectively. -/
theorem iron_decisions (h : Iron z) :
    (¬ ∃ e, StateAt 0 false 0 (screenedAtom z 0.835) e) ∧
    (∃ e, StateAt 0 false 1 (screenedAtom z 3.200) e) ∧
    (¬ ∃ e, StateAt 0 true 0 (screenedAtom z 4.505) e) ∧
    (¬ ∃ e, StateAt 1 false 0 (screenedAtom z 4.535) e) := by
  have p : 0 < z := by linarith only [h.1]
  have c := fun {δ : ℝ} (i : 0 < δ) => debye_state p h.box.2 i
  obtain ⟨i,j,m,q,_⟩ := iron_intervals h
  rw [c (by norm_num : (0 : ℝ) < 0.835),c (by norm_num : (0 : ℝ) < 3.200),
    c (by norm_num : (0 : ℝ) < 4.505),c (by norm_num : (0 : ℝ) < 4.535)]
  norm_num [signedMass]
  exact ⟨by linarith only [i.1],by linarith only [j.2],by linarith only [m.1],
    by linarith only [q.1]⟩

end Zitter.BoundElectron.Parity
