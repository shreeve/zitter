/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundAtomicWave

/-!
# Angular levels defined solely by the Cartesian eigenvalue and norm conditions
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open CorrelationCircle SelfField
open scoped NNReal

variable {m E e v p q r : ℝ} {P Q V : ℝ → ℝ} {x : Position} {l : ℕ}

variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

/-- Stretched waves with P always the large radial component. -/
def partialWave (l : ℕ) (flip : Bool) (P Q : ℝ → ℝ) : Position → Column :=
  if flip then stretched l true Q (-P) else stretched l false P Q

theorem partial_eigen (l : ℕ) (flip : Bool) :
    Eigen m E V (partialWave l flip P Q) ↔ Channel (-signedMass flip (l+1)) m E V P Q := by
  cases flip
  · exact eigen_negative
  · simpa only [partialWave,ite_true,signedMass,neg_neg] using
      (eigen_positive (l := l) (m := m) (E := E) (V := V) (P := P) (Q := Q))

theorem partial_atomic (l : ℕ) (flip : Bool) :
    AtomicWave (partialWave l flip P Q) ↔ 0 < weight P Q ∧
      0 < ∫ r in Ioi (0 : ℝ), density P Q r / r := by
  cases flip
  · exact stretched_atomic _ _
  rw [partialWave,ite_eq_left rfl,stretched_atomic,weight,weight]
  have t : density Q (-P) = density P Q := by
    funext r
    simp [density, add_comm]
  rw [t]

theorem partial_numbers {flip : Bool} (h : Eigen m E V (partialWave l flip P Q))
    (hx : 0 < ‖x‖) :
    let u := partialWave l flip P Q x
    let D := differential (partialWave l flip P Q) x
    angularK x u D = -signedMass flip (l + 1) • u ∧
    twiceJz x u D = (2 * (l : ℂ) + 1) • u ∧ jRaise x u D = 0 := by
  cases flip <;> simp only [partialWave, Bool.false_eq_true,ite_true,ite_false] at h ⊢ <;>
    exact stretched_numbers h hx

/-- Within this explicit angular subspace, permit any radial functions.
No endpoint asymptotic, derivative, or radial equation is assumed. -/
def angularLevels (l : ℕ) (flip : Bool) (V : ℝ → ℝ) : Set ℝ :=
  {E | -1 < E ∧ ∃ P Q, Eigen 1 E V (partialWave l flip P Q) ∧
    AtomicWave (partialWave l flip P Q)}

theorem angular_reject (l : ℕ) (flip : Bool) (V : ℝ → ℝ) :
    -1 ∉ angularLevels l flip V := fun h => (lt_irrefl _) h.1

/-- Equip the states with the ordinary finite probability and Coulomb
integrals in three dimensions and minimize over the Cartesian equation.
The result is precisely the first radial level. -/
theorem angular_minimum (l : ℕ) (flip : Bool) (hz : 0 < μ.real univ) (hu : μ.real univ < 1) :
    IsLeast (angularLevels l flip (shells μ)) (channelEnergy μ (-signedMass flip (l+1))) := by
  have hk : -signedMass flip (l+1) ≤ -1 ∨ 1 ≤ -signedMass flip (l+1) := by
    cases flip <;> simp [signedMass]
  obtain ⟨j,i,P,Q,h,b,_⟩ := channel_minimum μ hk hz hu
  have a := h.atomic b hz hu (abs_lt.mpr ⟨j.1.1,i.2⟩) (shells_above_point μ)
  refine ⟨⟨j.1.1,P,Q,(partial_eigen _ _).mpr h,(partial_atomic _ _).mpr a⟩,?_⟩
  rintro e ⟨y,A,D,u,d⟩
  have f := (partial_eigen _ _).mp u
  exact j.2 ⟨y,A,D,f,f.from_atomic ((partial_atomic _ _).mp d)⟩

end Zitter.BoundElectron
