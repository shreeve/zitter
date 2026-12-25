/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundAngularLevels
import Zitter.BoundHydrogenFit
import Zitter.BoundSpinOrbitRange

/-!
# Spin-orbit bounds stated directly for the Cartesian Dirac Hamiltonian
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open CorrelationCircle SelfField
open scoped NNReal

variable {m E e v p q r : ℝ} {P Q V : ℝ → ℝ} {x : Position} {l : ℕ}

variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

/-- At upper orbital momentum l+1, the lowest levels in the two stretched
subspaces are genuine Cartesian eigenvalues. The higher one determines a
sharp bound on the splitting, even if the nuclear charge is unknown. -/
theorem cartesian_spinOrbit (l : ℕ) (hz : 0 < μ.real univ) (hu : μ.real univ < 1) :
    let k := (l : ℝ) + 1
    ∃ e E : ℝ, IsLeast (angularLevels l true (shells μ)) e ∧
      IsLeast (angularLevels (l+1) false (shells μ)) E ∧
      E - e ∈ Ioc 0 (pointGap (μ.real univ) k) ∧
      (E - e = pointGap (μ.real univ) k ↔ μ = singleShell (μ.real univ) 0) ∧
      E - e ≤ pointGap (circularCharge (k+1) E) k := by
  intro k
  have hk : 1 ≤ k := le_add_of_nonneg_left (by positivity)
  have a := angular_minimum l true hz hu
  have b := angular_minimum (l+1) false hz hu
  simp only [signedMass,ite_true,neg_neg] at a
  simp only [signedMass,Bool.false_eq_true,ite_false,Nat.cast_add,Nat.cast_one] at b
  have i := spinOrbit_extremum hk hz hu
  exact ⟨_,_,a,b,i.1,i.2,(spinOrbit_spectral hk hz hu).2.2⟩

/-- No spectral or radial hypothesis. All positive subcritical finite
spherical charges, with arbitrary radii, shells, mixtures and tails. -/
theorem cartesian_2p (hz : 0 < μ.real univ) (hu : μ.real univ < 1) :
    ∃ e E : ℝ, IsLeast (angularLevels 0 true (shells μ)) e ∧
      IsLeast (angularLevels 1 false (shells μ)) E ∧
      0 < e ∧ e < E ∧ E < 1 ∧
      E ^ 2 - e ^ 2 ≤ (1 - e ^ 2) ^ 2 ∧
      (E ^ 2 - e ^ 2 = (1 - e ^ 2) ^ 2 ↔ μ = singleShell (μ.real univ) 0) := by
  have a := angular_minimum 0 true hz hu
  have b := angular_minimum 1 false hz hu
  simp only [signedMass, Bool.false_eq_true, ite_false,ite_true,neg_neg,Nat.cast_one,
    Nat.cast_zero,zero_add,show (1 : ℝ) + 1 = 2 by norm_num] at a b
  have i := (channel_minimum μ (k := 1) (by norm_num) hz hu).2.1
  have j := (channel_minimum μ (k := -2) (by norm_num) hz hu).2.1
  have t := p_doublet hz hu
  exact ⟨_,_,a,b,i.1,t.1,j.2,t.2.2⟩

/-- A two-level rejection of the static model. B is a bound on the
observed 2p(1/2) binding, δ on the measured interval, all in MHz.
Either the model overbinds the lower level or it undershoots the splitting.
M may even be replaced by a reduced-mass scale in the stated range. -/
theorem cartesian_hydrogen {M B δ : ℝ}
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (hm : 123491000000000 ≤ M) (hb : B ≤ 822026501) (hd : 10968.83 ≤ δ)
    (i : IsLeast (angularLevels 0 true (shells μ)) e)
    (j : IsLeast (angularLevels 1 false (shells μ)) E) :
    4499 < M * (1 - e) - B ∨ 24.883 < δ - M * (E - e) := by
  have a := angular_minimum 0 true hz hu
  have b := angular_minimum 1 false hz hu
  simp only [signedMass, Bool.false_eq_true, ite_false,ite_true,neg_neg,Nat.cast_one,
    Nat.cast_zero,zero_add,show (1 : ℝ) + 1 = 2 by norm_num] at a b
  rw [i.unique a,j.unique b]
  simpa only [spinOrbitGap, show (1 : ℝ) + 1 = 2 by norm_num] using
    hydrogen_dilemma hz hu hm hb hd

end Zitter.BoundElectron
