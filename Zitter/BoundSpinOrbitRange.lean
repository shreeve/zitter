/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundChannelShell

/-!
# The full attainable set of lowest spin-orbit splittings
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {R δ : ℝ}

theorem spinOrbit_shell_small (hk : 1 ≤ k) (hz : 0 < z) (hu : z < 1) (hr : 0 < R) :
    spinOrbitGap (singleShell z R.toNNReal) k < z / R := by
  let μ := singleShell z R.toNNReal
  have j : μ.real univ = z := single_total hz.le _
  obtain ⟨_,a,P,Q,h,l,_⟩ := channel_minimum μ (Or.inr hk) (by rwa [j]) (by rwa [j])
  have i := (channel_minimum μ (k := -(k+1)) (Or.inl (by linarith))
    (by rwa [j]) (by rwa [j])).2.1.2
  have v : shellEnergy 1 z R ≤ channelEnergy μ k :=
    ((shell_fit one_pos hz hu R).least_channel h l (by linarith only [a.1])).1
  change channelEnergy μ (-(k+1)) - channelEnergy μ k < _
  linarith only [i,v,shell_shallow one_pos hz hu hr]

/-- Every number strictly between zero and the Coulomb splitting is
attained already by a single spherical shell of positive radius. -/
theorem spinOrbit_calibration (hk : 1 ≤ k) (hz : 0 < z) (hu : z < 1) :
    (∃ R : ℝ≥0, 0 < R ∧ spinOrbitGap (singleShell z R) k = δ) ↔
      δ ∈ Ioo 0 (pointGap z k) := by
  constructor
  · rintro ⟨R,p,rfl⟩
    exact spinOrbit_shell hk hz hu p
  intro j
  let F := fun r : ℝ => spinOrbitGap (singleShell z r.toNNReal) k
  have c : ContinuousOn F (Ici 0) :=
    (channel_shell_continuous (k := -(k+1)) (Or.inl (by linarith)) hz hu).sub
      (channel_shell_continuous (Or.inr hk) hz hu)
  have e : F 0 = pointGap z k := by
    unfold F
    rw [Real.toNNReal_zero, (spinOrbit_point hk hz hu).1]
  have p := div_pos hz j.1
  have d : F (z / δ) < δ := by
    have a := spinOrbit_shell_small hk hz hu p
    rw [div_div_cancel₀ hz.ne'] at a
    exact a
  obtain ⟨r,u,w⟩ := intermediate_value_Icc' p.le (c.mono Icc_subset_Ici_self)
    (show δ ∈ Icc (F (z / δ)) (F 0) from ⟨d.le,j.2.le.trans_eq e.symm⟩)
  have i : 0 < r := u.1.lt_of_ne (fun a => by rw [← a,e] at w; exact j.2.ne w.symm)
  exact ⟨r.toNNReal, Real.toNNReal_pos.mpr i,w⟩

/-- An exact inverse problem. Given the charge alone, these are exactly
the possible splittings. The upper endpoint even determines the charge law. -/
theorem spinOrbit_range (hk : 1 ≤ k) (hz : 0 < z) (hu : z < 1) :
    (∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧ μ.real univ = z ∧ spinOrbitGap μ k = δ) ↔
      δ ∈ Ioc 0 (pointGap z k) := by
  constructor
  · rintro ⟨μ,inst,rfl,rfl⟩
    exact (spinOrbit_extremum hk hz hu).1
  intro j
  rcases j.2.eq_or_lt with i|i
  · exact ⟨singleShell z 0,inferInstance,single_total hz.le _,(spinOrbit_point hk hz hu).1.trans
      i.symm⟩
  obtain ⟨R,_,a⟩ := (spinOrbit_calibration hk hz hu).mpr ⟨j.1,i⟩
  exact ⟨singleShell z R,inferInstance,single_total hz.le _,a⟩

end Zitter.BoundElectron
