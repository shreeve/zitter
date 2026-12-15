/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.StationaryReadout
import Zitter.InverseExamples

/-!
# Controls for the finite stationary inverse problem

The field equation is essential. A single prescribed-field
wave meets every stated wave hypothesis but admits every mass.
The purely spatial rigidity lemma also has nonzero rest data,
and an infinite uniform flow explains the role of integrability.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}
variable {t d c : ℝ} {y : Space}

/-- A single nonzero wave, smooth and finite on every slice, with
stationary current and the same complete density record for all
masses. These potentials fail the Maxwell source hypothesis. -/
theorem stationary_prescribed_control (hq : q ≠ 0) (m : ℝ) :
    ∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧
      (∀ z (r : ℝ), waveCurrent (ψ (z + r • basis 0)) = waveCurrent (ψ z)) ∧
      (∀ t, Integrable (fun y => waveCurrent (ψ (slice t y)) 0)) ∧
      (∀ z, waveCurrent (ψ z) 0 ≠ 0) ∧
      (∀ z, coherenceMass (densityMatrix (ψ z)) (densityJet (densityMatrix ∘ ψ) z) = none) ∧
      ∀ n, ∃ b : Pot, ContDiff ℝ 2 b ∧ DiracMatrixA n 1 q b ψ ∧ ¬ MaxwellSource q b ψ := by
  let ψ := lossWave m ((π : ℂ)⁻¹) 0
  obtain ⟨hψ,ch,pos,h⟩ := one_spinor_all_masses hq m
  have w (n) : ∃ b : Pot, ContDiff ℝ 2 b ∧ DiracMatrixA n 1 q b ψ ∧ ¬ MaxwellSource q b ψ :=
    ⟨_,(h n).1,(h n).2.2.1,(mass_offset_external hq m n).2⟩
  refine ⟨ψ,hψ,?_,?_,fun z => (pos z).ne',?_,w⟩
  · intro z r
    funext i
    cases i using Fin.cases with
    | zero => simp [ψ,loss_density,lossDen,basis]
    | succ i => simp [ψ,loss_current]
  · intro t
    have e : (∫ y, waveCurrent (ψ (slice t y)) 0) = 1 := (profile_charge ψ t).trans (ch t)
    exact Integrable.of_integral_ne_zero (e.trans_ne one_ne_zero)
  intro z
  obtain ⟨a,_,e,_⟩ := w 1
  obtain ⟨b,_,f,_⟩ := w 0
  rw [coherenceMass_dirac e]
  split
  · rename_i u
    exact (one_ne_zero (density_jet_unique_mass e f u rfl rfl)).elim
  rfl

/-- The normalized-flow equations have finite nonzero rest data.
These are kinematic data only. They cannot be supplied by a
charged self-consistent wave with silent first-order test. -/
theorem static_gaussian_control :
    let S := spatialGaussian 1
    let f : Space → ℝ := fun _ => 1
    let V : Fin 3 → Space → ℝ := fun _ _ => 0
    (∀ y, 0 < S y) ∧ Integrable (fun y => S y * f y) ∧
      (∀ y, f y ^ 2 = 1 + ∑ i, V i y ^ 2) ∧ (∀ y, spatialLaplacian f y = 0) ∧
      (∀ j y, ∑ k, pd (fun z => pd (V j) k z - pd (V k) j z) k y = 0) ∧
      ∀ y, ∑ i, pd (fun z => S z * V i z) i y = 0 := by
  intro S f V
  refine ⟨spatialGaussian_pos _,?_,?_,fun y => (laplacian_examples y).1,?_,?_⟩
  · simpa only [f,mul_one] using spatialGaussian_integrable one_pos
  all_goals simp [V,f,pd]

/-- Dropping integrability admits a uniform moving solution of
the same kinematic equations, with S = 1 and c = 0. -/
theorem static_uniform_control :
    let f : Space → ℝ := fun _ => 2
    let V : Fin 3 → Space → ℝ := fun _ _ => 1
    (∀ y, f y ^ 2 = 1 + ∑ i, V i y ^ 2) ∧ (∀ y, spatialLaplacian f y = 0) ∧
      (∀ j y, ∑ k, pd (fun z => pd (V j) k z - pd (V k) j z) k y = 0) ∧
      (∀ y, ∑ i, pd (V i) i y = 0) ∧ V 0 0 ≠ 0 ∧ ¬ Integrable f := by
  intro f V
  have h : ¬ Integrable f := by
    rw [show f = fun _ => 2 from rfl,integrable_const_iff]
    rintro (z|z)
    · norm_num at z
    have t := measure_lt_top (volume : Measure Space) univ
    simp [Space,volume_pi] at t
  have k (i) : pd f i = fun _ => 0 := by funext x; simp [pd,f]
  exact ⟨by norm_num [f,V,Fin.sum_univ_three],by simp [spatialLaplacian,k,pd],
    by simp [V,pd],by simp [V,pd],one_ne_zero,h⟩

end Zitter.SelfField
