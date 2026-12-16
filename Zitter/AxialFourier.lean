/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AxialRatio
import Zitter.SineTest

/-!
# One-snapshot mass recovery for a polarized cloud

Only finite total number, nonzero net spin in the tested
direction and stationarity of the axial time component at that
time are required beyond the C¹ minimally coupled equation.
No spatial moments, Maxwell hypotheses or conditions at nodes.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
private abbrev β₀ := CorrelationCircle.B
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}
variable {t d c : ℝ} {y : Space}

theorem axial_integrable (hψ : Continuous ψ)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0)) (j : Fin 4) :
    Integrable (fun y => axialCurrent (ψ (slice t y)) j) := by
  have c := (smooth_axial 1 j).continuous.comp (hψ.comp (smooth_slice t).continuous)
  apply hi.mono' c.aestronglyMeasurable
  filter_upwards with y
  exact axial_le_density _ _

theorem pseudo_integrable (hψ : Continuous ψ)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0)) :
    Integrable (fun y => pseudoDensity (ψ (slice t y))) := by
  have c := (smooth_pseudo 1).continuous.comp (hψ.comp (smooth_slice t).continuous)
  apply hi.mono' c.aestronglyMeasurable
  filter_upwards with y
  exact pseudo_le_density _

theorem axial_sine_balance (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (ht : ∀ z, firstD (fun w => axialCurrent (ψ w) 0) 0 (slice t z) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0)) (j : Fin 3) (k : ℝ) :
    2 * m * (∫ y, Real.sin (k*y j) * pseudoDensity (ψ (slice t y))) +
      k * (∫ y, Real.cos (k*y j) * axialCurrent (ψ (slice t y)) j.succ) = 0 := by
  have h := sine_divergence (F := fun i y => axialCurrent (ψ (slice t y)) i.succ)
    (fun i => (smooth_axial 1 i.succ).comp (hψ.comp (smooth_slice t)))
    (fun i => axial_integrable hψ.continuous hi i.succ)
    ((pseudo_integrable hψ.continuous hi).const_mul (2*m)) (axial_slice eq hψ ht) j k
  simpa only [mul_left_comm (Real.sin _) (2*m), integral_const_mul] using h

/-- For every sufficiently small nonzero wave number, the two
bounded weights give a reading. In particular the mass cannot
vanish. The zero-frequency ratio itself is undefined. -/
theorem polarized_snapshot_mass (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (ht : ∀ z, firstD (fun w => axialCurrent (ψ w) 0) 0 (slice t z) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0)) (j : Fin 3)
    (spin : (∫ y, axialCurrent (ψ (slice t y)) j.succ) ≠ 0) :
    ∀ᶠ k : ℝ in 𝓝[≠] 0,
      let p := ∫ y, Real.sin (k*y j) * pseudoDensity (ψ (slice t y))
      let s := k * (∫ y, Real.cos (k*y j) * axialCurrent (ψ (slice t y)) j.succ)
      m ≠ 0 ∧ p ≠ 0 ∧ axialRatio s p = some m := by
  have c := cosine_integral_continuous (axial_integrable hψ.continuous hi j.succ) j
  have nz : (∫ y, Real.cos (0*y j) * axialCurrent (ψ (slice t y)) j.succ) ≠ 0 := by
    simpa using spin
  filter_upwards [self_mem_nhdsWithin,
    (c.continuousAt.eventually_ne nz).filter_mono nhdsWithin_le_nhds] with k hk hn
  exact axialRatio_forced (axial_sine_balance eq hψ ht hi j k) (mul_ne_zero hk hn)

/-- No nonzero net spin on a silent snapshot. A finite wave under
the slice hypotheses with any net spin has a local P signal. -/
theorem polarized_has_signal (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (ht : ∀ z, firstD (fun w => axialCurrent (ψ w) 0) 0 (slice t z) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0)) (j : Fin 3)
    (spin : (∫ y, axialCurrent (ψ (slice t y)) j.succ) ≠ 0) :
    m ≠ 0 ∧ ∃ y, pseudoDensity (ψ (slice t y)) ≠ 0 := by
  obtain ⟨k, hm, hp, _⟩ := (polarized_snapshot_mass eq hψ ht hi j spin).exists
  refine ⟨hm, ?_⟩
  by_contra! h
  exact hp (by simp [h])

/-- The unweighted pseudoscalar itself integrates to zero at
nonzero mass. A signed weight is needed to use cancellation. -/
theorem pseudo_mean_zero (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (ht : ∀ z, firstD (fun w => axialCurrent (ψ w) 0) 0 (slice t z) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0)) (hm : m ≠ 0) :
    ∫ y, pseudoDensity (ψ (slice t y)) = 0 := by
  have h := spatial_divergence_zero (F := fun i y => axialCurrent (ψ (slice t y)) i.succ)
    (fun i => (smooth_axial 1 i.succ).comp (hψ.comp (smooth_slice t)))
    (fun i => axial_integrable hψ.continuous hi i.succ)
    ((pseudo_integrable hψ.continuous hi).const_mul (2*m)) (axial_slice eq hψ ht)
  rw [integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero hm)

end Zitter.SelfField
