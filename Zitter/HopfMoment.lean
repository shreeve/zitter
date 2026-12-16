/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LossReadout
import Zitter.MeanFlux

/-!
# The dipole follows from the direction of flow

For the unit Hopf field n = N/(1+r²), the z component of
x × n is exactly 1 − n_z. Mean spatial flow vanishes on a
finite slice with static density. Thus the axial dipole follows
without integrating any particular radial profile.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

private abbrev β₀ := CorrelationCircle.B
variable {c d b : ℝ}
variable {x : Spacetime}
variable {t r : ℝ} {y : Space}
open Real PositiveRing

theorem loss_axis_moment (t : ℝ) (x : Space) :
    x 0 * lossAxis (slice t x) 2 - x 1 * lossAxis (slice t x) 1 =
      lossDen (slice t x) - lossAxis (slice t x) 3 := by
  simp [lossAxis, lossDen, slice]
  ring

/-- A finite wave whose spatial current is a constant signed fraction
b of its density times the unit Hopf direction. At a time of static
density the axial moment is b times the number integral. -/
theorem hopf_dipole (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (ht : ∀ y, firstD (fun z => waveCurrent (ψ z) 0) 0 (slice t y) = 0)
    (flow : ∀ y (i : Fin 3), waveCurrent (ψ (slice t y)) i.succ =
      b * waveCurrent (ψ (slice t y)) 0 * lossAxis (slice t y) i.succ / lossDen (slice t y)) :
    Integrable (dipoleDensity ψ t) ∧ (∫ y, dipoleDensity ψ t y) = b * chargeAt ψ t := by
  have e : dipoleDensity ψ t = fun y =>
      b * waveCurrent (ψ (slice t y)) 0 - waveCurrent (ψ (slice t y)) 3 := by
    funext y
    have h1 := flow y 0
    have h2 := flow y 1
    have h3 := flow y 2
    simp only [Fin.reduceSucc] at h1 h2 h3
    rw [dipoleDensity, h1,h2,h3]
    have pos := lossDen_pos (slice t y)
    field_simp
    linear_combination b * waveCurrent (ψ (slice t y)) 0 * loss_axis_moment t y
  have im := current_component_integrable hψ.continuous hi 2
  rw [e]
  refine ⟨(hi.const_mul b).sub im, ?_⟩
  have v := static_mean_current eq hψ hi ht 2
  simp only [Fin.reduceSucc] at im v
  rw [integral_sub (hi.const_mul b) im, v, sub_zero, integral_const_mul, ← profile_charge]
  rfl

theorem lossClock_flow (m : ℝ) (x : Spacetime) (i : Fin 3) :
    waveCurrent (lossClock m x) i.succ = -cos (2*m*x 0) * waveCurrent (lossClock m x) 0 *
      lossAxis x i.succ / lossDen x := by
  rw [lossClock_current, lossClock_density]
  simp only [div_eq_mul_inv]
  ring

theorem lossClock_speed (m : ℝ) (x : Spacetime) :
    spatialSq (lossClock m x) = (waveCurrent (lossClock m x) 0 * cos (2*m*x 0)) ^ 2 := by
  have e : spatialSq (lossClock m x) =
      ∑ i : Fin 3, waveCurrent (lossClock m x) i.succ ^ 2 := by
    rw [Fin.sum_univ_three]
    rfl
  rw [e]
  simp only [lossClock_flow, div_pow, mul_pow, ← Finset.sum_div, ← Finset.mul_sum,
    lossAxis_length, neg_sq]
  have p := lossDen_pos x
  field_simp

/-- The normalized pair has peak axial moment one before the q/2
factor. This is an actual convergent moment integral. -/
theorem lossClock_dipole (m t : ℝ) :
    Integrable (dipoleDensity (lossClock m) t) ∧
      (∫ y, dipoleDensity (lossClock m) t y) = -cos (2*m*t) := by
  have h := lossClock_dirac one_ne_zero m
  have d : ContDiff ℝ 1 (lossClock m) := (lossClock_smooth m).of_le (by decide)
  have hi : Integrable (fun y => waveCurrent (lossClock m (slice t y)) 0) :=
    Integrable.of_integral_ne_zero
      (((profile_charge (lossClock m) t).trans (lossClock_charge m t)).trans_ne one_ne_zero)
  have w (y : Space) : firstD (fun z => waveCurrent (lossClock m z) 0) 0 (slice t y) = 0 := by
    apply rate_density (q := 1) (a := lossPotential 1) (c := 0) (d := m) d
    rw [lossClock, loss_time, zero_smul, zero_add]
  have v := hopf_dipole (b := -cos (2*m*t)) h d hi w (fun y i => lossClock_flow m (slice t y) i)
  rwa [lossClock_charge, mul_one] at v

end Zitter.SelfField
