/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.StrictSlab

/-!
# A strict kinetic variance bound for charged waves

The Cauchy–Schwarz remainder is the integrated squared norm of
a departure from two constant kinetic rates. By Gauss's law it
cannot vanish on a positive-duration interval.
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
variable {c d : ℝ}

variable {s E : ℝ}

private theorem rate_cost {χ : Spinor} (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P)
    (hc : Continuous χ) (hi : Integrable (fun z => waveCurrent (profile χ z) 0) (slab P))
    (form : ∀ x, χ x = spatialAction q a ψ x + (-c) •
      (ψ x + (-s) • β₀.mulVec (ψ x))) :
    0 < ∫ z, waveCurrent (profile χ z) 0 ∂slab P := by
  refine (integral_nonneg (fun _ => density_nonneg _)).lt_of_ne ?_
  intro e
  apply no_fixed_rates eq src ha hψ hq (charge (P/2)) c (m - c*s)
  intro x
  filter_upwards [slab_local_zero hc hi e.symm (t := P/2) ⟨by positivity, by linarith⟩ x]
    with y hy
  rw [form, spatialAction_time eq (hψ.differentiable (by decide))] at hy
  linear_combination (norm := module) hy

/-- The real least-squares residual is positive at every constant
coefficient r, even the minimizing one. No stress decay required. -/
theorem kinetic_residual (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (sc : (∫ z, scalarDensity (profile ψ z) ∂slab P) / P = s) (r : ℝ) :
    0 < ((∫ z, actionDensity q a ψ z ∂slab P) / P) -
      2*r*((∫ z, columnPair (profile ψ z)
      (profile (spatialAction q a ψ) z) ∂slab P) / P) + r^2 * (1 - s^2) := by
  let χ (x) := spatialAction q a ψ x + (-r) • (ψ x + (-s) • β₀.mulVec (ψ x))
  have cb : Continuous (fun x => β₀.mulVec (ψ x)) := by
    refine Continuous.comp (g := β₀.mulVec) ?_ hψ.continuous
    unfold Matrix.mulVec dotProduct
    fun_prop
  have hc : Continuous χ := (action_continuous ha.continuous hψ q).add
    ((continuous_const (y := -r)).smul
      (hψ.continuous.add ((continuous_const (y := -s)).smul cb)))
  obtain ⟨hu, n⟩ := slab_charge hψ.continuous charge hp
  obtain ⟨hj, hj'⟩ := displacement_cancel ha.continuous hψ charge hp hv
  have hi := (kinetic_variance ha.continuous hψ charge hp hv sc).1
  obtain ⟨j, e⟩ := column_residual hu hv (scalar_integrable hψ.continuous charge hp)
    hi hj n (((div_eq_iff hp.ne').mp sc).trans (mul_comm s P)) hj' r
  have p := rate_cost (χ := χ) (c := r) (s := s) eq src ha hψ hq charge hp hc j (fun _ => rfl)
  change (∫ z, waveCurrent (profile χ z) 0 ∂slab P) = _ at e
  rw [e] at p
  unfold actionDensity
  field_simp
  linarith only [p]

private theorem strict_square {A K z : ℝ} (hz : 0 < z)
    (pos : ∀ r : ℝ, 0 < A - 2 * r * K + r ^ 2 * z) :
    K^2 < z*A := by
  have h := pos (K/z)
  field_simp at h
  linarith only [h]

/-- Strict even without a return. The only field equation beyond
Dirac used for strictness is Gauss's law. -/
theorem kinetic_variance_strict (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (sc : (∫ z, scalarDensity (profile ψ z) ∂slab P) / P = s) :
    ((∫ z, columnPair (profile ψ z)
      (profile (spatialAction q a ψ) z) ∂slab P) / P)^2 <
    (1 - s^2) * ((∫ z, actionDensity q a ψ z ∂slab P) / P) :=
  strict_square (mean_scalar_strict eq src ha hψ hq charge hp sc)
    (kinetic_residual eq src ha hψ hq charge hp hv sc)

/-- The stress-energy form of the strict bound on any finite slab. -/
theorem field_variance_strict (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j))
    (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (sc : (∫ z, scalarDensity (profile ψ z) ∂slab P) / P = s)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) :
    Integrable (fieldDensity a) (slab P) ∧
      (E - m*s - ((∫ z, fieldDensity a z ∂slab P) / P))^2 <
      (1 - s^2) * ((∫ z, actionDensity q a ψ z ∂slab P) / P) := by
  obtain ⟨he, e⟩ := field_action_balance eq src ha hψ charge hd hp hv sc energy
  rw [e]
  exact ⟨he, kinetic_variance_strict eq src ha hψ hq charge hp hv sc⟩

end Zitter.SelfField
