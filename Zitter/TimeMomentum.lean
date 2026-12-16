/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RadiusEnergy

/-!
# The rms kinetic time momentum

The squared norm of the time component includes the scalar potential.
It is the ordinary time derivative norm in temporal gauge. It is
distinct from the fundamental frequency or any beat frequency.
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

/-- On a finite interval, the time and spatial actions are square
integrable together. Here the time component is the input. -/
theorem time_to_action (eq : DiracMatrixA m 1 q a ψ)
    (ha : Continuous a) (hψ : ContDiff ℝ 2 ψ)
    (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P)
    (ht : Integrable (fun z => waveCurrent (profile (kineticColumn q a ψ 0) z) 0) (slab P)) :
    Integrable (actionDensity q a ψ) (slab P) := by
  have c : Continuous (actionDensity q a ψ) :=
    (current_continuous 0).comp (profile_continuous (action_continuous ha hψ q))
  have hc := (slab_charge hψ.continuous charge hp).1
  apply ((ht.const_mul 2).add (hc.const_mul (2*m^2))).mono' c.aestronglyMeasurable
  filter_upwards with z
  let u := profile (kineticColumn q a ψ 0) z
  let v := β₀.mulVec (profile ψ z)
  have e : actionDensity q a ψ z = waveCurrent (u + (-m) • v) 0 := by
    simp only [u, v, actionDensity, profile, spatialAction_time eq (hψ.differentiable (by decide)),
      neg_smul, sub_eq_add_neg]
  rw [Real.norm_of_nonneg (show 0 ≤ actionDensity q a ψ z from density_nonneg _), e,
    density_shift]
  have h := density_nonneg (u + m • v)
  rw [density_shift] at h
  have f : waveCurrent v 0 = waveCurrent (profile ψ z) 0 := beta_density _
  change _ ≤ 2 * waveCurrent u 0 + 2*m^2 * waveCurrent (profile ψ z) 0
  rw [← f]
  linarith only [h]

private theorem shift_integral {f g h : ℝ × Space → ℝ}
    (hp : 0 < P) (hf : Integrable f (slab P)) (hg : Integrable g (slab P))
    (hh : Integrable h (slab P)) (eg : (∫ z, g z ∂slab P) = 0)
    (eh : (∫ z, h z ∂slab P) = P) (m : ℝ) :
    (∫ z, f z + 2*m*g z + m^2*h z ∂slab P) / P =
      m^2 + (∫ z, f z ∂slab P) / P := by
  have hi : Integrable (fun z => f z + 2*m*g z) (slab P) := hf.add (hg.const_mul _)
  rw [integral_add hi (hh.const_mul _), integral_add hf (hg.const_mul _),
    integral_const_mul, integral_const_mul, eg, eh, mul_zero, add_zero, add_div,
    mul_div_cancel_right₀ _ hp.ne', add_comm]

/-- The integrated massive dispersion identity in an arbitrary
time-dependent real potential. The mixed term vanishes by the
displacement divergence. Maxwell's equations are not needed. -/
theorem kinetic_time_square (eq : DiracMatrixA m 1 q a ψ)
    (ha : Continuous a) (hψ : ContDiff ℝ 2 ψ)
    (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P)) :
    Integrable (fun z => waveCurrent (profile (kineticColumn q a ψ 0) z) 0) (slab P) ∧
    ((∫ z, waveCurrent (profile (kineticColumn q a ψ 0) z) 0 ∂slab P) / P) =
      m^2 + ((∫ z, actionDensity q a ψ z ∂slab P) / P) := by
  obtain ⟨hi, vi⟩ := displacement_cancel ha hψ charge hp hv
  obtain ⟨hc, n⟩ := slab_charge hψ.continuous charge hp
  have e : (fun z => waveCurrent (profile (kineticColumn q a ψ 0) z) 0) = fun z =>
      actionDensity q a ψ z +
      2*m * columnPair (β₀.mulVec (profile ψ z)) (profile (spatialAction q a ψ) z) +
      m^2 * waveCurrent (profile ψ z) 0 := by
    funext z
    have p : profile (kineticColumn q a ψ 0) z =
        profile (spatialAction q a ψ) z + m • β₀.mulVec (profile ψ z) := by
      simp only [profile, spatialAction_time eq (hψ.differentiable (by decide)), sub_add_cancel]
    rw [p, density_shift, columnPair_swap, beta_density, actionDensity]
  rw [e]
  refine ⟨(hv.add (hi.const_mul _)).add (hc.const_mul _), ?_⟩
  exact shift_integral hp hv hi hc vi n m

end Zitter.SelfField
