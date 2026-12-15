/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GaussRigidity
import Zitter.ClockCommutator
import Zitter.DiracContinuity

/-!
# Exclusion of two constant kinetic rates for a charged wave

The time component of kinetic momentum cannot be a constant
linear combination of the identity and β on a neighborhood of
a normalized slice. Only the Dirac equation and Gauss's law on
that slice are used. The statement includes zero mass, a single
common rate, and opposite rates of either magnitude.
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

private theorem pd_multiple {f : Space → ℝ} (hf : ContDiff ℝ 1 f) (r : ℝ) (i : Fin 3)
    (x : Space) : pd (fun y => r * f y) i x = r * pd f i x := by
  have h := (hf.differentiable one_ne_zero x).hasFDerivAt.const_smul r
  unfold pd
  erw [h.fderiv]
  rfl

/-- A local kinetic rate law, in the two β sectors, would force
the electric field times the density to be a displacement flux.
The same commutator makes its divergence zero. -/
theorem rate_projection (eq : DiracMatrixA m 1 q a ψ)
    (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ) {x : Spacetime}
    (p : kineticColumn q a ψ 0 =ᶠ[𝓝 x] fun y => c • ψ y + d • β₀.mulVec (ψ y)) :
    (∀ i : Fin 3, (q * strength a i.succ 0 x) * waveCurrent (ψ x) 0 =
      4*d*c * displacementFlux i (ψ x)) ∧
      2*d * columnPair (β₀.mulVec (ψ x)) (spatialAction q a ψ x) = 0 := by
  have e : spatialAction q a ψ x = c • ψ x + (d - m) • β₀.mulVec (ψ x) := by
    rw [spatialAction_time eq (hψ.differentiable (by decide)) x, p.eq_of_nhds]
    module
  exact commutator_projection e (clock_commutator eq ha hψ p)

/-- The two rates c+d and c−d are fixed in the kinetic time
equation, including the scalar potential. Neither stress decay
nor recurrence, moment, action or finite field energy is required. -/
theorem no_fixed_rates (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    {t : ℝ} (charge : chargeAt ψ t = 1) (c d : ℝ) :
    ¬ ∀ x : Space, kineticColumn q a ψ 0 =ᶠ[𝓝 (slice t x)]
      fun y => c • ψ y + d • β₀.mulVec (ψ y) := by
  intro p
  let ρ (x : Space) := waveCurrent (ψ (slice t x)) 0
  let B (i : Fin 3) (x : Space) := (-q) * strength a i.succ 0 (slice t x)
  let D (i : Fin 3) (x : Space) := displacementFlux i (ψ (slice t x))
  have hw : ContDiff ℝ 1 ψ := hψ.of_le (by decide)
  have hr : ContDiff ℝ 1 ρ := (smooth_current 0).comp (hw.comp (smooth_slice t))
  have hn : (∫ x, ρ x) = 1 := (profile_charge ψ t).trans charge
  have ir := Integrable.of_integral_ne_zero (hn.trans_ne one_ne_zero)
  have hd (i) : ContDiff ℝ 1 (D i) := (displacementFlux_smooth i).comp (hw.comp (smooth_slice t))
  have hs (i : Fin 3) := (smooth_strength ha i.succ 0).comp (smooth_slice t)
  have hb (i) : ContDiff ℝ 1 (B i) := contDiff_const.mul (hs i)
  have div (x : Space) : ∑ i, pd (B i) i x = q^2 * ρ x := by
    have h (i) : pd (B i) i x = -q * pd (fun y => strength a i.succ 0 (slice t y)) i x :=
      pd_multiple (hs i) _ _ _
    rw [Finset.sum_congr rfl (fun i _ => h i), ← Finset.mul_sum, gauss_slice src ha]
    unfold ρ
    ring
  have g (x) := rate_projection eq (ha.of_le (by decide)) hψ (p x)
  have flux (i) : (fun x => ρ x * B i x) = fun x => -(4*d*c) * D i x := by
    funext x
    unfold ρ B D
    linarith only [(g x).1 i]
  have fi (i) : Integrable (fun x => ρ x * B i x) := by
    rw [flux]
    apply Integrable.const_mul
    apply ir.mono' (hd i).continuous.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs]
    unfold ρ D
    linarith only [displacementFlux_bound i (ψ (slice t x)),
      abs_nonneg (displacementFlux i (ψ (slice t x)))]
  apply gauss_rigidity hq hr (fun _ => density_nonneg _) hn hb div fi
  intro x
  simp_rw [flux, fun i => pd_multiple (hd i) (-(4*d*c)) i x]
  rw [← Finset.mul_sum]
  unfold D
  rw [displacement_divergence hw q a t x]
  linarith only [congrArg (fun z => c * z) (g x).2]

end Zitter.SelfField
