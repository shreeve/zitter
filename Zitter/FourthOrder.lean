/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ResponseBound

/-!
# The fourth-order coefficient is strictly negative

The ordinary differential system, endpoint conditions and integrability
suffice for the sign. There is no assumed sign of a response mode, no
trial profile, and no numerical input. Relating the resulting integral
to the moment of a differentiable branch uses the projection and
differentiation hypotheses of the companion paper.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology

namespace RadialResponse

variable {s : ℝ → RadialResponse} {r : ℝ}

private theorem boundary_integral {g φ : ℝ → ℝ}
    (start : Tendsto g (𝓝[>] 0) (𝓝 0)) (zero : g 0 = 0) (last : Tendsto g atTop (𝓝 0))
    (hi : IntegrableOn φ (Ioi 0))
    (hd : ∀ x, 0 < x → ∃ d, HasDerivAt g d x ∧ φ x ≤ d) :
    (∫ x in Ioi (0 : ℝ), φ x) ≤ 0 := by
  have hc : ContinuousOn g (Ici 0) := by
    intro x hx
    rcases hx.out.eq_or_lt with rfl | h
    · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, zero]
      exact start
    · obtain ⟨d, h, _⟩ := hd x h
      exact h.continuousAt.continuousWithinAt
  refine le_of_tendsto_of_tendsto (intervalIntegral_tendsto_integral_Ioi _ hi tendsto_id)
    last ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
  change (∫ y in (0 : ℝ)..x, φ y) ≤ g x
  rw [show g x = g x - g 0 by rw [zero, sub_zero]]
  apply intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g' := deriv g) hx.out.le
    (hc.mono Icc_subset_Ici_self)
  · intro t ht
    obtain ⟨d, h, _⟩ := hd t ht.1
    exact h.differentiableAt.hasDerivAt.hasDerivWithinAt
  · rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hi.mono_set (fun t ht => ht.1)
  · intro t ht
    obtain ⟨d, h, ht'⟩ := hd t ht.1
    rwa [h.deriv]

/-- Normalization on the limiting radial mode, before dividing by
the total number charge. -/
def seedNorm (s : ℝ → RadialResponse) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ 2 * (s r).f ^ 2

/-- The fourth coefficient as an integral of the projected first
response. In the variable τ = ε² this is the quadratic coefficient. -/
def fourth (s : ℝ → RadialResponse) : ℝ :=
  (∫ r in Ioi (0 : ℝ), raw r (s r)) / seedNorm s

theorem seedNorm_pos (ends : SeedEnds s)
    (hi : IntegrableOn (fun r => r ^ 2 * (s r).f ^ 2) (Ioi (0 : ℝ))) :
    0 < seedNorm s := by
  apply (integral_pos_iff_support_of_nonneg (fun r => mul_nonneg (sq_nonneg _)
    (sq_nonneg _)) hi).mpr
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi (0 : ℝ)) ?_)
  · rw [Measure.restrict_apply measurableSet_Ioi, inter_self]
    exact isOpen_Ioi.measure_pos _ nonempty_Ioi
  · intro r hr
    change 0 < r at hr
    change r ^ 2 * (s r).f ^ 2 ≠ 0
    have := ends.pos r hr
    positivity

/-- The radial weak-branch coefficient in bare units is negative.
Hypotheses specify the linearized equations, the positive regular seed,
the Wronskian and flux limits, and two integrable densities. -/
theorem fourth_negative (eq : ∀ r, 0 < r → Follows s r) (ends : SeedEnds s)
    (x₀ : Tendsto (spinW s) (𝓝[>] 0) (𝓝 0)) (y₀ : Tendsto (fieldW s) (𝓝[>] 0) (𝓝 0))
    (xEnd : Tendsto (spinW s) atTop (𝓝 0)) (yEnd : Tendsto (fieldW s) atTop (𝓝 0))
    (start : ∀ t, Tendsto (boundaryTerm t s) (𝓝[>] 0) (𝓝 0))
    (last : ∀ t, Tendsto (boundaryTerm t s) atTop (𝓝 0))
    (hi : IntegrableOn (fun r => r ^ 2 * (s r).f ^ 2) (Ioi (0 : ℝ)))
    (hj : IntegrableOn (fun r => raw r (s r)) (Ioi (0 : ℝ))) :
    fourth s ≤ -1093 / 189000 := by
  have sign := shear_sign eq ends.pos (fun _ => seed_decreases eq ends)
    (fun _ => positive_field eq ends) (fun _ h => (seed_shape eq ends h).1) x₀ y₀ xEnd yEnd
  obtain ⟨t, ht⟩ := local_deficit eq ends (fun x h => (sign x h).1)
  have hp := seedNorm_pos ends hi
  have h := boundary_integral (start t) (by simp [boundaryTerm]) (last t)
    (hj.add (hi.const_mul (1093 / 189000))) ht
  simp only [Pi.add_apply] at h
  rw [integral_add hj (hi.const_mul _), integral_const_mul] at h
  unfold fourth
  apply (div_le_iff₀ hp).mpr
  unfold seedNorm
  linarith

end RadialResponse
end Zitter.SelfField
