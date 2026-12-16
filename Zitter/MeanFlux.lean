/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ClockSpeed
import Zitter.SineTest

/-!
# A finite divergence-free current has zero spatial integral

Use the bounded multiplier sin(k xᵢ) and let k tend to zero.
There is no first spatial moment assumption. This matters for
the magnetic zero mode, whose density decays only as r⁻⁴.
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

/-- No net spatial flow from a divergence-free integrable vector field. -/
theorem mean_flux_zero {F : Fin 3 → Space → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (F i)) (hi : ∀ i, Integrable (F i))
    (div : ∀ x, ∑ i, pd (F i) i x = 0) (j : Fin 3) :
    ∫ x, F j x = 0 := by
  simpa using divergence_moment (g := fun _ => 0) hf hi (by simp) div j (by simp)

theorem current_component_integrable (hψ : Continuous ψ)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0)) (j : Fin 3) :
    Integrable (fun y => waveCurrent (ψ (slice t y)) j.succ) := by
  have c := (current_continuous j.succ).comp (hψ.comp (smooth_slice t).continuous)
  apply hi.mono' c.aestronglyMeasurable
  filter_upwards with y
  exact (PiLp.norm_apply_le (current3 (ψ (slice t y))) j).trans (causal_current _)

/-- At any fixed time with static density, the spatial current of a
finite Dirac wave integrates to zero in all three directions. -/
theorem static_mean_current (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (ht : ∀ y, firstD (fun z => waveCurrent (ψ z) 0) 0 (slice t y) = 0) (j : Fin 3) :
    ∫ y, waveCurrent (ψ (slice t y)) j.succ = 0 := by
  let F (k : Fin 3) (y : Space) := waveCurrent (ψ (slice t y)) k.succ
  have c (k) : ContDiff ℝ 1 (F k) :=
    (smooth_current k.succ).comp (hψ.comp (smooth_slice t))
  apply mean_flux_zero c (current_component_integrable hψ.continuous hi) _ j
  intro y
  have e := current_divergence eq hψ (slice t y)
  rw [Fin.sum_univ_succ, ht, zero_add] at e
  rw [← e]
  apply Finset.sum_congr rfl
  intro i _
  exact pd_slice (((smooth_current i.succ).comp hψ).differentiable one_ne_zero) t y i

end Zitter.SelfField
