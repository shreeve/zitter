/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RoundPrecision

/-!
# Arclength on a Hopf field line

The parameter of the closed Hopf orbit has speed R, which
varies along the orbit. Using the inverse integral of R gives
unit speed for all real arclengths. The axis is treated directly.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

open Real
variable {k : ℕ} {j : Fin 4} {u v z : ℂ}

variable {σ γ : ℝ → Spacetime} {s : ℝ}

/-- Spatial unit tangent N/R, included in spacetime with time component zero. -/
def hopfUnit (x : Spacetime) : Spacetime := (lossDen x)⁻¹ • lossAxis x

theorem hopfUnit_zero (x : Spacetime) : hopfUnit x 0 = 0 := by
  simp [hopfUnit, lossAxis]

theorem hopfUnit_length (x : Spacetime) :
    ∑ i : Fin 3, hopfUnit x i.succ ^ 2 = 1 := by
  simp only [hopfUnit, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, lossAxis_length]
  rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (lossDen_pos _).ne')]

theorem hopfUnit_examples :
    hopfUnit 0 = basis 3 ∧ hopfUnit (basis 1) = basis 2 := by
  constructor <;> funext i <;> fin_cases i <;> norm_num [hopfUnit, lossAxis, basis, lossDen,
    Pi.single_apply, Fin.ext_iff]

theorem arclength_inverse {f : ℝ → ℝ} (hc : Continuous f) (h : ∀ s, 1 ≤ f s) :
    ∃ u : ℝ → ℝ, u 0 = 0 ∧ ∀ s, HasDerivAt u (f (u s))⁻¹ s := by
  let F := fun r => ∫ w in (0:ℝ)..r, f w
  have d (r) : HasDerivAt F (f r) r :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurable.stronglyMeasurableAtFilter) hc.continuousAt
  have e : F 0 = 0 := intervalIntegral.integral_same
  have p (r) := lt_of_lt_of_le zero_lt_one (h r)
  have w (r) : HasDerivAt (fun u => F u - u) (f r - 1) r := (d r).sub (hasDerivAt_id' r)
  have mono : Monotone (fun r => F r - r) :=
    monotone_of_deriv_nonneg (fun r => (w r).differentiableAt) (fun r => by
      rw [(w r).deriv]
      exact sub_nonneg.mpr (h r))
  have a : StrictMono F := strictMono_of_deriv_pos (fun r => by rw [(d r).deriv]; exact p r)
  have b : Function.Surjective F := by
    intro y
    have l := mono (neg_nonpos.mpr (abs_nonneg y))
    have r := mono (abs_nonneg y)
    dsimp only at l r
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (neg_le_self (abs_nonneg y))
      (show Continuous F from continuous_iff_continuousAt.mpr
        (fun s => (d s).continuousAt)).continuousOn
      (show y ∈ Icc (F (-|y|)) (F |y|) from
        ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩)
    exact ⟨x,hx⟩
  let L := a.orderIsoOfSurjective F b
  refine ⟨L.symm, L.symm_apply_eq.mpr e.symm, fun s => ?_⟩
  exact HasDerivAt.of_local_left_inverse L.symm.continuous.continuousAt (d _)
    (p _).ne' (Eventually.of_forall L.apply_symm_apply)

theorem hopfArc_off (hx : hopfU x ≠ 0) :
    ∃ u : ℝ → ℝ, u 0 = 0 ∧
      ∀ s, HasDerivAt (hopfOrbit x ∘ u) (hopfUnit (hopfOrbit x (u s))) s := by
  have c : Continuous (hopfOrbit x) :=
    continuous_iff_continuousAt.mpr (fun s => (hopfOrbit_line hx s).continuousAt)
  obtain ⟨u,hu,d⟩ := arclength_inverse (lossDen_smooth.continuous.comp c)
    (fun s => by
      simp only [Function.comp_apply, lossDen]
      exact le_add_of_nonneg_right (by positivity))
  exact ⟨u,hu,fun s => (hopfOrbit_line hx (u s)).scomp s (d s)⟩

end Zitter.SelfField
