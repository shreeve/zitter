/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfSection

/-!
# Polynomial growth from the physical unit sphere

All closed lines meet a fixed compact set on the slice. Transport
bounds the scalar there and everywhere off the axis. Division by
ξ^k on the chart costs at most k powers of the complex coordinate.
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

open Asymptotics Bornology

private theorem unit_slice_bound {w : Spacetime} (ht : w 0 = t) (h : lossDen w = 2) :
    w ∈ Metric.closedBall 0 (|t|+1) := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  have a (i : Fin 4) (e : w i ^ 2 ≤ 1) : ‖w i‖ ≤ |t|+1 := by
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (w i), abs_nonneg t, abs_nonneg (w i)]
  intro i
  unfold lossDen at h
  fin_cases i
  · change ‖w 0‖ ≤ _
    rw [ht, Real.norm_eq_abs]
    linarith
  · exact a 1 (by nlinarith [sq_nonneg (w 2), sq_nonneg (w 3)])
  · exact a 2 (by nlinarith [sq_nonneg (w 1), sq_nonneg (w 3)])
  exact a 3 (by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)])

theorem hopfScalar_bounded
    (hq : q ≠ 0) (hg : 0 < g) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (hj : j = 0 ∨ j = 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Spacetime, w 0 = t → hopfU w ≠ 0 → ‖hopfScalar ψ j w‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Spacetime) (|t|+1)).exists_bound_of_continuousOn
    (hopfScalar_smooth hψ j).continuous.continuousOn
  refine ⟨|C|,abs_nonneg _,fun w hw hu => ?_⟩
  obtain ⟨s,hs⟩ := hopfOrbit_unit_sphere hu
  rw [← hopfScalar_norm_orbit hq hg hψ zero hi hj hw hu s]
  exact (hC _ (unit_slice_bound ((hopfOrbit_time w s).trans hw) hs)).trans (le_abs_self _)

theorem hopfSection_norm (ψ : Spinor) (j : Fin 4) (k : ℕ) (t : ℝ) (z : ℂ) :
    ‖hopfSection ψ j k t z‖ =
      ‖hopfScalar ψ j (hopfChart t z)‖ * √(1 + ‖z‖ ^ 2) ^ k := by
  rw [hopfSection, Function.comp_apply, hopfQuotient, norm_div, norm_pow,
    (hopfChart_coordinates t z).1, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (chartWeight_pos _), chartWeight, inv_pow, div_inv_eq_mul]

theorem hopfSection_growth
    (hq : q ≠ 0) (hg : 0 < g) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (hj : j = 0 ∨ j = 2) (k : ℕ) :
    hopfSection ψ j k t =O[cobounded ℂ] (fun z => z ^ k) := by
  obtain ⟨C,hC,b⟩ := hopfScalar_bounded hq hg hψ zero hi hj
  refine isBigO_iff.mpr ⟨C * 2^k, ?_⟩
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with z hz
  have e : √(1 + ‖z‖ ^ 2) ≤ 2 * ‖z‖ := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith⟩
  rw [hopfSection_norm, norm_pow, mul_assoc, ← mul_pow]
  exact mul_le_mul (b _ (hopfChart_time t z) (hopfChart_off_axis _ _))
    (pow_le_pow_left₀ (sqrt_nonneg _) e k) (by positivity) hC

theorem hopfSection_polynomial
    (hq : q ≠ 0) (hg : 0 < g) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (weight : g = 3 + 2 * k) (hj : j = 0 ∨ j = 2) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ k ∧ hopfSection ψ j k t = p.eval :=
  (hopfSection_entire hq hg hψ zero hi weight hj).exists_eq_polynomial_eval_of_isBigO_pow
    (hopfSection_growth hq hg hψ zero hi hj k)

end Zitter.SelfField
