/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SamplingAlias

/-!
# The distance between two records

For unit triples separated by angle 2x the lengths of their sum
and difference are 2 cos x and 2 sin x on the first half turn.
Taking lengths can only decrease the distance between two records.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

open Real
variable {a b c d : ℂ}

open scoped RealInnerProductSpace
private abbrev Triple := EuclideanSpace ℝ (Fin 3)

/-- The three signed speeds as one ordinary Euclidean vector. -/
def speedTriple (ψ : Spinor) (t : ℝ) : Triple :=
  let s := fun y => hopfSpeed (ψ (slice t y)) (slice t y)
  WithLp.toLp 2 ![s 0, s balancePoint, s quadraturePoint]

theorem speedTriple_inner (ψ : Spinor) (t r : ℝ) :
    ⟪speedTriple ψ t, speedTriple ψ r⟫ = threeCorrelation ψ t r := by
  simp [speedTriple, threeCorrelation, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem speedTriple_zero (t : ℝ) : speedTriple 0 t = 0 := by
  ext i
  fin_cases i <;> simp [speedTriple, hopfSpeed, waveCurrent]

theorem speedTriple_unit (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ) (m t : ℝ) :
    ‖speedTriple (hopfMix m a b c d) t‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, speedTriple_inner, unitary_readings_length h]

private theorem half_turn {x : ℝ} (hx : x ∈ Icc 0 (π / 2))
    {p q : Triple} (hp : ‖p‖ ^ 2 = 1) (hq : ‖q‖ ^ 2 = 1)
    (e : ⟪p, q⟫ = cos (2 * x)) :
    ‖p + q‖ = 2 * cos x ∧ ‖p - q‖ = 2 * sin x := by
  have c := cos_nonneg_of_mem_Icc (x := x) ⟨by linarith [hx.1, pi_pos],hx.2⟩
  have s := sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, pi_pos])
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_add_sq_real, hp, hq, e, cos_two_mul]
    ring
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq_real, hp, hq, e, mul_pow, sin_sq_eq_half_sub]
  ring

theorem record_separation {x y : ℝ} (hx : x ∈ Icc 0 (π / 2)) (hy : y ∈ Icc 0 (π / 2))
    {p q u v : Triple} (hp : ‖p‖ ^ 2 = 1) (hq : ‖q‖ ^ 2 = 1)
    (hu : ‖u‖ ^ 2 = 1) (hv : ‖v‖ ^ 2 = 1)
    (e : ⟪p, q⟫ = cos (2 * x)) (f : ⟪u, v⟫ = cos (2 * y)) :
    8 * sin ((x - y) / 2) ^ 2 ≤ ‖p - u‖ ^ 2 + ‖q - v‖ ^ 2 := by
  obtain ⟨a,b⟩ := half_turn hx hp hq e
  obtain ⟨c,d⟩ := half_turn hy hu hv f
  have add := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le (p+q) (u+v)) 2
  have sub := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le (p-q) (u-v)) 2
  rw [sq_abs, a, c, show p+q-(u+v) = p-u+(q-v) by abel] at add
  rw [sq_abs, b, d, show p-q-(u-v) = p-u-(q-v) by abel] at sub
  rw [sin_sq_eq_half_sub, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), cos_sub]
  have k := parallelogram_law_with_norm ℝ (p-u) (q-v)
  linarith [sin_sq_add_cos_sq x, sin_sq_add_cos_sq y]

end Zitter.SelfField
