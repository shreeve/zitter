/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PolynomialPolarization

/-!
# A three-point rank test

The Gram determinant of three vectors in complex dimension two
vanishes. At 0, 1 and −1 the polarized kernel gives this determinant
explicitly. For a positive degree its vanishing forces degree one.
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

open Polynomial
variable {p p' : Polynomial ℂ}

private theorem three_point_rank (f h : ℂ → ℂ) :
    let K (z w : ℂ) := star (f z) * f w + star (h z) * h w
    K 0 0 * (K 1 1 * K (-1) (-1) - K 1 (-1) * K (-1) 1) -
      K 0 1 * (K 1 0 * K (-1) (-1) - K 1 (-1) * K (-1) 0) +
      K 0 (-1) * (K 1 0 * K (-1) 1 - K 1 1 * K (-1) 0) = 0 := by
  dsimp only
  ring

/-- At most degree one can have the indicated nonzero radial
kernel for a pair. No leading-degree or genericity assumptions. -/
theorem polynomial_pair_degree {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z : ℂ, star (p.eval z) * p.eval z + star (p'.eval z) * p'.eval z =
      c * (1 + star z * z) ^ k) : k = 0 ∨ k = 1 := by
  by_cases hk : k = 0
  · exact .inl hk
  right
  have e := three_point_rank p.eval p'.eval
  dsimp only at e
  simp only [polynomial_polarization h, star_zero, star_one, star_neg, zero_mul, mul_zero,
    one_mul, mul_one, neg_mul_neg, one_add_one_eq_two, add_zero, add_neg_cancel,
    zero_pow hk, one_pow, sub_zero, zero_sub] at e
  have p : (2:ℂ) ^ k = 2 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hc) (pow_ne_zero k two_ne_zero))
    linear_combination e
  have w : (2:ℝ)^k = (2:ℝ)^1 := by
    apply Complex.ofReal_injective
    push_cast
    rw [p, pow_one]
  exact (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective w

theorem degree_test_examples :
    (∀ z : ℂ, star ((1:Polynomial ℂ).eval z) * (1:Polynomial ℂ).eval z +
      star ((X:Polynomial ℂ).eval z) * (X:Polynomial ℂ).eval z =
        1 * (1 + star z * z) ^ 1) ∧
    ¬∃ p r : Polynomial ℂ, ∀ z : ℂ, star (p.eval z) * p.eval z + star (r.eval z) * r.eval z =
      1 * (1 + star z * z) ^ 2 := by
  refine ⟨by simp, ?_⟩
  rintro ⟨p,r,h⟩
  have w := polynomial_pair_degree one_ne_zero h
  omega

end Zitter.SelfField
