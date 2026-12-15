/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfQuotient

/-!
# The quotient satisfies the tangential equation

First compare with the mode (ξ^k,ξ^k) in the same field.
The chart coordinate itself is a quotient at strength five,
so its differential satisfies the identical symbol equations.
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

private abbrev reference (k : ℕ) := hopfMode (List.replicate k (1,0)) 0 1 1

private theorem reference_zero (hq : q ≠ 0) (weight : g = 3 + 2 * k) (x : Spacetime) :
    spatialAction q (hopfPotential q g) (reference k) x = 0 := by
  simpa only [weight, List.length_replicate] using
    hopfMode_zero hq (List.replicate k (1,0)) 0 1 1 x

private theorem reference_top (k : ℕ) (hj : j = 0 ∨ j = 2) (hx : hopfU x ≠ 0) :
    reference k x j ≠ 0 ∧ reference k x (j+1) = spinRatio x * reference k x j := by
  have a : (lossFactor x : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    have := lossDen_pos x
    unfold lossFactor
    positivity
  have p := spin_top_ne x
  have e (r : ℂ) : r * (Complex.I * x 1 - x 2) =
      spinRatio x * (r * (1 + Complex.I * x 3)) := by
    rw [spinRatio]
    field_simp
  have w : reference k x =
      (hopfU x ^ k * (lossFactor x : ℂ)) • lossSeed 1 1 x := by
    simp [reference, hopfMode, hopfProduct_U, lossWave, ← Complex.coe_smul, smul_smul]
  rw [w, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have d := mul_ne_zero (mul_ne_zero (pow_ne_zero k hx) a) p
  have b := e (hopfU x ^ k * (lossFactor x : ℂ))
  rcases hj with rfl | rfl <;> simpa [lossSeed] using And.intro d b

private theorem scalar_entries (hj : j = 0 ∨ j = 2)
    (h : spinComponents ψ x 1 = 0 ∧ spinComponents ψ x 3 = 0) (hx : hopfU x ≠ 0) (k : ℕ) :
    ψ x j = hopfQuotient ψ j k x * reference k x j ∧
    ψ x (j+1) = hopfQuotient ψ j k x * reference k x (j+1) := by
  rw [aligned_loss h, hopfQuotient]
  rcases hj with rfl | rfl <;>
    norm_num [reference, hopfMode, hopfProduct_U, lossWave, lossSeed, Complex.real_smul] <;>
    constructor <;> field_simp

theorem hopfQuotient_symbol
    (hq : q ≠ 0) (hg : 0 < g) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (weight : g = 3 + 2 * k) (hj : j = 0 ∨ j = 2) (ht : x 0 = t) (hx : hopfU x ≠ 0) :
    let f := hopfQuotient ψ j k
    firstD f 3 x + (firstD f 1 x - Complex.I * firstD f 2 x) * spinRatio x = 0 ∧
    firstD f 1 x + Complex.I * firstD f 2 x - firstD f 3 x * spinRatio x = 0 := by
  have p := zero (fun i => x i.succ)
  rw [← ht, slice_space] at p
  have d : DifferentiableAt ℝ (reference k) x :=
    (hopfMode_smooth _ _ _ _).differentiable (by decide) _
  have e := pauli_product_symbol (hψ.differentiable (by decide) _) d
    (hopfQuotient_diff hψ j k hx) hx hj p (reference_zero hq weight x)
    (fun w hw hu => scalar_entries hj (hopf_aligned_at hq hg hψ zero hi (hw.trans ht)) hu k)
  obtain ⟨a,b⟩ := reference_top k hj hx
  rw [b] at e
  constructor <;> apply mul_right_cancel₀ a
  · linear_combination e.1
  linear_combination e.2

theorem hopfRatio_symbol (hx : hopfU x ≠ 0) :
    firstD hopfRatio 3 x + (firstD hopfRatio 1 x - Complex.I * firstD hopfRatio 2 x) *
      spinRatio x = 0 ∧
    firstD hopfRatio 1 x + Complex.I * firstD hopfRatio 2 x -
      firstD hopfRatio 3 x * spinRatio x = 0 := by
  have z (y : Space) : spatialAction 1 (hopfPotential 1 5) (hopfMode [(0,1)] 0 1 1)
      (slice (x 0) y) = 0 := by
    have p := hopfMode_zero (show (1:ℝ) ≠ 0 from one_ne_zero) [(0,1)] 0 1 1 (slice (x 0) y)
    rw [show (3 + 2 * ([(0,1)] : List (ℂ × ℂ)).length : ℝ) = 5 by norm_num] at p
    exact p
  have h := hopfQuotient_symbol one_ne_zero (by norm_num : (0:ℝ) < 5)
    (hopfMode_smooth [(0,1)] 0 1 1) z
    (hopfMode_integrable _ _ _ _ (x 0)) (k := 1) (by norm_num) (.inl rfl) rfl hx
  simpa only [hopfQuotient_examples.1] using h

end Zitter.SelfField
