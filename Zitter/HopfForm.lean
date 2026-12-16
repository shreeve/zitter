/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfGrowth

/-!
# Homogeneous forms on the entire time slice

The chart calculation is valid away from ξ = 0. Homogenization
makes each term smooth on the axis, so the formula holds there as
well. The chart recovers every coefficient uniquely.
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

/-- Homogenization to degree k in ξ and η. Only coefficients of
degree at most k are used. All injectivity claims require that
bound on the polynomial. -/
def hopfForm (k : ℕ) (p : Polynomial ℂ) (x : Spacetime) : ℂ :=
  ∑ i ∈ Finset.range (k+1), p.coeff i * hopfU x ^ (k-i) * hopfV x ^ i

theorem hopfForm_smooth (k : ℕ) (p : Polynomial ℂ) : ContDiff ℝ 2 (hopfForm k p) := by
  apply ContDiff.sum
  intro i _
  exact (contDiff_const.mul (hopfU_smooth.pow _)).mul (hopfV_smooth.pow _)

theorem hopfForm_apply (hp : p.natDegree ≤ k) (hx : hopfU x ≠ 0) :
    hopfForm k p x = hopfU x ^ k * p.eval (hopfRatio x) := by
  rw [hopfForm, eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [hopfRatio, div_pow, ← mul_div_assoc, ← mul_div_assoc,
    eq_div_iff (pow_ne_zero _ hx)]
  conv_rhs => rw [← Nat.sub_add_cancel h, pow_add]
  ring

theorem hopfForm_chart (hp : p.natDegree ≤ k) (t : ℝ) (z : ℂ) :
    hopfForm k p (hopfChart t z) = (chartWeight z : ℂ) ^ k * p.eval z := by
  rw [hopfForm_apply hp (hopfChart_off_axis t z), hopfRatio_chart, (hopfChart_coordinates t z).1]

theorem hopfForm_injective (hp : p.natDegree ≤ k) (hq : p'.natDegree ≤ k)
    (h : ∀ w : Spacetime, w 0 = t → hopfForm k p w = hopfForm k p' w) : p = p' := by
  apply Polynomial.funext
  intro z
  have e := h _ (hopfChart_time t z)
  rw [hopfForm_chart hp, hopfForm_chart hq] at e
  exact mul_left_cancel₀ (pow_ne_zero k (Complex.ofReal_ne_zero.mpr (chartWeight_pos z).ne')) e

theorem hopfForm_examples (x : Spacetime) :
    hopfForm 0 1 x = 1 ∧ hopfForm 0 X x = 0 ∧
    hopfForm 1 1 x = hopfU x ∧ hopfForm 1 X x = hopfV x := by
  simp [hopfForm, Finset.sum_range_succ, coeff_one]

theorem hopfScalar_form
    (hq : q ≠ 0) (hg : 0 < g) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (weight : g = 3 + 2 * k) (hj : j = 0 ∨ j = 2) :
    ∃! p : Polynomial ℂ, p.natDegree ≤ k ∧
      ∀ w : Spacetime, w 0 = t → hopfScalar ψ j w = hopfForm k p w := by
  obtain ⟨p,hp,e⟩ := hopfSection_polynomial hq hg hψ zero hi weight hj
  have h (w : Spacetime) (ht : w 0 = t) : hopfScalar ψ j w = hopfForm k p w := by
    apply off_axis_ext (hopfScalar_smooth hψ j).continuous (hopfForm_smooth k p).continuous _ ht
    intro v hv hx
    rw [hopfSection_lift hq hg hψ zero hi weight hj hv hx, hopfForm_apply hp hx, e]
  exact ⟨p, ⟨hp,h⟩, fun a b => hopfForm_injective (t := t) b.1 hp
    (fun w hw => (b.2 w hw).symm.trans (h w hw))⟩

end Zitter.SelfField
