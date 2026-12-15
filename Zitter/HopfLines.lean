/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfArclength

/-!
# Complete unit field lines, including the vertical axis

Both sphere coordinates acquire the same phase along a field
line. At a zero of the first coordinate, the second has unit
norm and supplies the phase on its own.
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

theorem hopfU_zero_iff : hopfU x = 0 ↔ x 1 = 0 ∧ x 2 = 0 := by
  have p := (lossDen_pos x).ne'
  simp [hopfU, Complex.ext_iff, div_eq_zero_iff, p]

theorem hopfUnit_axis (h : hopfU x = 0) : hopfUnit x = basis 3 := by
  obtain ⟨a,b⟩ := hopfU_zero_iff.mp h
  have p : (1 + x 3 ^ 2) ≠ 0 := by positivity
  funext i
  fin_cases i <;> norm_num [hopfUnit, lossAxis, lossDen, a, b, basis, Pi.single_apply,
    Fin.ext_iff, p]

theorem hopfV_axis (h : hopfU x = 0) : ‖hopfV x‖ = 1 := by
  have e := hopf_coordinates x
  rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at e
  nlinarith [norm_nonneg (hopfV x)]

theorem hopfArc_exists (x : Spacetime) :
    ∃ σ : ℝ → Spacetime, σ 0 = x ∧
      (∀ s, HasDerivAt σ (hopfUnit (σ s)) s) ∧
      (∀ s, σ s 0 = x 0) ∧ ∀ s, ∃ u : ℂ, ‖u‖ = 1 ∧
        hopfU (σ s) = u * hopfU x ∧ hopfV (σ s) = u * hopfV x := by
  by_cases hx : hopfU x = 0
  · let w := fun s : ℝ => x + s • basis 3
    have b (s) : hopfU (w s) = 0 := by
      obtain ⟨a,b⟩ := hopfU_zero_iff.mp hx
      simp [hopfU_zero_iff, w, a, b, basis]
    refine ⟨w,by simp [w],fun s => ?_,fun s => by simp [w, basis],fun s => ?_⟩
    · rw [hopfUnit_axis (b s)]
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (basis 3)).const_add x
    have d : hopfV x ≠ 0 := norm_ne_zero_iff.mp ((hopfV_axis hx).trans_ne one_ne_zero)
    refine ⟨hopfV (w s) / hopfV x, ?_, by rw [b,hx,mul_zero], (div_mul_cancel₀ _ d).symm⟩
    rw [norm_div, hopfV_axis hx, hopfV_axis (b s), div_one]
  obtain ⟨u,e,d⟩ := hopfArc_off hx
  refine ⟨_, ?_, d, fun s => rfl, fun s =>
    ⟨hopfTurn (u s),hopfTurn_norm _,hopfOrbit_coordinates hx (u s)⟩⟩
  rw [Function.comp_apply, e, hopfOrbit_initial]

theorem hopfForm_phase {w : Spacetime}
    (a : hopfU w = u * hopfU x) (b : hopfV w = u * hopfV x)
    (k : ℕ) (p : Polynomial ℂ) : hopfForm k p w = u ^ k * hopfForm k p x := by
  rw [hopfForm, hopfForm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have e : k - i + i = k := Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [a, b, mul_pow, mul_pow]
  have d : u ^ (k-i) * u^i = u^k := by rw [← pow_add, e]
  rw [← d]
  ring

end Zitter.SelfField
