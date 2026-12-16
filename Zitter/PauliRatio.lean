/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ShellDensity

/-!
# Differentiating the quotient of aligned solutions

On a patch of the slice suppose one sector is a scalar times
the same sector of a reference zero mode. Subtract the two
equations. All magnetic and reference derivatives cancel,
leaving the free Pauli symbol applied to the scalar gradient.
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

variable {χ : Spinor} {f : Spacetime → ℂ}

theorem pauli_rows (hj : j = 0 ∨ j = 2) (h : spatialAction q a ψ x = 0) :
    pauliMomentum q a ψ 2 x j + pauliMomentum q a ψ 0 x (j+1) -
      Complex.I * pauliMomentum q a ψ 1 x (j+1) = 0 ∧
    pauliMomentum q a ψ 0 x j + Complex.I * pauliMomentum q a ψ 1 x j -
      pauliMomentum q a ψ 2 x (j+1) = 0 := by
  have e := (spatial_pauli_iff _ _ _ _).mp h
  have p := congrFun e j
  have r := congrFun e (j+1)
  rcases hj with rfl | rfl <;>
    norm_num [pauliMomentum, blockSpin, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] at p r ⊢ <;> constructor
  · linear_combination p
  · linear_combination r
  · linear_combination p
  · linear_combination r

private theorem momentum_product
    (hψ : DifferentiableAt ℝ ψ x) (hχ : DifferentiableAt ℝ χ x)
    (hf : DifferentiableAt ℝ f x) (hx : hopfU x ≠ 0)
    (eq : ∀ w : Spacetime, w 0 = x 0 → hopfU w ≠ 0 → ψ w j = f w * χ w j)
    (q : ℝ) (a : Pot) (i : Fin 3) :
    pauliMomentum q a ψ i x j = f x * pauliMomentum q a χ i x j +
      Complex.I * firstD f i.succ x * χ x j := by
  let y := fun s : ℝ => x + s • basis i.succ
  have yc : Continuous y := continuous_const.add (continuous_id.smul continuous_const)
  have hU : Continuous hopfU := hopfLinear_U ▸ (hopfLinear_smooth 1 0).continuous
  have e : ∀ᶠ s in 𝓝 (0 : ℝ), ψ (y s) j = f (y s) * χ (y s) j := by
    have p : hopfU (y 0) ≠ 0 := by simpa [y] using hx
    filter_upwards [(hU.comp yc).continuousAt.eventually_ne p] with s hs
    exact eq _ (by simp [y, basis]) hs
  have d := (hasDerivAt_pi.mp (hasDerivAt_partial hψ i.succ) j).unique
    (((hasDerivAt_partial hf i.succ).mul
      (hasDerivAt_pi.mp (hasDerivAt_partial hχ i.succ) j)).congr_of_eventuallyEq e)
  simp only [zero_smul, add_zero] at d
  simp only [pauliMomentum, kineticColumn, firstD, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Complex.real_smul, d, eq x rfl hx]
  ring

theorem pauli_product_symbol
    (hψ : DifferentiableAt ℝ ψ x) (hχ : DifferentiableAt ℝ χ x)
    (hf : DifferentiableAt ℝ f x) (hx : hopfU x ≠ 0)
    (hj : j = 0 ∨ j = 2) (p : spatialAction q a ψ x = 0) (r : spatialAction q a χ x = 0)
    (eq : ∀ w : Spacetime, w 0 = x 0 → hopfU w ≠ 0 →
      ψ w j = f w * χ w j ∧ ψ w (j+1) = f w * χ w (j+1)) :
    firstD f 3 x * χ x j + (firstD f 1 x - Complex.I * firstD f 2 x) * χ x (j+1) = 0 ∧
    (firstD f 1 x + Complex.I * firstD f 2 x) * χ x j - firstD f 3 x * χ x (j+1) = 0 := by
  have a₁ := momentum_product hψ hχ hf hx (fun w k b => (eq w k b).1) q a
  have a₂ := momentum_product hψ hχ hf hx (fun w k b => (eq w k b).2) q a
  obtain ⟨p₁,p₂⟩ := pauli_rows hj p
  obtain ⟨q₁,q₂⟩ := pauli_rows hj r
  rw [a₁, a₂, a₂] at p₁
  rw [a₁, a₁, a₂] at p₂
  simp only [Fin.reduceSucc] at p₁ p₂
  constructor <;> apply mul_left_cancel₀ Complex.I_ne_zero
  · linear_combination p₁ - f x * q₁
  linear_combination p₂ - f x * q₂

end Zitter.SelfField
