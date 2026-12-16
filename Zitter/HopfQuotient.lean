/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PauliDirection

/-!
# Dividing a sector by the reference power

Use ξ^k times the basic two-spinor as a reference at strength
3+2k. It has no zero off the third axis. Dividing by its scalar
factor leaves a function which is constant on the closed lines.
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

theorem hopfU_smooth : ContDiff ℝ 2 hopfU := hopfLinear_U ▸ hopfLinear_smooth 1 0

theorem hopfV_smooth : ContDiff ℝ 2 hopfV := hopfLinear_V ▸ hopfLinear_smooth 0 1

theorem hopfRatio_diff (hx : hopfU x ≠ 0) : DifferentiableAt ℝ hopfRatio x := by
  unfold hopfRatio
  simp only [div_eq_mul_inv]
  exact (hopfV_smooth.differentiable (by decide) x).mul
    ((hopfU_smooth.differentiable (by decide) x).inv hx)

/-- The scalar divided by the kth power of the first homogeneous
coordinate. Used off the axis, where the reference never vanishes. -/
def hopfQuotient (ψ : Spinor) (j : Fin 4) (k : ℕ) (x : Spacetime) : ℂ :=
  hopfScalar ψ j x / hopfU x ^ k

theorem hopfQuotient_diff (hψ : ContDiff ℝ 2 ψ) (j : Fin 4) (k : ℕ) (hx : hopfU x ≠ 0) :
    DifferentiableAt ℝ (hopfQuotient ψ j k) x := by
  unfold hopfQuotient
  simp only [div_eq_mul_inv]
  exact ((hopfScalar_smooth hψ j).differentiable (by decide) x).mul
    (((hopfU_smooth.differentiable (by decide) x).pow k).inv (pow_ne_zero k hx))

theorem hopfQuotient_orbit
    (hq : q ≠ 0) (hg : 0 < g) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (weight : g = 3 + 2 * k) (hj : j = 0 ∨ j = 2) (ht : x 0 = t)
    (hx : hopfU x ≠ 0) (s : ℝ) :
    hopfQuotient ψ j k (hopfOrbit x s) = hopfQuotient ψ j k x := by
  have h : hopfTurn s ≠ 0 := Complex.exp_ne_zero _
  rw [hopfQuotient, hopfScalar_weight hq hg hψ zero hi weight hj ht hx,
    (hopfOrbit_coordinates hx s).1, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ h)]
  rfl

theorem hopfScalar_mode (L : List (ℂ × ℂ)) (hj : j = 0 ∨ j = 2) (x : Spacetime) :
    hopfScalar (hopfMode L 0 1 1) j x = hopfProduct L x := by
  have e : hopfScalar (lossWave 0 1 1) j x = 1 := by
    rcases hj with rfl | rfl
    · exact (hopfScalar_loss _ _ _).1
    exact (hopfScalar_loss _ _ _).2
  rw [hopfScalar, spinComponents, hopfMode, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    mul_left_comm]
  change hopfProduct L x * hopfScalar (lossWave 0 1 1) j x = _
  rw [e, mul_one]

theorem hopfQuotient_examples :
    hopfQuotient (hopfMode [(0,1)] 0 1 1) 0 1 = hopfRatio ∧
    hopfQuotient (hopfMode [(1,0)] 0 1 1) 0 1 (basis 1) = 1 ∧
    hopfQuotient (hopfMode [(1,0)] 0 1 1) 0 1 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · funext w
    rw [hopfQuotient, hopfScalar_mode _ (.inl rfl), hopfProduct_cons, hopfProduct_nil, mul_one,
      show hopfLinear (0,1).1 (0,1).2 w = hopfV w by exact congrFun hopfLinear_V _,
      pow_one, hopfRatio]
  · rw [hopfQuotient, hopfScalar_mode _ (.inl rfl), hopfProduct_cons, hopfProduct_nil, mul_one]
    simp [hopfLinear, hopf_coordinate_examples.2.2.1]
  rw [hopfQuotient, hopf_coordinate_examples.1, pow_one, div_zero]

end Zitter.SelfField
