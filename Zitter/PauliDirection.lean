/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PauliRatio

/-!
# The one-dimensional kernel of the Pauli symbol

For a two-spinor proportional to (1,a), the free symbol equations
on a complex three-vector have a one-dimensional complex kernel.
This is a pointwise calculation on real tangent vectors.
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

variable {f h : Spacetime → ℂ}

/-- The ratio of lower to upper entry in the aligned two-spinor U.
Its denominator has real part one. -/
def spinRatio (x : Spacetime) : ℂ :=
  (Complex.I * x 1 - x 2) / (1 + Complex.I * x 3)

theorem spin_top_ne (x : Spacetime) : (1 + Complex.I * x 3 : ℂ) ≠ 0 := by
  intro h
  have p := congrArg Complex.re h
  simp at p

theorem spinRatio_examples : spinRatio 0 = 0 ∧ spinRatio (basis 1) = Complex.I := by
  simp [spinRatio, basis]

private theorem spatial_expansion (f : Spacetime → ℂ) (x w : Spacetime) (hw : w 0 = 0) :
    fderiv ℝ f x w =
      w 1 * firstD f 1 x + w 2 * firstD f 2 x + w 3 * firstD f 3 x := by
  have k : w = w 1 • basis 1 + w 2 • basis 2 + w 3 • basis 3 := by
    have p : w = ∑ i, w i • basis i := pi_eq_sum_univ' _
    rwa [Fin.sum_univ_four, hw, zero_smul, zero_add] at p
  conv_lhs => rw [k]
  simp only [firstD, map_add, map_smul, Complex.real_smul]

private theorem kernel_direction {X Y Z b : ℂ}
    (p : Z + (X - Complex.I * Y) * b = 0)
    (q : X + Complex.I * Y - Z * b = 0) :
    let c := (X - Complex.I * Y)/2
    X = c*(1-b^2) ∧ Y = c*(Complex.I*(1+b^2)) ∧ Z = c*(-2*b) := by
  refine ⟨?_,?_,?_⟩
  · linear_combination (q + b*p)/2
  · linear_combination -Complex.I * (q + b*p)/2 + Y * Complex.I_mul_I
  linear_combination p

private theorem directional_factor
    (p : firstD f 3 x + (firstD f 1 x - Complex.I * firstD f 2 x) * spinRatio x = 0)
    (q : firstD f 1 x + Complex.I * firstD f 2 x - firstD f 3 x * spinRatio x = 0)
    (w : Spacetime) (hw : w 0 = 0) :
    fderiv ℝ f x w = (firstD f 1 x - Complex.I * firstD f 2 x)/2 *
      ((w 1:ℂ) * (1 - spinRatio x ^ 2) + w 2 * (Complex.I * (1 + spinRatio x ^ 2)) +
        w 3 * (-2 * spinRatio x)) := by
  obtain ⟨a,b,c⟩ := kernel_direction p q
  rw [spatial_expansion f x w hw]
  linear_combination (w 1:ℂ)*a + (w 2:ℂ)*b + (w 3:ℂ)*c

theorem aligned_differentials
    (p : firstD f 3 x + (firstD f 1 x - Complex.I * firstD f 2 x) * spinRatio x = 0 ∧
      firstD f 1 x + Complex.I * firstD f 2 x - firstD f 3 x * spinRatio x = 0)
    (q : firstD h 3 x + (firstD h 1 x - Complex.I * firstD h 2 x) * spinRatio x = 0 ∧
      firstD h 1 x + Complex.I * firstD h 2 x - firstD h 3 x * spinRatio x = 0)
    {r w : Spacetime} (hr : r 0 = 0) (hw : w 0 = 0) :
    fderiv ℝ f x r * fderiv ℝ h x w = fderiv ℝ f x w * fderiv ℝ h x r := by
  rw [directional_factor p.1 p.2 r hr, directional_factor q.1 q.2 w hw,
    directional_factor p.1 p.2 w hw, directional_factor q.1 q.2 r hr]
  ring

end Zitter.SelfField
