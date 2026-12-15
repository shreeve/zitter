/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.MagneticVacuum

/-!
# Linear factors for the Hopf modes

Every linear combination of the two sphere coordinates is smooth
on space. Use an affine numerator and the common real denominator
for its spatial derivative. Multiplication by such a factor will
raise the required amplitude by two.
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

/-- General homogeneous linear factor in the two sphere coordinates. -/
def hopfLinear (a b : ℂ) (x : Spacetime) := a * hopfU x + b * hopfV x

theorem hopfLinear_U : hopfLinear 1 0 = hopfU := by funext z; simp [hopfLinear]
theorem hopfLinear_V : hopfLinear 0 1 = hopfV := by funext z; simp [hopfLinear]

theorem hopfLinear_examples : hopfLinear 0 0 = 0 ∧ hopfLinear 1 0 ≠ hopfLinear 0 1 := by
  constructor
  · funext z
    simp [hopfLinear]
  rw [hopfLinear_U, hopfLinear_V]
  intro e
  have h := congrFun e 0
  rw [hopf_coordinate_examples.1, hopf_coordinate_examples.2.1] at h
  exact zero_ne_one h

/-- Affine numerator of the factor after adding its second coefficient. -/
abbrev hopfNumerator (a b : ℂ) (x : Spacetime) : ℂ :=
  2 * (a * (x 1 + Complex.I * x 2) + b * (1 + Complex.I * x 3))

/-- Spatial slopes with the square of the denominator cleared. -/
abbrev hopfSlope (a b : ℂ) (x : Spacetime) (i : Fin 3) : ℂ :=
  (lossDen x : ℂ) * (hopfNumerator a b (basis i.succ) - hopfNumerator a b 0) -
    (2 * x i.succ : ℂ) * hopfNumerator a b x

theorem hopfLinear_numerator (a b : ℂ) (x : Spacetime) :
    (lossDen x : ℂ) * hopfLinear a b x = hopfNumerator a b x - b * lossDen x := by
  have p := lossDen_pos x
  apply Complex.ext <;>
    simp [hopfLinear, hopfU, hopfV, hopfNumerator, Complex.mul_re, Complex.mul_im] <;>
    field_simp <;> ring

theorem hopfLinear_formula (a b : ℂ) (x : Spacetime) :
    hopfLinear a b x = hopfNumerator a b x / (lossDen x : ℂ) - b := by
  have p := Complex.ofReal_ne_zero.mpr (lossDen_pos x).ne'
  apply mul_left_cancel₀ p
  rw [hopfLinear_numerator, mul_sub, mul_div_cancel₀ _ p, mul_comm _ b]

@[local fun_prop] private theorem complex_embed_smooth : ContDiff ℝ 2 ((↑) : ℝ → ℂ) :=
  Complex.ofRealCLM.contDiff

theorem hopfLinear_smooth (a b : ℂ) : ContDiff ℝ 2 (hopfLinear a b) := by
  rw [funext (hopfLinear_formula a b)]
  have h : ContDiff ℝ 2 (hopfNumerator a b) := by unfold hopfNumerator; fun_prop
  simp only [div_eq_mul_inv, ← Complex.ofReal_inv]
  exact (h.mul (complex_embed_smooth.comp (lossDen_smooth.inv
    (fun z => (lossDen_pos z).ne')))).sub contDiff_const

theorem hopfLinear_slope (a b : ℂ) (x : Spacetime) (i : Fin 3) :
    (lossDen x : ℂ) ^ 2 * firstD (hopfLinear a b) i.succ x = hopfSlope a b x i := by
  have d (j : Fin 4) := (loss_coordinate_line x i.succ j).ofReal_comp
  have e := (((d 1).add ((d 2).const_mul Complex.I)).const_mul a).add
    ((((d 3).const_mul Complex.I).const_add 1).const_mul b)
  have h : HasDerivAt (fun s : ℝ => hopfNumerator a b (x + s • basis i.succ))
      (hopfNumerator a b (basis i.succ) - hopfNumerator a b 0) 0 := by
    convert e.const_mul 2 using 1
    simp [hopfNumerator]
    ring
  have k := Complex.ofReal_ne_zero.mpr (lossDen_pos x).ne'
  have p : (lossDen (x + (0:ℝ) • basis i.succ) : ℂ) ≠ 0 := by simpa using k
  have w := (h.div (lossDen_line x i).ofReal_comp p).sub_const b
  have l := first_line ((hopfLinear_smooth a b).differentiable (by decide)) x i.succ
  simp only [hopfLinear_formula] at l
  rw [l.unique w]
  simp only [zero_smul, add_zero, hopfSlope]
  push_cast
  field_simp

end Zitter.SelfField
