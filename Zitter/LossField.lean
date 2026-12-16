/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LossDerivative

/-!
# The prescribed magnetic field of the Loss–Yau mode

Compute F from the potential, including all signs for the (+---)
metric. The electric field vanishes, so Gauss's law fails for
every nonzero charged density. The integrated magnetic energy is
finite and explicit.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

private abbrev β₀ := CorrelationCircle.B
variable {x : Spacetime} {z w : ℂ}
open Real (pi)

private abbrev axisSlope (x : Spacetime) (i : Fin 3) : Spacetime :=
  ![![0, 2*x 3, 2, -(2*x 1)], ![0, -2, 2*x 3, -(2*x 2)], ![0, 2*x 1, 2*x 2, 2*x 3]] i

private theorem axis_line (x : Spacetime) (i : Fin 3) :
    HasDerivAt (fun s : ℝ => lossAxis (x + s • basis i.succ)) (axisSlope x i) 0 := by
  have e := loss_coordinate_line x i.succ
  have a := (((e 1).const_mul 2).mul (e 3)).sub ((e 2).const_mul 2)
  have b := (((e 2).const_mul 2).mul (e 3)).add ((e 1).const_mul 2)
  have c := ((((e 1).pow 2).const_sub 1).sub ((e 2).pow 2)).add ((e 3).pow 2)
  rw [hasDerivAt_pi]
  intro j
  fin_cases j
  · have z : axisSlope x i 0 = 0 := by fin_cases i <;> rfl
    change HasDerivAt (fun _ : ℝ => (0:ℝ)) (axisSlope x i 0) 0
    rw [z]
    exact hasDerivAt_const _ _
  · convert a using 1
    · rfl
    fin_cases i <;> simp [axisSlope, basis]
  · convert b using 1
    · rfl
    fin_cases i <;> simp [axisSlope, basis]
  · convert c using 1
    · rfl
    fin_cases i <;> simp [axisSlope, basis]

private theorem potential_slope (hq : q ≠ 0) (x : Spacetime) (i : Fin 3) :
    firstD (lossPotential q) i.succ x =
      (3 / (q * lossDen x ^ 2)) • axisSlope x i +
      (-(12 * x i.succ) / (q * lossDen x ^ 3)) • lossAxis x := by
  have pos := lossDen_pos x
  have e := ((lossDen_line x i).pow 2).const_mul q
  have h := (hasDerivAt_const (0:ℝ) (3:ℝ)).div e
    (by simp only [zero_smul, add_zero, Pi.pow_apply]; exact mul_ne_zero hq (by positivity))
  have u : HasDerivAt (fun s : ℝ => 3 / (q * lossDen (x + s • basis i.succ) ^ 2))
      (-(12 * x i.succ) / (q * lossDen x ^ 3)) 0 := by
    convert h using 1
    norm_num only [zero_smul, add_zero, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  apply (first_line ((lossPotential_smooth hq).differentiable (by decide)) x i.succ).unique
  have w := u.smul (axis_line x i)
  simp only [zero_smul, add_zero] at w
  exact w

theorem loss_electric (hq : q ≠ 0) (x : Spacetime) (i : Fin 4) :
    strength (lossPotential q) i 0 x = 0 := by
  have h := (lossPotential_smooth hq).differentiable (by decide)
  have e (r : ℝ) : lossPotential q (x + r • basis 0) = lossPotential q x := by
    simp [lossPotential, lossDen, lossAxis, basis]
  have a : firstD (lossPotential q) 0 x = 0 := by
    apply (first_line h x 0).unique
    simp_rw [e]
    exact hasDerivAt_const _ _
  have b : firstD (lossPotential q) i x 0 = 0 := by
    apply (hasDerivAt_pi.mp (first_line h x i) 0).unique
    simp only [lossPotential, lossAxis, Pi.smul_apply, Matrix.cons_val_zero, smul_zero]
    exact hasDerivAt_const _ _
  simp [strength, a, b]

/-- In the orientation B = (−F₂₃,−F₃₁,−F₁₂), q B = 12N/(1+r²)³. -/
theorem loss_magnetic (hq : q ≠ 0) (x : Spacetime) :
    strength (lossPotential q) 2 3 x = -(12 * lossAxis x 1) / (q * lossDen x ^ 3) ∧
    strength (lossPotential q) 3 1 x = -(12 * lossAxis x 2) / (q * lossDen x ^ 3) ∧
    strength (lossPotential q) 1 2 x = -(12 * lossAxis x 3) / (q * lossDen x ^ 3) := by
  have a := potential_slope hq x 0
  have b := potential_slope hq x 1
  have c := potential_slope hq x 2
  simp only [Fin.reduceSucc] at a b c
  have pos := lossDen_pos x
  simp only [strength, a, b, c, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    show η 1 = -1 by rfl, show η 2 = -1 by rfl, show η 3 = -1 by rfl]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> simp [lossDen, lossAxis, axisSlope] <;> ring

/-- The prescribed field has finite energy. -/
theorem loss_radiation (hq : q ≠ 0) (x : Spacetime) :
    radiationStress (lossPotential q) 0 0 x = (72/q^2) * (lossDen x)⁻¹ ^ 4 := by
  obtain ⟨h1,h2,h3⟩ := loss_magnetic hq x
  have h := radiation_energy (lossPotential q) x
  have e := lossAxis_length x
  simp only [Fin.sum_univ_three, Fin.reduceSucc] at e
  rw [h1,h2,h3, loss_electric hq, loss_electric hq, loss_electric hq] at h
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  rw [h]
  have pos := lossDen_pos x
  field_simp
  nlinarith only [e]

theorem loss_energy (hq : q ≠ 0) (t : ℝ) :
    (∫ y, radiationStress (lossPotential q) 0 0 (slice t y)) = 9 * Real.pi ^ 2 / q ^ 2 := by
  simp_rw [loss_radiation hq, lossDen_slice, integral_const_mul, radial_weight_moments.2.2]
  ring

end Zitter.SelfField
