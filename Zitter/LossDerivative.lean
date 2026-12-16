/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LossYau

/-!
# Differentiating the Loss–Yau wave

The spatial derivative splits into an affine derivative and the
logarithmic derivative of the radial factor. In the time direction
the prescribed scalar potential vanishes, leaving opposite rates.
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

theorem loss_coordinate_line (x : Spacetime) (i j : Fin 4) :
    HasDerivAt (fun s : ℝ => (x + s • basis i) j) (basis i j) 0 := by
  have e := (((hasDerivAt_id' (0 : ℝ)).mul_const (basis i j)).const_add (x j))
  rw [one_mul] at e
  exact e

theorem lossDen_line (x : Spacetime) (i : Fin 3) :
    HasDerivAt (fun s : ℝ => lossDen (x + s • basis i.succ)) (2 * x i.succ) 0 := by
  have e := loss_coordinate_line x i.succ
  have h := ((((e 1).pow 2).add ((e 2).pow 2)).add ((e 3).pow 2)).const_add 1
  convert h using 1
  · rfl
  fin_cases i <;> simp [basis]

theorem lossFactor_line (x : Spacetime) (i : Fin 3) :
    HasDerivAt (fun s : ℝ => lossFactor (x + s • basis i.succ))
      (lossFactor x * (-(3 * x i.succ) / lossDen x)) 0 := by
  have h := lossDen_line x i
  have p := lossDen_pos x
  have a : lossDen (x + (0:ℝ) • basis i.succ) ≠ 0 := by simpa using p.ne'
  have nz : lossDen (x + (0:ℝ) • basis i.succ) *
      √(lossDen (x + (0:ℝ) • basis i.succ)) ≠ 0 := by
    simp only [zero_smul, add_zero]
    positivity
  have e := (h.mul (h.sqrt a)).inv nz
  convert e using 1
  · rfl
  simp only [lossFactor, zero_smul, add_zero, Pi.mul_apply]
  field_simp
  ring_nf
  rw [Real.sq_sqrt p.le]
  ring

abbrev lossSeedD (z w : ℂ) (i : Fin 3) : Col :=
  lossSeed z w (basis i.succ) - lossSeed z w 0

private theorem seed_line (z w : ℂ) (x : Spacetime) (i : Fin 3) :
    HasDerivAt (fun s : ℝ => lossSeed z w (x + s • basis i.succ)) (lossSeedD z w i) 0 := by
  have e (j : Fin 4) := (loss_coordinate_line x i.succ j).ofReal_comp
  have u := ((e 3).const_mul Complex.I).const_add 1
  have v := ((e 1).const_mul Complex.I).sub (e 2)
  rw [hasDerivAt_pi]
  intro j
  fin_cases j
  · convert u.const_mul z using 1
    · rfl
    simp [lossSeedD, lossSeed, mul_add]
  · simpa [lossSeedD,lossSeed] using v.const_mul z
  · convert u.const_mul w using 1
    · rfl
    simp [lossSeedD, lossSeed, mul_add]
  · simpa [lossSeedD,lossSeed] using v.const_mul w

theorem lossWave_spatial (m : ℝ) (z w : ℂ) (x : Spacetime) (i : Fin 3) :
    let a := Complex.exp (↑(-m*x 0) * Complex.I) * z
    let b := Complex.exp (↑(m*x 0) * Complex.I) * w
    firstD (lossWave m z w) i.succ x =
      lossFactor x • (lossSeedD a b i + (-(3 * x i.succ) / lossDen x) • lossSeed a b x) := by
  intro a b
  apply (first_line ((lossWave_smooth m z w).differentiable (by decide)) x i.succ).unique
  have e := (lossFactor_line x i).smul (seed_line a b x i)
  simp only [zero_smul, add_zero] at e
  rw [smul_add, smul_smul]
  have h (s : ℝ) : (x + s • basis i.succ) 0 = x 0 := by simp [basis]
  simp only [lossWave, h]
  exact e

private theorem time_entry (m : ℝ) (z v : ℂ) (x : Spacetime) :
    HasDerivAt (fun s : ℝ => lossFactor x •
        (Complex.exp (↑(m * (x + s • basis 0) 0) * Complex.I) * z * v))
      (Complex.I * ↑m * (lossFactor x •
        (Complex.exp (↑(m * x 0) * Complex.I) * z * v))) 0 := by
  have d := (((loss_coordinate_line x 0 0).const_mul m).ofReal_comp.mul_const Complex.I).cexp
  have e := ((d.mul_const z).mul_const v).const_smul (lossFactor x)
  convert e using 1
  simp only [zero_smul, add_zero, show basis 0 0 = 1 by simp [basis], mul_one,
    Complex.real_smul]
  ring

private theorem loss_first_time (m : ℝ) (z w : ℂ) (x : Spacetime) :
    firstD (lossWave m z w) 0 x =
      (-Complex.I) • m • β₀.mulVec (lossWave m z w x) := by
  apply (first_line ((lossWave_smooth m z w).differentiable (by decide)) x 0).unique
  have c (s : ℝ) : lossFactor (x + s • basis 0) = lossFactor x := by
    simp [lossFactor, lossDen, basis]
  have e (s : ℝ) (i : Fin 3) : (x + s • basis 0) i.succ = x i.succ := by simp [basis]
  rw [hasDerivAt_pi]
  intro j
  let u := 1 + Complex.I * x 3
  let v := Complex.I * x 1 - x 2
  have h0 := fun s => e s 0
  have h1 := fun s => e s 1
  have h2 := fun s => e s 2
  simp only [Fin.reduceSucc] at h0 h1 h2
  simp only [lossWave, lossSeed, c, h0, h1, h2]
  fin_cases j
  · convert time_entry (-m) z u x using 1
    · rfl
    simp [β₀, CorrelationCircle.B, standardCoeffs, u, Complex.real_smul, mul_assoc, mul_left_comm,
      mul_comm]
  · convert time_entry (-m) z v x using 1
    · rfl
    simp [β₀, CorrelationCircle.B, standardCoeffs, v, Complex.real_smul, mul_assoc, mul_left_comm,
      mul_comm]
  · convert time_entry m w u x using 1
    · rfl
    simp [β₀, CorrelationCircle.B, standardCoeffs, u, Complex.real_smul, mul_assoc, mul_left_comm,
      mul_comm]
  · convert time_entry m w v x using 1
    · rfl
    simp [β₀, CorrelationCircle.B, standardCoeffs, v, Complex.real_smul, mul_assoc, mul_left_comm,
      mul_comm]

/-- With the prescribed potential the two kinetic rates are ±m. -/
theorem loss_time (m q : ℝ) (z w : ℂ) (x : Spacetime) :
    kineticColumn q (lossPotential q) (lossWave m z w) 0 x =
      m • β₀.mulVec (lossWave m z w x) := by
  have h : lossPotential q x 0 = 0 := by simp [lossPotential, lossAxis]
  rw [kineticColumn, h, mul_zero, zero_smul, sub_zero, loss_first_time, smul_smul,
    mul_neg, Complex.I_mul_I, neg_neg, one_smul]

end Zitter.SelfField
