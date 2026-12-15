/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RoundReadings

/-!
# One snapshot distinguishes the two round strengths

At the first strength the signed speed is independent of position.
At the second, a fourth point opposite the center in the Hopf map
gives the negative of the center reading. This works even when
the center and dipole vanish.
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

theorem lossWave_speed {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≠ 0)
    (m s : ℝ) (y : Space) :
    hopfSpeed (lossWave m a b (slice s y)) (slice s y) =
      -2 * (star a * b * Complex.exp (↑(2*m*s) * Complex.I)).re / (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have d := lossDen_pos (slice s y)
  apply hopfSpeed_eq
  · rw [loss_density]
    exact mul_ne_zero h (pow_ne_zero _ (inv_ne_zero d.ne'))
  intro i
  rw [loss_current, loss_density, show slice s y 0 = s from rfl]
  field_simp

private theorem positive_three_uniform
    (eq : DiracMatrixA m 1 q (hopfPotential q 3) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q 3) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (s : ℝ) (y : Space) :
    hopfSpeed (ψ (slice s y)) (slice s y) = hopfSpeed (ψ (slice s 0)) (slice s 0) := by
  have hq := (hopf_amplitude hψ (fun _ => zero _) charge).1
  obtain ⟨a,b,h⟩ := hopf_three_shape hq eq hψ zero charge
  have d : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≠ 0 := by
    intro k
    apply charge
    rw [h, loss_charge, k, zero_mul]
  rw [h, lossWave_speed d, lossWave_speed d]

theorem hopf_three_uniform (hg : |g| = 3)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (s : ℝ) (y : Space) :
    hopfSpeed (ψ (slice s y)) (slice s y) = hopfSpeed (ψ (slice s 0)) (slice s 0) := by
  rcases le_total 0 g with p|p
  · rw [abs_of_nonneg p] at hg
    rw [hg] at eq zero
    exact positive_three_uniform eq hψ zero charge s y
  rw [abs_of_nonpos p] at hg
  obtain ⟨e,z⟩ := hopf_flip_full eq hψ zero
  rw [hg] at e z
  simpa only [hopfSpeed_flip, neg_inj] using positive_three_uniform e (flip_smooth hψ) z
    ((flip_charge ψ t).trans_ne charge) s y

theorem hopfBloch_opposite (s : ℝ) :
    hopfBloch (slice s ![1, 0, 0]) = -hopfBloch (slice s 0) := by
  have a : hopfU (slice s ![1, 0, 0]) = 1 := by
    apply Complex.ext <;> norm_num [hopfU, slice, lossDen]
  have b : hopfV (slice s ![1, 0, 0]) = 0 := by
    apply Complex.ext <;> norm_num [hopfV, slice, lossDen]
  rw [(hopfBloch_probes s).1]
  ext i
  fin_cases i <;> simp [hopfBloch, a, b]

/-- Sum of squared deviations about the mean for four signed speeds,
at 0, P, Q and (1,0,0). This is four times their population variance. -/
def probeScatter (ψ : Spinor) (s : ℝ) : ℝ :=
  let v := fun y => hopfSpeed (ψ (slice s y)) (slice s y)
  let a := v 0
  let b := v balancePoint
  let c := v quadraturePoint
  let d := v ![1, 0, 0]
  let μ := (a+b+c+d)/4
  (a-μ)^2 + (b-μ)^2 + (c-μ)^2 + (d-μ)^2

theorem scatter_uniform {ψ : Spinor} (h : ∀ y, hopfSpeed (ψ (slice t y)) (slice t y) =
    hopfSpeed (ψ (slice t 0)) (slice t 0)) : probeScatter ψ t = 0 := by
  simp only [probeScatter, h]
  ring

theorem scatter_formula {ψ : Spinor} (h : threeCorrelation ψ t t = 1)
    (p : hopfSpeed (ψ (slice t ![1, 0, 0])) (slice t ![1, 0, 0]) =
      -hopfSpeed (ψ (slice t 0)) (slice t 0)) :
    let v := fun y => hopfSpeed (ψ (slice t y)) (slice t y)
    probeScatter ψ t =
      1/2 + 3/2 * v 0 ^ 2 + (v balancePoint - v quadraturePoint) ^ 2 / 4 := by
  simp only [probeScatter, p]
  simp only [threeCorrelation] at h
  linear_combination h/2

end Zitter.SelfField
