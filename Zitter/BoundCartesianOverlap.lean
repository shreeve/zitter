/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertificate

/-!
# Squared overlap of the full four-component wavefunctions
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

/-- The squared modulus of the complex inner product divided by the two
probabilities. Both states must have positive finite probability. -/
def waveFidelity (ψ χ : Position → Column) : ℝ :=
  ‖∫ x, star (ψ x) ⬝ᵥ χ x‖ ^ 2 / (probability ψ * probability χ)

/-- Cartesian inner-product density, real in this common spin sector. -/
def crossWave (P Q U W : ℝ → ℝ) (r : ℝ) :=
  largeWave P r * largeWave U r + lowerWave Q r * lowerWave W r * r ^ 2

theorem column_pair (x : Position) (f h g k : ℝ) :
    star (column x spinUp f h) ⬝ᵥ column x spinUp g k =
      ↑(f * g + h * k * ‖x‖ ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Complex.ext <;>
    simp [column_up, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Complex.mul_re,
      Complex.mul_im, sq] <;> ring

theorem wave_pair (P Q U W : ℝ → ℝ) (x : Position) :
    star (spinor P Q spinUp x) ⬝ᵥ spinor U W spinUp x = ↑(crossWave P Q U W ‖x‖) := by
  rw [spinor, spinor, ← column, ← column, column_pair]
  rfl

theorem cross_scale (P Q U W : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * crossWave P Q U W r = paired P Q U W r := by
  unfold crossWave paired largeWave lowerWave
  field_simp

theorem overlap_3d (P Q U W : ℝ → ℝ) :
    (∫ x : Position, crossWave P Q U W ‖x‖) = 4 * π * overlap P Q U W := by
  rw [volume_radial, overlap]
  exact congrArg (4 * π * ·) (setIntegral_congr_fun measurableSet_Ioi
    (fun r hr => cross_scale P Q U W hr))

theorem waveFidelity_eq (P Q U W : ℝ → ℝ) :
    waveFidelity (spinor P Q spinUp) (spinor U W spinUp) = fidelity P Q U W := by
  unfold waveFidelity
  simp_rw [wave_pair]
  rw [integral_complex_ofReal, overlap_3d, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    (probability_eq P Q).1, (probability_eq U W).1, fidelity]
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

variable {m E A : ℝ} {V S P Q U W : ℝ → ℝ}

theorem wave_pair_int (h : Radial m E V P Q) (l : Localized P Q)
    (g : Radial m A S U W) (j : Localized U W) :
    Integrable (fun x : Position => crossWave P Q U W ‖x‖) ∧
    Integrable (fun x => star (spinor P Q spinUp x) ⬝ᵥ spinor U W spinUp x) := by
  have t := volume_int (w := crossWave P Q U W) ((paired_integrable h l g j).congr_fun
    (fun _ hr => (cross_scale P Q U W hr).symm) measurableSet_Ioi)
  simp_rw [wave_pair]
  exact ⟨t, t.ofReal⟩

theorem cross_bound (P Q U W : ℝ → ℝ) (r : ℝ) :
    crossWave P Q U W r ^ 2 ≤ radialNorm P Q r * radialNorm U W r := by
  unfold crossWave radialNorm
  linarith only [sq_nonneg ((largeWave P r * lowerWave W r - lowerWave Q r * largeWave U r) * r)]

end Zitter.BoundElectron
