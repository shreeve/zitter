/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCurrent
import Zitter.BoundVolume

/-!
# Three-dimensional norm and magnetic matrix elements
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open CorrelationCircle SelfField

/-- Total probability of a stationary column field before normalization. -/
def probability (ψ : Position → Column) : ℝ := ∫ x, waveCurrent (ψ x) 0

/-- Diagonal moment before multiplying by the charge and dividing by two. -/
def axial (ψ : Position → Column) (x : Position) : ℝ :=
  (star (ψ x) ⬝ᵥ momentZ x (ψ x)).re

/-- Matrix element in the degenerate doublet. -/
def coupling (ψ χ : Position → Column) (x : Position) : ℂ :=
  star (ψ x) ⬝ᵥ momentZ x (χ x)

def radialNorm (P Q : ℝ → ℝ) (r : ℝ) :=
  largeWave P r ^ 2 + lowerWave Q r ^ 2 * r ^ 2

def radialProduct (P Q : ℝ → ℝ) (r : ℝ) := 2 * largeWave P r * lowerWave Q r

variable {m E : ℝ} {V P Q : ℝ → ℝ}

theorem norms_3d (P Q : ℝ → ℝ) (x : Position) :
    waveCurrent (spinor P Q spinUp x) 0 = radialNorm P Q ‖x‖ ∧
    waveCurrent (spinor P Q spinDn x) 0 = radialNorm P Q ‖x‖ := by
  unfold spinor
  rw [← column, ← column, current_up, current_down]
  exact ⟨rfl, rfl⟩

theorem radialNorm_scale (P Q : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * radialNorm P Q r = density P Q r := by
  unfold radialNorm largeWave lowerWave density
  field_simp

theorem radialProduct_scale (P Q : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 4 * radialProduct P Q r = 2 * moment P Q r := by
  unfold radialProduct largeWave lowerWave moment
  field_simp

theorem Localized.probability_int (l : Localized P Q) :
    Integrable (fun x => waveCurrent (spinor P Q spinUp x) 0) ∧
    Integrable (fun x => waveCurrent (spinor P Q spinDn x) 0) := by
  have hw := volume_int (w := radialNorm P Q) (l.norm.congr_fun
    (fun _ hr => (radialNorm_scale P Q hr).symm) measurableSet_Ioi)
  simp_rw [fun x => (norms_3d P Q x).1, fun x => (norms_3d P Q x).2]
  exact ⟨hw, hw⟩

theorem probability_eq (P Q : ℝ → ℝ) :
    probability (spinor P Q spinUp) = 4 * π * weight P Q ∧
    probability (spinor P Q spinDn) = 4 * π * weight P Q := by
  have hw : (∫ x : Position, radialNorm P Q ‖x‖) = 4 * π * weight P Q := by
    rw [volume_radial, weight]
    exact congrArg (4 * π * ·) (setIntegral_congr_fun measurableSet_Ioi
      (fun r hr => radialNorm_scale P Q hr))
  simp_rw [probability, fun x => (norms_3d P Q x).1, fun x => (norms_3d P Q x).2]
  exact ⟨hw, hw⟩

theorem Radial.product_int (h : Radial m E V P Q) (l : Localized P Q) :
    IntegrableOn (fun r => r ^ 4 * radialProduct P Q r) (Ioi 0) :=
  IntegrableOn.congr_fun ((h.moment_int l).integrable.const_mul 2)
    (fun _ hr => (radialProduct_scale P Q hr).symm) measurableSet_Ioi

theorem axial_up (P Q : ℝ → ℝ) (x : Position) :
    axial (spinor P Q spinUp) x =
      entry (radialProduct P Q) 0 0 x + entry (radialProduct P Q) 1 1 x := by
  rw [axial, spinor, ← column, moment_up, add_mul]
  rfl

theorem axial_down (P Q : ℝ → ℝ) (x : Position) :
    axial (spinor P Q spinDn) x = -axial (spinor P Q spinUp) x := by
  rw [axial, spinor, ← column, moment_down, axial, spinor, ← column, moment_up]

theorem Radial.axial_int (h : Radial m E V P Q) (l : Localized P Q) :
    Integrable (axial (spinor P Q spinUp)) ∧ Integrable (axial (spinor P Q spinDn)) := by
  have hu : Integrable (axial (spinor P Q spinUp)) := by
    rw [funext (axial_up P Q)]
    exact (entry_int (h.product_int l) 0 0).add (entry_int (h.product_int l) 1 1)
  rw [funext (axial_down P Q)]
  exact ⟨hu, hu.neg⟩

/-- The angular factor comes from rotating the three Cartesian coordinates.
The two signs and the common normalization are properties of the actual spinors. -/
theorem Radial.axial_integrals (h : Radial m E V P Q) (l : Localized P Q) :
    (∫ x, axial (spinor P Q spinUp) x) =
      4 * π * (4 / 3) * (∫ r in Ioi (0 : ℝ), moment P Q r) ∧
    (∫ x, axial (spinor P Q spinDn) x) =
      -(4 * π * (4 / 3) * (∫ r in Ioi (0 : ℝ), moment P Q r)) := by
  have i := h.product_int l
  have e : (∫ r in Ioi (0 : ℝ), r ^ 4 * radialProduct P Q r) =
      2 * (∫ r in Ioi (0 : ℝ), moment P Q r) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun r hr => radialProduct_scale P Q hr)
  simp_rw [axial_down, axial_up, integral_neg, integral_add (entry_int i 0 0) (entry_int i 1 1),
    diagonal_average i, e]
  constructor <;> ring

theorem coupling_up (P Q : ℝ → ℝ) (x : Position) :
    coupling (spinor P Q spinUp) (spinor P Q spinDn) x =
      -↑(entry (radialProduct P Q) 2 0 x) + Complex.I * ↑(entry (radialProduct P Q) 2 1 x) := by
  rw [coupling, spinor, spinor, ← column, ← column, spin_cross]
  unfold entry radialProduct
  push_cast
  ring

theorem coupling_down (P Q : ℝ → ℝ) (x : Position) :
    coupling (spinor P Q spinDn) (spinor P Q spinUp) x =
      -↑(entry (radialProduct P Q) 2 0 x) - Complex.I * ↑(entry (radialProduct P Q) 2 1 x) := by
  rw [coupling, spinor, spinor, ← column, ← column, spin_cross_rev]
  unfold entry radialProduct
  push_cast
  ring

/-- Zero off-diagonal entries, including their imaginary parts. -/
theorem Radial.no_mixing (h : Radial m E V P Q) (l : Localized P Q) :
    (∫ x, coupling (spinor P Q spinUp) (spinor P Q spinDn) x) = 0 ∧
    (∫ x, coupling (spinor P Q spinDn) (spinor P Q spinUp) x) = 0 := by
  have d := h.product_int l
  have x0 : Integrable (fun x => -((entry (radialProduct P Q) 2 0 x : ℝ) : ℂ)) :=
    (entry_int d 2 0).ofReal.neg
  have x1 : Integrable (fun x => Complex.I * ↑(entry (radialProduct P Q) 2 1 x)) :=
    ((entry_int d 2 1).ofReal (𝕜 := ℂ)).const_mul Complex.I
  simp_rw [coupling_up, coupling_down]
  rw [integral_add x0 x1, integral_sub x0 x1]
  simp [integral_neg, integral_const_mul, integral_complex_ofReal,
    mixed_zero _ (by decide : (2 : Fin 3) ≠ 0), mixed_zero _ (by decide : (2 : Fin 3) ≠ 1)]

end Zitter.BoundElectron
