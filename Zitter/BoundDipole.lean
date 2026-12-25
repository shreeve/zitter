/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundHyperfine
import Zitter.BoundSource

/-!
# The magnetic dipole observable in full Cartesian coordinates
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open CorrelationCircle SelfField

/-- Electronic part of the z-directed magnetic dipole operator, stripping the
electromagnetic constants and the source moment. F = 1 is a point dipole.
A nonnegative distributed magnetization may have 0 ≤ F ≤ 1. -/
def dipoleDensity (F : ℝ → ℝ) (ψ : Position → Column) (x : Position) : ℝ :=
  F ‖x‖ / ‖x‖ ^ 3 * (star (ψ x) ⬝ᵥ momentZ x (ψ x)).re

def dipole (F : ℝ → ℝ) (ψ : Position → Column) : ℝ :=
  (∫ x, dipoleDensity F ψ x) / probability ψ

/-- The point magnetic probe differs from the uniform probe by the radial
dependence of the vector potential. This is checked on arbitrary columns. -/
theorem dipole_action (m v : ℝ) (F : ℝ → ℝ) (ψ : Position → Column)
    (x : Position) (D : Fin 3 → Column) :
    (star (ψ x) ⬝ᵥ
      (staticHamiltonian m 1 v (uniform (2 * (F ‖x‖ / ‖x‖ ^ 3)) x) (ψ x) D -
        staticHamiltonian m 1 v 0 (ψ x) D)).re = dipoleDensity F ψ x := by
  rw [field_difference, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), dotProduct_smul]
  simp [dipoleDensity, Complex.real_smul, Complex.mul_re, -Complex.ofReal_div]

variable {m E a b : ℝ} {V P Q F : ℝ → ℝ}

def dipoleWeight (P Q F : ℝ → ℝ) (r : ℝ) := F r / r ^ 3 * radialProduct P Q r

theorem dipole_scale (P Q F : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 4 * dipoleWeight P Q F r = F r * (invPower 2 r * flow P Q r) := by
  unfold dipoleWeight radialProduct largeWave lowerWave invPower flow
  field_simp

theorem dipole_entries (P Q F : ℝ → ℝ) (x : Position) :
    dipoleDensity F (spinor P Q spinUp) x =
      entry (dipoleWeight P Q F) 0 0 x + entry (dipoleWeight P Q F) 1 1 x := by
  rw [dipoleDensity, ← axial, axial_up]
  unfold entry dipoleWeight
  ring

/-- Angular reduction for a point or extended magnetic probe, with convergence
of the full three-dimensional matrix element. -/
theorem dipole_reduction (P Q F : ℝ → ℝ)
    (i : IntegrableOn (fun r => F r * (invPower 2 r * flow P Q r)) (Ioi 0)) :
    Integrable (dipoleDensity F (spinor P Q spinUp)) ∧
    dipole F (spinor P Q spinUp) =
      (2 / 3) * (∫ r in Ioi (0 : ℝ), F r * (invPower 2 r * flow P Q r)) / weight P Q := by
  have h : IntegrableOn (fun r => r ^ 4 * dipoleWeight P Q F r) (Ioi 0) :=
    i.congr_fun (fun r hr => (dipole_scale P Q F hr).symm) measurableSet_Ioi
  have j := entry_int h 0 0
  have k := entry_int h 1 1
  have w : (∫ r in Ioi (0 : ℝ), r ^ 4 * dipoleWeight P Q F r) =
      ∫ r in Ioi (0 : ℝ), F r * (invPower 2 r * flow P Q r) :=
    setIntegral_congr_fun measurableSet_Ioi (fun r hr => dipole_scale P Q F hr)
  constructor
  · rw [funext (dipole_entries P Q F)]
    exact j.add k
  · simp_rw [dipole, dipole_entries, integral_add j k, diagonal_average h, w,
      (probability_eq P Q).1]
    rw [div_eq_mul_inv, mul_inv]
    have := Real.pi_pos
    field_simp
    ring

/-- No pointwise positivity is presumed of a component in the dipole reduction.
The sign used for monotone comparison follows separately from the eigenproblem. -/
theorem Radial.point_probe (h : Radial m E V P Q)
    (i : IntegrableOn (fun r => invPower 2 r * density P Q r) (Ioi 0)) :
    Integrable (dipoleDensity (fun _ => 1) (spinor P Q spinUp)) ∧
    dipole (fun _ => 1) (spinor P Q spinUp) = (2 / 3) * contact P Q := by
  have j := h.inverse_flow i
  simpa only [one_mul, contact, invMoment, mul_div_assoc] using
    dipole_reduction P Q (fun _ => 1) (by simpa only [one_mul] using j)

theorem Radial.probe_compare (h : Radial m E V P Q) (d : Regular P Q) (l : Localized P Q)
    (i : IntegrableOn (fun r => invPower 2 r * density P Q r) (Ioi 0))
    (u : ∀ r, 0 < r → 0 ≤ flow P Q r)
    (fm : Measurable F) (hf : ∀ r, 0 < r → 0 ≤ F r ∧ F r ≤ 1) :
    Integrable (dipoleDensity F (spinor P Q spinUp)) ∧
    0 ≤ dipole F (spinor P Q spinUp) ∧
    dipole F (spinor P Q spinUp) ≤ dipole (fun _ => 1) (spinor P Q spinUp) := by
  have j := h.inverse_flow i
  have p (r : ℝ) (hr : 0 < r) : 0 ≤ invPower 2 r * flow P Q r :=
    mul_nonneg (invPower_nonneg 2 hr) (u r hr)
  have e (r : ℝ) (hr : 0 < r) : F r * (invPower 2 r * flow P Q r) ≤ invPower 2 r * flow P Q r :=
    mul_le_of_le_one_left (p r hr) (hf r hr).2
  have n (r : ℝ) (hr : 0 < r) : 0 ≤ F r * (invPower 2 r * flow P Q r) :=
    mul_nonneg (hf r hr).1 (p r hr)
  have w : IntegrableOn (fun r => F r * (invPower 2 r * flow P Q r)) (Ioi 0) := by
    apply Integrable.mono' j (fm.aestronglyMeasurable.mul j.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Pi.mul_apply, Real.norm_of_nonneg (n r hr)]
    exact e r hr
  have t := dipole_reduction P Q F w
  have hw := (h.weight_pos d l).le
  rw [t.2, (h.point_probe i).2, contact, ← mul_div_assoc]
  exact ⟨t.1, div_nonneg (mul_nonneg (by norm_num)
    (setIntegral_nonneg measurableSet_Ioi (fun r hr => n r hr))) hw,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (setIntegral_mono_on w j measurableSet_Ioi (fun r hr => e r hr)) (by norm_num)) hw⟩

end Zitter.BoundElectron
