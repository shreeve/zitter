/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMinimum

/-!
# Energy and mean charge floors calibrated by two physical radii
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z E C r t A : ℝ} {P Q : ℝ → ℝ}

/-- Dimensionless radius inputs. r is a lower limit on the rms radius and
t an upper limit on the cube root of the third moment. -/
def energyFloor (z C A r t : ℝ) := C * z * (r ^ 2 / 6 - A * t ^ 3 / 12)

def chargeFloor (z C A r t : ℝ) :=
  C * z ^ 2 * (r ^ 3 - 9 / 10 * A * r * t ^ 3) / 12

theorem Radial.both_floors (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (h : Radial m E (shells μ) P Q) (d : Regular P Q) (l : Localized P Q)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hm : 0 < m) (hE : 0 < E)
    (nr : 0 < r) (nc : 0 ≤ C) (na : 0 ≤ A)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (j : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 3) μ)
    (a : μ.real univ * (r / m) ^ 2 ≤ ∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ)
    (c : (∫ R : ℝ≥0, (R : ℝ) ^ 3 ∂μ) ≤ μ.real univ * (t / m) ^ 3)
    (lower : ∀ s, 0 < s → m ^ 3 * C * weight P Q * (s ^ 2 * (1 - m * A * s)) ≤ density P Q s) :
    let z := μ.real univ
    energyFloor z C A r t ≤ E / m - root z ∧
    chargeFloor z C A r t ≤ z * missed z (shells μ) P Q := by
  let z := μ.real univ
  let N := weight P Q
  have n : 0 < N := h.weight_pos d l
  have u := h.radius_energy μ d l hz hu hE i j lower
  have v := averagedLoss_floor μ l (a := r / m) (by positivity) (by positivity : 0 ≤ m * A)
    (by positivity : 0 ≤ m ^ 3 * C * N) lower i j
  dsimp only
  constructor
  · apply le_of_mul_le_mul_right _ (mul_pos hm n)
    have g : z * (r / m) ^ 2 / 6 - m * A * (z * (t / m) ^ 3 / 12) ≤
        (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) / 6 - m * A * ((∫ R : ℝ≥0, (R : ℝ) ^ 3 ∂μ) / 12) := by
      unfold z
      gcongr
    calc
      _ = m ^ 3 * C * N * (z * (r / m) ^ 2 / 6 - m * A * (z * (t / m) ^ 3 / 12)) := by
        unfold z energyFloor
        field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ m ^ 3 * C * N)).trans
        (u.trans_eq (by unfold N; field_simp))
  · have g : (3 / 2 * (r / m) * (z * (r / m) ^ 2) - (r / m) ^ 3 / 2 * z -
        9 / 10 * (m * A) * (r / m) * (z * (t / m) ^ 3)) / 12 ≤
        (3 / 2 * (r / m) * (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) - (r / m) ^ 3 / 2 * z -
        9 / 10 * (m * A) * (r / m) * (∫ R : ℝ≥0, (R : ℝ) ^ 3 ∂μ)) / 12 := by
      unfold z
      gcongr
    rw [missed, ← mul_div_assoc, le_div_iff₀ n]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ m ^ 3 * C * N)).trans v) hz.le)
    unfold chargeFloor z N
    field_simp
    ring

end Zitter.BoundElectron
