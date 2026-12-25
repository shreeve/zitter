/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSnStatic

/-!
# What the tin-118 electron reading requires of the charge radius
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {B d c expG refG g₀ η ε : ℝ}

theorem sn_unit {x y : ℝ} (p : 0 < η) (q : η ≤ 1) (l : 0 ≤ y) (h : x < y) :
    η * x < y :=
  (mul_lt_mul_of_pos_left h p).trans_le (mul_le_of_le_one_left l q)

/-- Tin-118 diagnostic with an explicit allowance ε for all other changes.
The premises are one-sided bounds on the experimental reading, fixed
reference theory and reference static shift, and a common positive factor
at most one for changes of the static term. With the larger muonic radius
endpoint, a remaining positive shift exceeding 24.1 parts in a billion
in absolute g units is necessary. No probability law is assumed. -/
theorem tin118_budget (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hB : B ≠ 0)
    (hd : d ∈ Icc 137.035999 137.036001) (hz : μ.real univ = 50 / d)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ) (hc : 386.15 ≤ c)
    (j : (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) ≤ μ.real univ * (4.6342 / c) ^ 2)
    (e : 1.9105620581 ≤ expG) (t : refG ≤ 1.910562008)
    (b : 0.000014489 ≤ g₀) (p : 0 < η) (q : η ≤ 1)
    (h : expG - refG = η * (magneticG μ B 1 - diracG (μ.real univ) - g₀) + ε) :
    0.0000000241 < ε := by
  have a := (sn_static_limits μ hB hd hz i hc).1 j
  have m := sn_unit p q (by norm_num : (0 : ℝ) ≤ 0.000000026)
      (show magneticG μ B 1 - diracG (μ.real univ) - g₀ < 0.000000026 by
        linarith only [a, b])
  linarith only [h, e, t, m]

theorem sn_targets {g : ℝ} (b : 0.000014489 ≤ g₀) (p : 0 < η) (q : η ≤ 1)
    (h : expG - refG = η * (g - g₀)) :
    (1.9105620581 ≤ expG → refG ≤ 1.910562008 → 0.0000145391 ≤ g) ∧
    (1.9105620590 ≤ expG → refG ≤ 1.910561975 → 0.000014573 ≤ g) := by
  constructor
  · intro e t
    by_contra! j
    have y := sn_unit p q (by norm_num : (0 : ℝ) ≤ 0.0000000501)
      (show g - g₀ < 0.0000000501 by linarith only [j, b])
    linarith only [h, e, t, y]
  intro e t
  by_contra! j
  have y := sn_unit p q (by norm_num : (0 : ℝ) ≤ 0.000000084)
    (show g - g₀ < 0.000000084 by linarith only [j, b])
  linarith only [h, e, t, y]

/-- With the fixed-reference subtraction of the experimental analysis,
the rms radius exceeds 4.638 fm throughout the one-sided test and
4.644 fm at the two central g values. This is conditional on the static
reference and common radiative factor. No charge shape or higher moment
is prescribed. Here c denotes the reduced Compton wavelength in fm. -/
theorem tin118_radius (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hB : B ≠ 0)
    (hd : d ∈ Icc 137.035999 137.036001) (hz : μ.real univ = 50 / d)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ) (hc : 386.15 ≤ c)
    (b : 0.000014489 ≤ g₀) (p : 0 < η) (q : η ≤ 1)
    (h : expG - refG = η * (magneticG μ B 1 - diracG (μ.real univ) - g₀)) :
    let M := ∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ
    (1.9105620581 ≤ expG → refG ≤ 1.910562008 → μ.real univ * (4.638 / c) ^ 2 < M) ∧
    (1.9105620590 ≤ expG → refG ≤ 1.910561975 → μ.real univ * (4.644 / c) ^ 2 < M) := by
  obtain ⟨u, v⟩ := (sn_static_limits μ hB hd hz i hc).2
  obtain ⟨r, s⟩ := sn_targets b p q h
  constructor
  · exact fun e t => lt_of_not_ge (fun j => by linarith only [r e t, u j])
  exact fun e t => lt_of_not_ge (fun j => by linarith only [s e t, v j])

end Zitter.BoundElectron
