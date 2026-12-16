/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Mathlib

/-!
# A separate scale calibration from the charged-lepton pattern

Write u, v and w for positive square roots of electron, muon and tau rest
energies. Koide's empirical relation is the explicit quadratic hypothesis
below. Neither that relation nor any phase choice is a field equation.
The scale comes from the tau and the dimensionless input v/u is measured
separately. The muon mass tabulated in MeV would already use the electron.
-/

noncomputable section
namespace Zitter.Spectroscopy
open Real

variable {u v w r : ℝ}

/-- Koide's coefficient 2/3 leaves only the larger quadratic root for
the heaviest lepton. Equal masses of the two lighter ones are allowed. -/
theorem koide_heaviest (hu : 0 < u) (hv : u ≤ v) (hw : v ≤ w) :
    3 * (u ^ 2 + v ^ 2 + w ^ 2) = 2 * (u + v + w) ^ 2 ↔
      w = 2 * (u + v) + √(3 * (u ^ 2 + 4 * u * v + v ^ 2)) := by
  have h : 0 < v := hu.trans_le hv
  have hs := sq_sqrt (show 0 ≤ 3 * (u ^ 2 + 4 * u * v + v ^ 2) by positivity)
  constructor
  · intro e
    have ht : (w - 2 * (u + v)) ^ 2 = 3 * (u ^ 2 + 4 * u * v + v ^ 2) := by linarith
    have hp : 0 ≤ w - 2 * (u + v) := by
      by_contra! ht'
      have hb := pow_le_pow_left₀ (show 0 ≤ 2 * (u + v) - w by linarith)
        (show 2 * (u + v) - w ≤ 2 * u + v by linarith) 2
      nlinarith [pow_le_pow_left₀ hu.le hv 2, mul_pos hu h]
    rw [← ht, sqrt_sq hp]
    ring
  intro e
  rw [e]
  linarith

/-- One measured square-root ratio and the absolute tau energy give a
conditional electron ruler. H denotes ℏc in energy times length units. -/
theorem koide_ruler (hu : 0 < u) (hv : u ≤ v) (hw : v ≤ w)
    (eq : 3 * (u ^ 2 + v ^ 2 + w ^ 2) = 2 * (u + v + w) ^ 2) (hr : v / u = r) (H : ℝ) :
    let K := 2 * (1 + r) + √(3 * (1 + 4 * r + r ^ 2))
    w ^ 2 / u ^ 2 = K ^ 2 ∧ H / (2 * u ^ 2) = H * K ^ 2 / (2 * w ^ 2) := by
  have h : 0 < w := (hu.trans_le hv).trans_le hw
  have he := (koide_heaviest (show 0 < u / u by positivity)
    ((div_le_div_iff_of_pos_right hu).mpr hv) ((div_le_div_iff_of_pos_right hu).mpr hw)).mp
    (by field_simp; linarith only [eq])
  rw [div_self hu.ne', hr, one_pow, mul_one] at he
  dsimp only
  rw [← he]
  constructor
  · rw [div_pow]
  field_simp

/-- Cosines at angles separated by a third of a turn, expanded into a
central term A and a splitting B. The phase is arbitrary in this identity.
The common multiplier t scales all square roots together. -/
theorem koide_phase_family (t x : ℝ) :
    let A := √2 * cos x
    let B := √6 * sin x
    let p := t * (2 - A - B)
    let q := t * (2 - A + B)
    let z := t * (2 + 2 * A)
    3 * (p ^ 2 + q ^ 2 + z ^ 2) = 2 * (p + q + z) ^ 2 := by
  dsimp only
  have h : 3 * (√2 * cos x) ^ 2 + (√6 * sin x) ^ 2 = 6 := by
    rw [mul_pow, mul_pow, sq_sqrt (by norm_num), sq_sqrt (by norm_num)]
    linarith [sin_sq_add_cos_sq x]
  linear_combination 6 * t ^ 2 * h

/-- Positive unequal square roots satisfy the relation at x = 0,
whereas three equal positive square roots never do. -/
theorem koide_controls :
    (∃ w : ℝ, 1 < w ∧ 3 * (1 ^ 2 + 1 ^ 2 + w ^ 2) = 2 * (1 + 1 + w) ^ 2) ∧
      ∀ u : ℝ, 0 < u → 3 * (u ^ 2 + u ^ 2 + u ^ 2) ≠ 2 * (u + u + u) ^ 2 := by
  constructor
  · have h : (0:ℝ) < √(3 * (1 ^ 2 + 4 * 1 * 1 + 1 ^ 2)) := by positivity
    exact ⟨2 * (1 + 1) + √(3 * (1 ^ 2 + 4 * 1 * 1 + 1 ^ 2)), by linarith only [h],
      (koide_heaviest (by norm_num : (0:ℝ) < 1)
        le_rfl (by linarith only [h])).mpr rfl⟩
  intro u hu
  nlinarith [sq_pos_of_pos hu]

end Zitter.Spectroscopy
