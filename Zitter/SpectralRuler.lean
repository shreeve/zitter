/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Mathlib

/-!
# Two measured frequencies set a scale, a third rate tests the inputs

Here F = mₑ c²/h is in cycles per second, a is the fine-structure constant,
f is the triplet 1S to 2S interval in positronium, g its ground hyperfine
interval and d the intrinsic triplet decay rate. The two intervals are in
cycles per second and d is an inverse lifetime, with no factor of 2π.

This is algebra conditional on separately stated spectroscopic inputs. The
truncated expressions are neither exact QED nor consequences of the
classical Maxwell–Dirac equations. No electron orbit is assumed.
-/

noncomputable section
namespace Zitter.Spectroscopy
open Real

variable {F a f g d c k u v w : ℝ}

/-- Exact inversion under the two leading interval formulas. The last
expression is the length ℏ/(2mₑc) with c in distance per second. -/
theorem spectral_ruler (hF : 0 < F) (ha : 0 < a)
    (hf : f = 3 / 16 * F * a ^ 2) (hg : g = 7 / 12 * F * a ^ 4) (c : ℝ) :
    a ^ 2 = 9 * g / (28 * f) ∧ F = 448 * f ^ 2 / (27 * g) ∧
      c / (4 * π * F) = 27 * c * g / (1792 * π * f ^ 2) := by
  subst f g
  have hp := pi_pos
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Every positive pair by itself fits the leading formulas. An agreement
on the two fitted lines is therefore no check on them. -/
theorem spectral_pair_exists (hf : 0 < f) (hg : 0 < g) :
    ∃ F a : ℝ, 0 < F ∧ 0 < a ∧ f = 3 / 16 * F * a ^ 2 ∧ g = 7 / 12 * F * a ^ 4 := by
  let x := 9 * g / (28 * f)
  have hx : 0 < x := by unfold x; positivity
  refine ⟨448 * f ^ 2 / (27 * g), √x, by positivity, by positivity, ?_, ?_⟩
  · rw [sq_sqrt hx.le]
    unfold x
    field_simp
    ring
  rw [show (√x) ^ 4 = ((√x) ^ 2) ^ 2 by ring, sq_sqrt hx.le]
  unfold x
  field_simp
  ring

/-- Triplet decay is an extra test. The leading model fits all three
readings exactly if and only if this dimensionless equality holds. -/
theorem spectral_triple_iff (hf : 0 < f) (hg : 0 < g) :
    (∃ F a : ℝ, 0 < F ∧ 0 < a ∧ f = 3 / 16 * F * a ^ 2 ∧
      g = 7 / 12 * F * a ^ 4 ∧ d = 4 * (π ^ 2 - 9) / 9 * F * a ^ 6) ↔
    f * d / g ^ 2 = 12 * (π ^ 2 - 9) / 49 := by
  constructor
  · rintro ⟨F, a, _, _, rfl, rfl, rfl⟩
    field_simp
    ring
  intro h
  obtain ⟨F, a, hF, ha, e, p⟩ := spectral_pair_exists hf hg
  refine ⟨F, a, hF, ha, e, p, ?_⟩
  apply mul_left_cancel₀ hf.ne'
  rw [(div_eq_iff (pow_ne_zero 2 hg.ne')).mp h, e, p]
  ring

/-- Loose one-sided test bounds in reciprocal seconds. All three measured
central values fit inside these margins. The leading equality cannot hold
even somewhere in this box. The margins are hypotheses, not confidence levels. -/
theorem spectral_leading_excluded (hf : 0 < f) (hf' : f ≤ 1233608000000000)
    (hg : 203000000000 ≤ g) (hd : d ≤ 7044000) :
    f * d / g ^ 2 < 211 / 1000 ∧ 211 / 1000 < 12 * (π ^ 2 - 9) / 49 := by
  have h : 0 < g := lt_of_lt_of_le (by norm_num) hg
  have h₁ := mul_le_mul_of_nonneg_left hd hf.le
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 203000000000) hg 2
  have h₃ := pow_lt_pow_left₀ pi_gt_d4 (by norm_num) (show 2 ≠ 0 by decide)
  constructor
  · apply (div_lt_iff₀ (by positivity : 0 < g ^ 2)).mpr
    linarith only [h₁, hf', h₂]
  linarith only [h₃]

/-- The dependence of both the ruler and the third test on arbitrary
multiplicative corrections u, v, w to the three leading expressions.
These may include measurement errors. No smallness expansion is needed. -/
theorem spectral_corrections (hF : 0 < F) (ha : 0 < a) (hu : 0 < u) (hv : 0 < v)
    (hf : f = 3 / 16 * F * a ^ 2 * u) (hg : g = 7 / 12 * F * a ^ 4 * v)
    (hd : d = 4 * (π ^ 2 - 9) / 9 * F * a ^ 6 * w) (c : ℝ) :
    27 * c * g / (1792 * π * f ^ 2) = c / (4 * π * F) * (v / u ^ 2) ∧
    f * d / g ^ 2 = 12 * (π ^ 2 - 9) / 49 * (u * w / v ^ 2) := by
  subst f g d
  have hp := pi_pos
  constructor <;> field_simp <;> ring

/-- Changing the calibration of all three frequencies by a common
factor changes the inferred ruler inversely. Both ratios survive. -/
theorem spectral_rescaling (hk : 0 < k) (hf : 0 < f) (hg : 0 < g) (c d : ℝ) :
    k * g / (k * f) = g / f ∧ (k * f) * (k * d) / (k * g) ^ 2 = f * d / g ^ 2 ∧
    27 * c * (k * g) / (1792 * π * (k * f) ^ 2) = (27 * c * g / (1792 * π * f ^ 2)) / k := by
  have hp := pi_pos
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

end Zitter.Spectroscopy
