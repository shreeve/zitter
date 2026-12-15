/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ResponseComparison

/-!
# Translation controls the quadrupole

A spatial translation differentiates the seed and produces a solution
of the homogeneous degree-one system. Comparison with degree two
leaves the centrifugal difference 6 − 2 = 4, with a definite sign.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology

namespace RadialResponse

variable {s : ℝ → RadialResponse} {r : ℝ}

/-- Wronskian of the spinor quadrupole L and the translation mode −f',
including the area factor r². -/
def spinW (s : ℝ → RadialResponse) (r : ℝ) : ℝ :=
  -(s r).z * (s r).K - (2 * (s r).z - r ^ 2 * (1 - 2 * (s r).p) * (s r).f) * (s r).L

/-- Wronskian of the scalar potential quadrupole D and −p'. -/
def fieldW (s : ℝ → RadialResponse) (r : ℝ) : ℝ :=
  (s r).b * (s r).E - (r ^ 2 * (s r).f ^ 2 - 2 * (s r).b) * (s r).D

private theorem spin_w (hr : 0 < r) (eq : Follows s r) :
    HasDerivAt (spinW s) ((4 * (-(s r).z) * (s r).L +
      2 * r ^ 2 * (s r).f * ((s r).b * (s r).L + (s r).z * (s r).D) +
      (-(s r).z) * (3 * (s r).b - r ^ 2 * (s r).f ^ 2) * (s r).f / 3) / r) r := by
  apply unscale hr
  cases eq
  unfold spinW
  apply HasDerivAt.congr_deriv
  · with_reducible response_diff
  simp only [rate, mul_one]
  ring

private theorem field_w (hr : 0 < r) (eq : Follows s r) :
    HasDerivAt (fieldW s) ((4 * (s r).b * (s r).D -
      2 * r ^ 2 * (s r).f * ((s r).z * (s r).D + (s r).b * (s r).L)) / r) r := by
  apply unscale hr
  cases eq
  unfold fieldW
  apply HasDerivAt.congr_deriv
  · with_reducible response_diff
  simp only [rate, mul_one]
  ring

/-- For a nodeless, strictly decreasing seed the driven degree-two
responses L and D are nonpositive. The source sign follows from
the enclosed-charge inequality. The two Wronskians must vanish at
zero and infinity. Neither ratio has a prescribed endpoint value. -/
theorem shear_sign (eq : ∀ r, 0 < r → Follows s r)
    (pos : ∀ r, 0 < r → 0 < (s r).f) (down : ∀ r, 0 < r → (s r).z < 0)
    (field : ∀ r, 0 < r → 0 < (s r).b)
    (tide : ∀ r, 0 < r → r ^ 2 * (s r).f ^ 2 ≤ 3 * (s r).b)
    (x₀ : Tendsto (spinW s) (𝓝[>] 0) (𝓝 0)) (y₀ : Tendsto (fieldW s) (𝓝[>] 0) (𝓝 0))
    (xEnd : Tendsto (spinW s) atTop (𝓝 0)) (yEnd : Tendsto (fieldW s) atTop (𝓝 0)) :
    ∀ r, 0 < r → (s r).L ≤ 0 ∧ (s r).D ≤ 0 := by
  let u := fun r => r * (s r).L / (-(s r).z)
  let v := fun r => r * (s r).D / (s r).b
  suffices h : ∀ r, 0 < r → u r ≤ 0 ∧ v r ≤ 0 by
    intro r hr
    have hz := neg_pos.mpr (down r hr)
    obtain ⟨a, b⟩ := h r hr
    dsimp only [u, v] at a b
    exact ⟨nonpos_of_mul_nonpos_right (by simpa using (div_le_iff₀ hz).mp a) hr,
      nonpos_of_mul_nonpos_right (by simpa using (div_le_iff₀ (field r hr)).mp b) hr⟩
  apply radial_comparison x₀ y₀ xEnd yEnd
  intro r hr
  have hf := pos r hr
  have hz := neg_pos.mpr (down r hr)
  have hn := (down r hr).ne
  have hb := field r hr
  have ht := sub_nonneg.mpr (tide r hr)
  have h := eq r hr
  refine ⟨1 / (-(s r).z) ^ 2, 1 / (s r).b ^ 2, 4 * (-(s r).z) ^ 2 / r ^ 2,
    4 * (s r).b ^ 2 / r ^ 2, 2 * (s r).f * (-(s r).z) * (s r).b,
    (-(s r).z) * (3 * (s r).b - r ^ 2 * (s r).f ^ 2) * (s r).f / 3 / r,
    by positivity, by positivity, by positivity, by positivity, by positivity, by positivity,
    ?_, ?_, ?_, ?_⟩
  · have d := (hasDerivAt_id' r).fun_mul
      (unscale (u := fun t => (s t).L) hr h.dL)
    apply (d.div (unscale (u := fun t => (s t).z) hr h.dz).fun_neg hz.ne').congr_deriv
    simp only [spinW, rate]
    field_simp
    ring
  · have d := (hasDerivAt_id' r).fun_mul
      (unscale (u := fun t => (s t).D) hr h.dD)
    apply (d.div (unscale (u := fun t => (s t).b) hr h.db) hb.ne').congr_deriv
    simp only [fieldW, rate]
    field_simp
    ring
  · apply (spin_w hr h).congr_deriv
    dsimp only [u, v]
    field_simp
    ring
  · apply (field_w hr h).congr_deriv
    dsimp only [u, v]
    field_simp
    ring

end RadialResponse
end Zitter.SelfField
