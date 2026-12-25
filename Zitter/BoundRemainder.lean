/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundReduction

/-!
# The error in cancelling finite-size effects by the reduced g factor
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {z m E r : ℝ} {V P Q : ℝ → ℝ}

/-- The static finite-size shift of g minus the conventional multiple
of the energy shift. The energy input is the total energy divided by m. -/
def reducedShift (z g e : ℝ) : ℝ :=
  g - diracG z - 4 / 3 * (1 + 2 * root z) * (e - root z)

/-- The size of the over-subtraction, in units of 4/3. -/
def remainder (z u e : ℝ) : ℝ :=
  (1 + 2 * root z) * (e - root z) - (u - root z)

theorem reduced_scale (z g e : ℝ) :
    reducedShift z g e = -(4 / 3) * remainder z (inferred g) e := by
  unfold reducedShift diracG remainder inferred
  ring

/-- Exact mean square distance of the small component from a fixed
multiple of the large one, for an arbitrary reference coupling. -/
theorem Radial.component_square (h : Radial m E V P Q) (d : Regular P Q)
    (l : Localized P Q) (hz : 0 < z) (hu : z < 1) :
    (1 + root z) * (∫ r in Ioi (0 : ℝ), across z P Q r ^ 2) =
      (1 - root z * betaMean P Q - z * meanSpeed P Q) * weight P Q := by
  have i : IntegrableOn (fun r => invPower 0 r * density P Q r) (Ioi 0) := by
    simpa only [invPower, pow_zero, inv_one, one_mul] using
      (show IntegrableOn (fun r => density P Q r) (Ioi 0) from l.norm)
  have s := (h.integrated_defect hz hu i).2
  simp only [invPower, pow_zero, inv_one, one_mul, invMoment_zero] at s
  rw [integral_const_mul, ← weight, ← h.mean_balance d l] at s
  rw [s, meanSpeed]
  have := h.weight_pos d l
  field_simp

theorem Radial.mean_speed_bound (h : Radial m E V P Q) (d : Regular P Q) (l : Localized P Q)
    (hu : 0 < betaMean P Q) (hu' : betaMean P Q < 1) :
    meanSpeed P Q ≤ root (betaMean P Q) := by
  have a := root_pos hu hu'
  have b := root_lt_one hu hu'
  have s := h.component_square d l a b
  rw [root_involution hu hu'] at s
  have n := h.weight_pos d l
  have t : 0 ≤ 1 - betaMean P Q * betaMean P Q - root (betaMean P Q) * meanSpeed P Q := by
    apply nonneg_of_mul_nonneg_left _ n
    rw [← s]
    exact mul_nonneg (by positivity) (integral_nonneg (fun _ => sq_nonneg _))
  apply le_of_mul_le_mul_left _ a
  linarith only [t, root_sq hu hu']

theorem Radial.deficit_nonneg (h : Radial m E V P Q) (d : Regular P Q) (l : Localized P Q)
    (v : Source V) (p : ∀ r, 0 < r → 0 < P r) (hE : 0 < E) (he : E < m)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0) :
    0 ≤ meanDeficit z V P Q := by
  apply div_nonneg _ (h.weight_pos d l).le
  apply setIntegral_nonneg measurableSet_Ioi
  intro r hr
  have := (h.lower_lt_upper d v p hE he hr).1
  have := p r hr
  exact mul_nonneg (missing_strength hr (w r hr)).1 (by unfold flow; positivity)

/-- The reduced-g remainder splits into two observable squares,
the mean current shortfall, and the current in the missing charge.
No choice of a nuclear length enters. -/
theorem Radial.remainder_identity (h : Radial m E V P Q) (d : Regular P Q)
    (l : Localized P Q) (hm : 0 < m) (hz : 0 < z) (hu : z < 1)
    (u₀ : 0 < betaMean P Q) (u₁ : betaMean P Q < 1)
    (v : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (c : ConcaveOn ℝ (Ioi 0) (effective V)) :
    let u := betaMean P Q
    (1 + 2 * u) * remainder z u (E / m) =
      (2 * root z - 1) * (u - root z) ^ 2 + (1 + 2 * root z) *
        ((z - root u) ^ 2 + 2 * (z * (root u - meanSpeed P Q) + meanDeficit z V P Q)) := by
  dsimp only
  unfold remainder
  linear_combination -(1 + 2 * root z) * h.charge_virial d l hm v c -
    (1 + 2 * root z) * root_sq hz hu - (1 + 2 * root z) * root_sq u₀ u₁

end Zitter.BoundElectron
