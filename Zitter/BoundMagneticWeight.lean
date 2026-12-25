/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFourthRange

/-!
# Magnetic tests that only average a position distribution
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

/-- Admissible bounded weights for reading g from radial counts. Neither
the potential nor an electron wave enters this test. A is an auxiliary
function, differentiated in place of the unknown density. -/
def MagneticWeight (m M : ℝ) (W : ℝ → ℝ) : Prop :=
  ContinuousOn W (Ioi 0) ∧ (∀ r, 0 < r → W r ∈ Icc 0 M) ∧
    ∃ A : ℝ → ℝ, ∀ r, 0 < r → A r ∈ Icc 0 (r / 2) ∧
      ∃ c d : ℝ, HasDerivAt A d r ∧ 0 ≤ c ∧
        c ^ 2 = (1 - 2 * A r / r) ^ 2 + (2 * m * A r) ^ 2 ∧
        W r = 4 / 3 * (1 / 2 + c - d)

/-- Normalization is with respect to dr, not three-dimensional volume. -/
def radialLaw (P Q : ℝ → ℝ) (r : ℝ) := density P Q r / weight P Q

def weightedCount (W n : ℝ → ℝ) := ∫ r in Ioi (0 : ℝ), W r * n r

def weightCap (γ : ℝ) := 4 / 3 * (1 / 2 + 1 / γ)

variable {m M c x y : ℝ} {W n V : ℝ → ℝ} {a : Orbital} {z : ℝ}

theorem flat_weight (m : ℝ) (p : 2 ≤ M) : MagneticWeight m M (fun _ => 2) := by
  refine ⟨continuousOn_const, fun _ _ => ⟨by norm_num, p⟩, fun _ => 0, ?_⟩
  intro r hr
  exact ⟨⟨le_rfl, by positivity⟩, 1, 0, hasDerivAt_const _ _, one_pos.le,
    by norm_num, by norm_num⟩

theorem overweight (m M : ℝ) : ¬MagneticWeight m M (fun _ => M + 1) := by
  intro h
  linarith only [(h.2.1 _ one_pos).2]

theorem MagneticWeight.int (h : MagneticWeight m M W) (i : IntegrableOn n (Ioi 0)) :
    IntegrableOn (fun r => W r * n r) (Ioi 0) := by
  apply (i.integrable.norm.const_mul M).mono'
    ((h.1.aestronglyMeasurable measurableSet_Ioi).mul i.integrable.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have p := h.2.1 r hr
  rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg p.1]
  exact mul_le_mul_of_nonneg_right p.2 (norm_nonneg _)

theorem Fits.law (f : Fits m z V a) :
    IntegrableOn (radialLaw a.P a.Q) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), radialLaw a.P a.Q r) = 1 ∧
      ∀ r, 0 < r → 0 < radialLaw a.P a.Q r := by
  have p := f.radial.weight_pos f.regular f.localized
  refine ⟨f.localized.norm.integrable.div_const _, ?_,
    fun r hr => div_pos (density_positive (f.pos _ hr) _) p⟩
  unfold radialLaw
  rw [integral_div, ← weight, div_self p.ne']

theorem count_law (W P Q : ℝ → ℝ) :
    weightedCount W (radialLaw P Q) =
      (∫ r in Ioi (0 : ℝ), W r * density P Q r) / weight P Q := by
  simp only [weightedCount, radialLaw, ← mul_div_assoc, integral_div]

theorem local_count (P Q : ℝ → ℝ) (r : ℝ) (h : 0 ≤ c) (e : c ^ 2 = x ^ 2 + y ^ 2) :
    x * balance P Q r + y * flow P Q r ≤ c * density P Q r := by
  have s : (x * balance P Q r + y * flow P Q r) ^ 2 +
      (x * flow P Q r - y * balance P Q r) ^ 2 = (c * density P Q r) ^ 2 := by
    rw [mul_pow, e, ← flow_square]
    ring
  have i : 0 ≤ c * density P Q r := by unfold density; positivity
  nlinarith only [i, s, sq_nonneg (x * flow P Q r - y * balance P Q r)]

end Zitter.BoundElectron
