/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPositionG

/-!
# Total variation stability without assuming a physical noise model
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m M z B γ : ℝ} {W n p V : ℝ → ℝ} {a : Orbital}

/-- Half the L1 distance on the positive ray. -/
def radialTV (n p : ℝ → ℝ) :=
  (∫ r in Ioi (0 : ℝ), |n r - p r|) / 2

theorem MagneticWeight.tv (h : MagneticWeight m M W)
    (i : IntegrableOn n (Ioi 0)) (j : IntegrableOn p (Ioi 0))
    (e : (∫ r in Ioi (0 : ℝ), n r) = ∫ r in Ioi (0 : ℝ), p r) :
    |weightedCount W n - weightedCount W p| ≤ M * radialTV n p := by
  have d : IntegrableOn (fun r => n r - p r) (Ioi 0) := i.sub j
  have a := h.int i
  have b := h.int j
  let F := fun r => (W r * n r - W r * p r) - M / 2 * (n r - p r)
  have k : IntegrableOn F (Ioi 0) := (a.sub b).sub (d.integrable.const_mul _)
  have u : |∫ r in Ioi (0 : ℝ), F r| ≤ ∫ r in Ioi (0 : ℝ), M / 2 * |n r - p r| := by
    refine abs_integral_le_integral_abs.trans (integral_mono_ae k.integrable.abs
      (d.integrable.abs.const_mul _) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have v := h.2.1 _ hr
    have y : |W r - M / 2| ≤ M / 2 := abs_le.mpr ⟨by linarith [v.1], by linarith [v.2]⟩
    unfold F
    rw [← mul_sub, ← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right y (abs_nonneg _)
  have l : IntegrableOn (fun r => W r * n r - W r * p r) (Ioi 0) := a.sub b
  unfold F at u
  rw [integral_sub l (d.integrable.const_mul _), integral_sub a b, integral_const_mul,
    integral_sub i j, e, sub_self, mul_zero, sub_zero, integral_const_mul] at u
  exact u.trans_eq (by unfold radialTV; ring)

/-- Stable even for a normalized signed reconstruction with a large or
undefined derivative. It need not solve any wave equation. -/
theorem Fits.position_robust (f : Fits m z V a) (hB : B ≠ 0)
    (q : 0 < γ) (v : m * γ ≤ a.E) (j : IntegrableOn p (Ioi 0))
    (e : (∫ r in Ioi (0 : ℝ), p r) = 1) :
    |readout m B V a.P a.Q - positionG m γ p| ≤
      weightCap γ * radialTV (radialLaw a.P a.Q) p := by
  let C := weightCap γ * radialTV (radialLaw a.P a.Q) p
  let S := {g : ℝ | ∃ W, MagneticWeight m (weightCap γ) W ∧ weightedCount W p = g}
  have k (W : ℝ → ℝ) (h : MagneticWeight m (weightCap γ) W) :=
    abs_le.mp (h.tv f.law.1 j (f.law.2.1.trans e.symm))
  have b : readout m B V a.P a.Q - C ∈ lowerBounds S := by
    rintro _ ⟨W, h, rfl⟩
    exact sub_le_comm.mp ((sub_le_sub_right (f.count_upper hB h) _).trans (k W h).2)
  have h := f.exact_weight q v
  have x : weightedCount (countWeight m V a) p ∈ S := ⟨_, h, rfl⟩
  have u := (k _ h).1
  rw [f.count_attained q v hB] at u
  have w := csInf_le (show BddBelow S from ⟨_, b⟩) x
  have l := le_csInf (show S.Nonempty from ⟨_, x⟩) b
  change |readout m B V a.P a.Q - sInf S| ≤ C
  exact abs_le.mpr ⟨u.trans (sub_le_sub_left w _), sub_le_comm.mp l⟩

theorem position_noise (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hB : B ≠ 0)
    (j : IntegrableOn p (Ioi 0)) (e : (∫ r in Ioi (0 : ℝ), p r) = 1) :
    let a := orbital μ m
    |magneticG μ B m - positionG m (root (μ.real univ)) p| ≤
      weightCap (root (μ.real univ)) * radialTV (radialLaw a.P a.Q) p := by
  have f := orbital_spec μ hm hz hu
  exact f.position_robust hB (root_pos hz hu) f.floor j e

end Zitter.BoundElectron
