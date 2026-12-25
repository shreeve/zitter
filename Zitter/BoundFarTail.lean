/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundReplacementOrder

/-!
# No new tails beyond a finite radius
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B E G u v t : ℝ} {μ ν ω : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω]

variable {M : ℝ} {H : ℝ≥0}

theorem set_blend (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (i : t ∈ Icc (0 : ℝ) 1) (s : Set ℝ≥0) :
    (blend μ ν t).real s = (1 - t) * μ.real s + t * ν.real s := by
  rw [blend, measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr i.2), ENNReal.toReal_ofReal i.1]
  rfl

theorem far_tail (i : t ∈ Icc (0 : ℝ) 1) (a : ∀ᵐ R ∂μ, R ≤ H)
    (ω : Measure ℝ≥0) [IsFiniteMeasure ω] (M : ℝ) :
    ∀ᶠ R : ℝ≥0 in atTop, (farSource (ω + μ) M t).real (Ioi R) =
      (1 - t) * ω.real (Ioi R) := by
  let D := (farRadius (ω + μ) M t).toNNReal
  filter_upwards [eventually_ge_atTop H, eventually_ge_atTop D] with R h k
  have g : μ (Ioi R) = 0 := by
    simpa only [not_not, ofPred_mem_eq] using (ae_iff.mp (show ∀ᵐ x ∂μ, x ∉ Ioi R from
      a.mono fun _ v => not_lt.mpr (v.trans h)))
  have x : (ω + μ).real (Ioi R) = ω.real (Ioi R) := by
    rw [measureReal_def, add_apply, g, add_zero]
    rfl
  have j : (singleShell ((ω + μ).real univ) D).real (Ioi R) = 0 := by
    simp [singleShell, measureReal_def, not_lt.mpr k]
  rw [farSource, set_blend _ _ i, x, j, mul_zero, add_zero]

theorem common_tail {F : ℝ≥0 → ℝ} (i : t ∈ Icc (0 : ℝ) 1)
    (a : ∀ᶠ R : ℝ≥0 in atTop, μ.real (Ioi R) = F R)
    (b : ∀ᶠ R : ℝ≥0 in atTop, ν.real (Ioi R) = F R) :
    ∀ᶠ R : ℝ≥0 in atTop, (blend μ ν t).real (Ioi R) = F R := by
  filter_upwards [a, b] with R x y
  rw [set_blend _ _ i, x, y]
  ring

omit [IsFiniteMeasure μ] in
theorem no_new_tail (ω : Measure ℝ≥0) [IsFiniteMeasure ω]
    (i : t ∈ Icc (0 : ℝ) 1)
    (a : ∀ᶠ R : ℝ≥0 in atTop, μ.real (Ioi R) = (1 - t) * ω.real (Ioi R)) :
    ∀ᶠ R : ℝ≥0 in atTop, μ.real (Ioi R) ≤ (ω + ν).real (Ioi R) := by
  filter_upwards [a] with R x
  rw [x, measureReal_def, measureReal_def, add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  linarith only [mul_nonneg i.1 (ENNReal.toReal_nonneg (a := ω (Ioi R))),
    ENNReal.toReal_nonneg (a := ν (Ioi R))]

end Zitter.BoundElectron
