/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundLayers

/-!
# A uniform error bound from cumulative position counts
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {M ε z m : ℝ} {W : ℝ → ℝ} {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem increasing_error (p : 0 ≤ ε) (c : ContinuousOn W (Ioi 0))
    (d : ∀ r, 0 < r → W r ∈ Icc 0 M) (h : MonotoneOn W (Ioi 0))
    (b : ∀ r : ℝ, 0 ≤ r → |μ.real (Ioi r) - ν.real (Ioi r)| ≤ ε) :
    |(∫ r in Ioi (0 : ℝ), W r ∂μ) - ∫ r in Ioi (0 : ℝ), W r ∂ν| ≤ M * ε := by
  rw [(count_layers μ c d).2, (count_layers ν c d).2,
    ← integral_sub (layer_int μ M W) (layer_int ν M W)]
  have i := (layer_int μ M W).integrable.sub (layer_int ν M W)
  have u : (∫ _ in Ioc (0 : ℝ) M, ε) = M * ε := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le ((d _ one_pos).1.trans (d _ one_pos).2),
      sub_zero, smul_eq_mul]
  refine abs_integral_le_integral_abs.trans (le_trans ?_ u.le)
  apply integral_mono_ae i.abs (integrable_const _)
  filter_upwards with y
  simp only [Pi.sub_apply]
  rcases upper_section c h y with e | ⟨t, ht, e⟩
  · simpa only [e, measureReal_empty, sub_zero, abs_zero] using p
  rw [e]
  exact b t ht

theorem CumulativeWeight.error (k : CumulativeWeight m z W) (p : 0 ≤ ε)
    (b : ∀ r : ℝ, 0 ≤ r → |μ.real (Ioi r) - ν.real (Ioi r)| ≤ ε) :
    |(∫ r in Ioi (0 : ℝ), W r ∂μ) - ∫ r in Ioi (0 : ℝ), W r ∂ν| ≤
      (4 / root z - 2) * ε := by
  obtain ⟨w, U, c, d, u, j⟩ := k
  have a := increasing_error p c d u b
  have y (r : ℝ) (hr : 0 < r) : W r + U r ∈ Icc 0 (weightCap (root z) + countAllowance z) :=
    ⟨add_nonneg (w.2.1 r hr).1 (d r hr).1, add_le_add (w.2.1 r hr).2 (d r hr).2⟩
  have v := increasing_error (W := fun r => W r + U r) p (w.1.add c) y j b
  rw [integral_add (count_layers μ w.1 w.2.1).1 (count_layers μ c d).1,
    integral_add (count_layers ν w.1 w.2.1).1 (count_layers ν c d).1] at v
  rw [abs_le] at a v ⊢
  unfold weightCap countAllowance at v
  unfold countAllowance at a
  simp only [div_eq_mul_inv] at v a ⊢
  constructor <;> linarith only [v.1, v.2, a.1, a.2]

end Zitter.BoundElectron
