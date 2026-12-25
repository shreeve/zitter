/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSupportCompare

/-!
# Sharp lower magnetic reading for bounded support and fixed rms radius
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m B z w : ℝ} {H S : ℝ≥0}

/-- The endpoint shells minimize the magnetic reading as well as the
energy, with the same equality condition. -/
theorem sharp_magnetic_floor (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (u : 0 < (H : ℝ)) (p : 0 ≤ w) (q : w ≤ μ.real univ)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (e : (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) = w * (H : ℝ) ^ 2)
    (s : ∀ᵐ R ∂μ, R ≤ H) :
    let ν := endpoints (μ.real univ) w H
    magneticG ν B m ≤ magneticG μ B m ∧ (magneticG ν B m = magneticG μ B m ↔ μ = ν) := by
  exact support_magnetic μ hm hB hz hu u p q (sharp_rms_floor μ hm hz hu u p q i e s).1 s

theorem supported_endpoints (z w : ℝ) (h : H ≤ S) :
    ∀ᵐ R ∂endpoints z w H, R ≤ S := by
  rw [ae_iff, endpoints, add_apply]
  simp [singleShell, h]

theorem endpoints_extend (p : 0 < w) (h : S < H) :
    ¬ ∀ᵐ R ∂endpoints z w H, R ≤ S := by
  rw [ae_iff, endpoints, add_apply]
  simp [singleShell, h.not_ge, p]

end Zitter.BoundElectron
