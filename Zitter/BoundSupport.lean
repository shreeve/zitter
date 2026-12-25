/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundEndpoints

/-!
# The smallest 1s energy with fixed rms radius and finite support
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m w r : ℝ} {H : ℝ≥0}

theorem support_area (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (u : 0 < (H : ℝ))
    (p : 0 ≤ w) (q : w ≤ μ.real univ)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (e : (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) = w * (H : ℝ) ^ 2)
    (s : ∀ᵐ R ∂μ, R ≤ H) (hr : 0 < r) :
    volumeExcess (endpoints (μ.real univ) w H) r ≤ volumeExcess μ r ∧
    (volumeExcess (endpoints (μ.real univ) w H) r = volumeExcess μ r →
      ∀ᵐ R : ℝ≥0 ∂μ, shellArea r H * (R : ℝ) ^ 2 = (H : ℝ) ^ 2 * shellArea r R) := by
  have j := i.const_mul (shellArea r H)
  have k := (area_int μ hr).const_mul ((H : ℝ) ^ 2)
  have v : (fun R : ℝ≥0 => shellArea r H * (R : ℝ) ^ 2) ≤ᵐ[μ]
      fun R => (H : ℝ) ^ 2 * shellArea r R := by
    filter_upwards [s] with R h using area_chord hr (show (R : ℝ) ≤ H from h)
  have d := integral_mono_ae j k v
  rw [integral_const_mul, integral_const_mul, e] at d
  rw [endpoints_volume p q H hr, volumeExcess]
  constructor
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos u)
    linarith only [d]
  · intro he
    apply (integral_eq_iff_of_ae_le j k v).mp
    rw [integral_const_mul, integral_const_mul, e]
    linarith only [congrArg ((H : ℝ) ^ 2 * ·) he]

/-- With support inside H and a fixed second moment w H^2, the least
energy occurs exactly for the two endpoint shells. The charge w is the
actual coupling on the outer shell, before dividing by the total. -/
theorem sharp_rms_floor (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (u : 0 < (H : ℝ))
    (p : 0 ≤ w) (q : w ≤ μ.real univ)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (e : (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) = w * (H : ℝ) ^ 2)
    (s : ∀ᵐ R ∂μ, R ≤ H) :
    let ν := endpoints (μ.real univ) w H
    (orbital ν m).E ≤ (orbital μ m).E ∧ ((orbital ν m).E = (orbital μ m).E ↔ μ = ν) := by
  have t := endpoints_total p q H
  have h := volume_order (endpoints (μ.real univ) w H) μ hm (by rwa [t])
    (by rwa [t]) t.symm (fun _ hr => (support_area μ u p q i e s hr).1)
  refine ⟨h.1, fun x => endpoints_eq_of_ae μ u p q i e ?_,
    fun x => congrArg (fun v => (orbital v m).E) x.symm⟩
  have j := (support_area μ u p q i e s (half_pos u)).2 (h.2 x _ (half_pos u))
  filter_upwards [s, j] with R r k
  rcases (NNReal.coe_nonneg R).eq_or_lt with a|a
  · exact Or.inl (NNReal.coe_injective a.symm)
  rcases r.eq_or_lt with b|b
  · exact Or.inr b
  exact ((area_chord_strict a (show (R : ℝ) < H from b)).ne k).elim

end Zitter.BoundElectron
