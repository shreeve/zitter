/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMixedMoment

/-!
# The four fractional moment costs for tin constrained by the electron
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B E G u v t : ℝ} {μ ν ω : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω]

variable {s H r : ℝ} {a b : Orbital}

omit [IsFiniteMeasure μ] in
theorem dilate_moment (p : 0 < s) {n : ℕ} (i : Integrable (fun x : ℝ≥0 => (x : ℝ) ^ n) μ) :
    Integrable (fun x : ℝ≥0 => (x : ℝ) ^ n) (dilate μ s) ∧
    (∫ x : ℝ≥0, (x : ℝ) ^ n ∂dilate μ s) = s ^ n * ∫ x : ℝ≥0, (x : ℝ) ^ n ∂μ := by
  rw [dilate, integrable_map_measure (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, NNReal.coe_mul, Real.coe_toNNReal _ p.le, mul_pow]
  exact ⟨i.const_mul _, integral_const_mul _ _⟩

theorem sn_mixed_area (hz : μ.real univ ∈ Icc 0.3648676 0.3648677)
    (i : Integrable (fun x : ℝ≥0 => (x : ℝ) ^ 2) μ)
    (j : Integrable (fun x : ℝ≥0 => (x : ℝ) ^ 6) μ)
    (w : (∫ x : ℝ≥0, (x : ℝ) ^ 2 ∂μ) ≤ μ.real univ * 2.73 ^ 2)
    (k : (∫ x : ℝ≥0, (x : ℝ) ^ 6 ∂μ) ≤ μ.real univ * (2.73 / 0.88) ^ 6) :
    IntegrableOn (dEnvelope (μ.real univ) (shells μ)) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), dEnvelope (μ.real univ) (shells μ) r) ≤ 10.422 := by
  have l := k.trans (mul_le_mul_of_nonneg_left
    (by norm_num : (2.73 / 0.88 : ℝ) ^ 6 ≤ 2.73 ^ 2 * 3.31 ^ 4) measureReal_nonneg)
  rw [← mul_assoc] at l
  have cap (s t : ℝ) (n : ℕ) (hs : 2 < s) (u : s ≤ 6) (ht : 0 ≤ t)
      (e : (s - 2) * (2 : ℕ) = (n : ℝ))
      (a : (0.3648677 * 2.73 ^ 2) ^ 2 * 3.31 ^ n ≤ (t * (s * (s + 1))) ^ 2) :
      IntegrableOn (rawMoment (μ.real univ) (shells μ) s) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), rawMoment (μ.real univ) (shells μ) s r) ≤ t := by
    obtain ⟨r, b⟩ := mixed_moment (by norm_num : (0 : ℝ) < 3.31) hs u i j w l
    have p : 0 < s := by linarith
    refine ⟨r, b.trans ((div_le_iff₀ (by positivity)).mpr ?_)⟩
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hz.2 (sq_nonneg _)) (by positivity)) ?_
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
    rwa [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3.31), e, Real.rpow_natCast]
  apply d_area_sum μ _ 0.566 1.040 2.191 5.019 (by norm_num)
  intro s t ht
  rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply cap _ _ 1 <;> norm_num
  · apply cap _ _ 3 <;> norm_num
  · apply cap _ _ 5 <;> norm_num
  · apply cap _ _ 7 <;> norm_num

end Zitter.BoundElectron
