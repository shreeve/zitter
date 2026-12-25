/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundDWeight

/-!
# Bounding the nuclear contribution by the sixth charge moment
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k m z E e u v g b c s t r : ℝ} {V P Q A D : ℝ → ℝ}

theorem moment_cap (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {n : ℕ}
    (hz : 0 < μ.real univ) (hs : 0 < s) (hn : s ≤ (n : ℝ)) (ha : 0 < b)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ n) μ)
    (j : (∫ R : ℝ≥0, (R : ℝ) ^ n ∂μ) ≤ μ.real univ * b ^ n) :
    IntegrableOn (rawMoment (μ.real univ) (shells μ) s) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), rawMoment (μ.real univ) (shells μ) s r) ≤
        b ^ s * μ.real univ / (s * (s + 1)) := by
  have d : 2 * (1 / (2 * μ.real univ) * μ.real univ) = 1 := by field_simp
  obtain ⟨a, c⟩ := size_from_radius μ (by positivity : 0 < 1 / (2 * μ.real univ)) hz hs hn ha
    (show 2 * (1 / (2 * μ.real univ) * μ.real univ) * b ≤ b by rw [d, one_mul]) i j
  rw [sizeFactor, d, Real.one_rpow, one_mul, div_le_iff₀ hz] at c
  obtain ⟨k, e⟩ := missing_moment μ hs a
  exact ⟨k, e.trans_le (div_le_div_of_nonneg_right c (by positivity))⟩

def dEnvelope (z : ℝ) (V : ℝ → ℝ) (r : ℝ) :=
  0.835 * (1.141 * rawMoment z V 2.5 r + 6.2 * rawMoment z V 3.5 r +
    0.159 * rawMoment z V 4.5 r + 1.004 * rawMoment z V 5.5 r)

theorem d_area_sum (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (T A B C D : ℝ)
    (y : 0.835 * (1.141 * A + 6.2 * B + 0.159 * C + 1.004 * D) ≤ T)
    (h : ∀ s t : ℝ, (s = 2.5 ∧ t = A) ∨ (s = 3.5 ∧ t = B) ∨
        (s = 4.5 ∧ t = C) ∨ (s = 5.5 ∧ t = D) →
      IntegrableOn (rawMoment (μ.real univ) (shells μ) s) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), rawMoment (μ.real univ) (shells μ) s r) ≤ t) :
    IntegrableOn (dEnvelope (μ.real univ) (shells μ)) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), dEnvelope (μ.real univ) (shells μ) r) ≤ T := by
  obtain ⟨a, u⟩ := h 2.5 A (by simp)
  obtain ⟨b, v⟩ := h 3.5 B (by simp)
  obtain ⟨c, w⟩ := h 4.5 C (by simp)
  obtain ⟨d, x⟩ := h 5.5 D (by simp)
  have m := (a.integrable.const_mul 1.141).add (b.integrable.const_mul 6.2)
  have l := m.add (c.integrable.const_mul 0.159)
  simp only [Pi.add_def] at m l
  unfold dEnvelope
  refine ⟨(l.add (d.integrable.const_mul _)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add l (d.integrable.const_mul _),
    integral_add m (c.integrable.const_mul _),
    integral_add (a.integrable.const_mul _) (b.integrable.const_mul _)]
  simp only [integral_const_mul]
  linarith only [u, v, w, x, y]

theorem d_envelope_area (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hz : μ.real univ ∈ Icc 0.3648676 0.3648677)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 6) μ)
    (j : (∫ R : ℝ≥0, (R : ℝ) ^ 6 ∂μ) ≤ μ.real univ * 2.9 ^ 6) :
    IntegrableOn (dEnvelope (μ.real univ) (shells μ)) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), dEnvelope (μ.real univ) (shells μ) r) ≤ 8.781 := by
  have cap (s t : ℝ) (k : ℕ) (hs : 0 < s) (b : s ≤ 6) (ht : 0 ≤ t)
      (e : s * (2 : ℕ) = (k : ℝ))
      (n : (2.9 : ℝ) ^ k * 0.3648677 ^ 2 ≤ (t * (s * (s + 1))) ^ 2) :
      IntegrableOn (rawMoment (μ.real univ) (shells μ) s) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), rawMoment (μ.real univ) (shells μ) s r) ≤ t := by
    obtain ⟨a, u⟩ := moment_cap μ (by linarith only [hz.1]) hs (by norm_num; exact b)
      (by norm_num : (0 : ℝ) < 2.9) i j
    refine ⟨a, u.trans ((div_le_iff₀ (by positivity)).mpr ?_)⟩
    refine le_trans (mul_le_mul_of_nonneg_left hz.2 (by positivity)) ?_
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
    rwa [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2.9), e, Real.rpow_natCast]
  apply d_area_sum μ _ 0.598 0.963 1.776 3.566 (by norm_num)
  intro s t ht
  rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply cap _ _ 5 <;> norm_num
  · apply cap _ _ 7 <;> norm_num
  · apply cap _ _ 9 <;> norm_num
  · apply cap _ _ 11 <;> norm_num

end Zitter.BoundElectron
