/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSnMixed
import Zitter.BoundSnBracket

/-!
# A four-line check from electron magnetism with no fitted nuclear radius
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B E G u v t : ℝ} {μ ν ω : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω]

variable {s H r : ℝ} {a b : Orbital}

variable {M R d expG refG g₀ η K₁ K₂ L₁ L₂ δ e : ℝ} {P Q A D : ℝ → ℝ}

/-- Two measurements on the same static charge, with no nuclear length as
input. s converts electron to muon Compton units. The g shift limits the rms
radius, the shape constraint limits the tail, and the two moment bounds
limit the upward displacement of the lower 3d level. -/
theorem tin118_transfer (hB : B ≠ 0)
    (hz : μ.real univ ∈ Icc 0.3648676 0.3648677)
    (hr : 0 < R) (hs : s ∈ Ioc 0 206.77) (mass : 105658 ≤ M)
    (i : Integrable (fun x : ℝ≥0 => (x : ℝ) ^ 2) μ)
    (j : Integrable (fun x : ℝ≥0 => (x : ℝ) ^ 6) μ)
    (u : (∫ x : ℝ≥0, (x : ℝ) ^ 2 ∂μ) = μ.real univ * R ^ 2)
    (w : (∫ x : ℝ≥0, (x : ℝ) ^ 6 ∂μ) ≤ μ.real univ * (R / 0.88) ^ 6)
    (g : magneticG μ B 1 - diracG (μ.real univ) ≤ 0.0000147)
    (h : Channel 2 1 E (shells (dilate μ s)) P Q) (a : Regular P Q)
    (p : ∀ x, 0 < x → 0 < P x)
    (f : Channel (-3) 1 e (shells (dilate μ s)) A D) (b : Regular A D) (y : -1 < e) :
    5.816 < M * (e - E) := by
  have k := sn_shape_radius hB hz i j u w g
  have t : s * R ≤ 2.73 :=
    (mul_le_mul hs.2 k.le hr.le (by norm_num)).trans (by norm_num)
  have pos := mul_pos hs.1 hr
  obtain ⟨l, c⟩ := dilate_moment hs.1 i
  obtain ⟨n, x⟩ := dilate_moment hs.1 j
  have z : (dilate μ s).real univ ∈ Icc 0.3648676 0.3648677 := by rwa [dilate_total]
  obtain ⟨i₁, j₁⟩ := sn_mixed_area z l n (by
    rw [c, u, dilate_total, mul_left_comm, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le t 2) measureReal_nonneg) (by
    rw [x, dilate_total]
    refine le_trans (mul_le_mul_of_nonneg_left w (by positivity)) ?_
    rw [mul_left_comm, ← mul_pow, ← mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right t (by norm_num)) _) measureReal_nonneg)
  have d₁ := sn_d_abstract (ε := 0.000000926) z i₁ j₁ (by norm_num) (by norm_num) h a p
  have d₂ := f.circular_floor b y
    (show 0 < (dilate μ s).real univ / 3 by linarith only [z.1])
    (by linarith only [z.2]) (fun r h => by
      rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
      exact shells_above_point (dilate μ s) r h)
  have q : 0.000055054 ≤ e - E := by linarith only [d₁, d₂, (sn_d_parameters z).1]
  exact lt_of_lt_of_le (by norm_num : (5.816 : ℝ) < 105658 * 0.000055054)
    (mul_le_mul mass q (by norm_num) (by linarith only [mass]))

/-- Apply the conservative upper ends of the electron subtraction, a
dimensionless shape input V26 ≥ 0.88, and the four reported X-ray lines
in keV. δ includes all shifts of the combination outside the static
infinite nuclear mass model. No independence of line errors is required. -/
theorem tin118_joint (hB : B ≠ 0)
    (hd : d ∈ Icc 137.035999 137.036001) (hz : μ.real univ = 50 / d)
    (hr : 0 < R) (hs : s ∈ Ioc 0 206.77) (mass : 105658 ≤ M)
    (i : Integrable (fun x : ℝ≥0 => (x : ℝ) ^ 2) μ)
    (j : Integrable (fun x : ℝ≥0 => (x : ℝ) ^ 6) μ)
    (u : (∫ x : ℝ≥0, (x : ℝ) ^ 2 ∂μ) = μ.real univ * R ^ 2)
    (w : (∫ x : ℝ≥0, (x : ℝ) ^ 6 ∂μ) ≤ μ.real univ * (R / 0.88) ^ 6)
    (i₁ : expG ≤ 1.9105620599) (j₁ : 1.910561942 ≤ refG)
    (k₁ : g₀ ≤ 0.000014491) (p₁ : 0.99 ≤ η)
    (g : expG - refG = η * (magneticG μ B 1 - diracG (μ.real univ) - g₀))
    (h : Channel 2 1 E (shells (dilate μ s)) P Q) (a : Regular P Q)
    (p : ∀ x, 0 < x → 0 < P x)
    (f : Channel (-3) 1 e (shells (dilate μ s)) A D) (b : Regular A D) (y : -1 < e)
    (v : K₂ + L₂ - (K₁ + L₁) = M * (e - E) + δ) :
    (K₂ + L₂ - (K₁ + L₁) ≤ 5.196 → δ < -0.620) ∧
    (3414.352 - 0.112 ≤ K₁ → K₂ ≤ 3459.748 + 0.095 →
      1022.8 - 0.2 ≤ L₁ → L₂ ≤ 982.6 + 0.2 → δ < -0.013) := by
  have z := sn_window hd
  rw [← hz] at z
  have t := tin118_transfer hB z hr hs mass i j u w
    (sn_upper_target i₁ j₁ k₁ p₁ g) h a p f b y
  constructor
  · intro q
    linarith only [q, v, t]
  intro l₁ l₂ l₃ l₄
  linarith only [l₁, l₂, l₃, l₄, v, t]

end Zitter.BoundElectron
