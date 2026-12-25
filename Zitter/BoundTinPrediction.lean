/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundChannelMinimum

/-!
# A static prediction for tin with no state or radius supplied
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B E G u v t : ℝ} {μ ν ω : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω]

variable {M R d s expG refG g₀ η : ℝ}

/-- The dimensionless fine-structure interval between the two lowest
levels with upper orbital angular momentum k ≥ 1. The sign convention
is energy of j = k+1/2 minus energy of j = k-1/2. -/
def spinOrbitGap (μ : Measure ℝ≥0) (k : ℝ) :=
  channelEnergy μ (-(k + 1)) - channelEnergy μ k

/-- No wavefunction or spectral parameter is assumed. Lengths in μ
are in reduced electron Compton units. The only nuclear shape hypothesis
beyond spherical positive charge is V26 ≥ 0.88. -/
theorem tin118_prediction (hB : B ≠ 0)
    (hd : d ∈ Icc 137.035999 137.036001) (hz : μ.real univ = 50 / d)
    (hr : 0 < R) (hs : s ∈ Ioc 0 206.77) (mass : 105658 ≤ M)
    (i : Integrable (fun x : ℝ≥0 => (x : ℝ) ^ 2) μ)
    (j : Integrable (fun x : ℝ≥0 => (x : ℝ) ^ 6) μ)
    (u : (∫ x : ℝ≥0, (x : ℝ) ^ 2 ∂μ) = μ.real univ * R ^ 2)
    (w : (∫ x : ℝ≥0, (x : ℝ) ^ 6 ∂μ) ≤ μ.real univ * (R / 0.88) ^ 6)
    (i₁ : expG ≤ 1.9105620599) (j₁ : 1.910561942 ≤ refG)
    (k₁ : g₀ ≤ 0.000014491) (p₁ : 0.99 ≤ η)
    (g : expG - refG = η * (magneticG μ B 1 - diracG (μ.real univ) - g₀)) :
    5.816 < M * spinOrbitGap (dilate μ s) 2 := by
  have y := sn_window hd
  rw [← hz] at y
  have z : 0 < (dilate μ s).real univ := by rw [dilate_total]; linarith only [y.1]
  have q : (dilate μ s).real univ < 1 := by rw [dilate_total]; linarith only [y.2]
  obtain ⟨_, _, P, Q, h, a, l, _⟩ := channel_minimum (dilate μ s)
    (k := 2) (by norm_num) z q
  obtain ⟨_, e, A, D, f, b, _⟩ := channel_minimum (dilate μ s)
    (k := -3) (by norm_num) z q
  rw [spinOrbitGap, show -((2 : ℝ) + 1) = -3 by norm_num]
  exact tin118_transfer hB y hr hs mass i j u w (sn_upper_target i₁ j₁ k₁ p₁ g)
    h a (fun x hx => (l x hx).1) f b (by linarith only [e.1])

theorem tin118_sixth (mass : 105658 ≤ M)
    (hz : μ.real univ ∈ Icc 0.3648676 0.3648677)
    (i : Integrable (fun x : ℝ≥0 => (x : ℝ) ^ 6) μ)
    (j : (∫ x : ℝ≥0, (x : ℝ) ^ 6 ∂μ) ≤ μ.real univ * 2.9 ^ 6) :
    5.832 < M * spinOrbitGap μ 2 := by
  have z : 0 < μ.real univ := by linarith only [hz.1]
  have q : μ.real univ < 1 := by linarith only [hz.2]
  obtain ⟨_, _, P, Q, h, a, l, _⟩ := channel_minimum μ (k := 2) (by norm_num) z q
  obtain ⟨_, e, A, D, f, b, _⟩ := channel_minimum μ (k := -3) (by norm_num) z q
  rw [spinOrbitGap, show -((2 : ℝ) + 1) = -3 by norm_num]
  exact tin_d_splitting mass hz i j h a (fun x hx => (l x hx).1) f b
    (by linarith only [e.1])

end Zitter.BoundElectron
