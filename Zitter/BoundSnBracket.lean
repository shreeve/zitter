/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundInnerLaw
import Zitter.BoundSnRadius

/-!
# An upper bound on the tin radius from the electron and a dimensionless shape ratio
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B E G u v t : ℝ} {μ ν ω : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω]

variable {R d c expG refG g₀ η : ℝ}

theorem sn_upper_target {g : ℝ} (e : expG ≤ 1.9105620599) (t : 1.910561942 ≤ refG)
    (b : g₀ ≤ 0.000014491) (p : 0.99 ≤ η)
    (h : expG - refG = η * (g - g₀)) : g ≤ 0.0000147 := by
  by_contra! k
  have w : 0.000000209 < g - g₀ := by linarith only [k, b]
  linarith only [h, e, t, mul_le_mul p w.le (by norm_num) (by linarith only [p])]

theorem sn_capped (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hB : B ≠ 0)
    (hz : μ.real univ ∈ Icc 0.3648676 0.3648677)
    (h : magneticG μ B 1 - diracG (μ.real univ) ≤ 0.0000147) :
    0.356 * (∫ x : ℝ≥0, min 0.025 (x : ℝ) ^ 2 ∂μ) ≤ 3 / 2 * 0.0000147 := by
  have p : 0 < μ.real univ := by linarith only [hz.1]
  have q : μ.real univ < 1 := by linarith only [hz.2]
  have f := orbital_spec μ one_pos p q
  have i := (energy_magnetism_size f.cartesian f.regular f.localized f.source f.pos
    f.energy f.bound hB).1
  have j := h
  rw [magnetic_derivative μ one_pos p q hB, (mass_derivative μ one_pos p q).deriv, diracG] at j
  rw [magneticG, diracG] at h
  rw [div_one] at i
  have l := f.sn_inner_law hz (by linarith only [i,h]) (by linarith only [j])
  have k := capped_magnetism μ one_pos p q hB (by norm_num : (0 : ℝ) < 0.025)
  refine (mul_le_mul_of_nonneg_right l (integral_nonneg fun x => sq_nonneg _)).trans
    (k.trans ?_)
  rw [mul_one]
  exact mul_le_mul_of_nonneg_left (by rwa [magneticG, diracG]) (by norm_num)

/-- Lengths in reduced electron Compton units. The sixth-root charge
radius is at most R/0.88, where R is the rms radius. No dimensional
nuclear size bound enters this theorem. -/
theorem sn_shape_radius (hB : B ≠ 0) (hz : μ.real univ ∈ Icc 0.3648676 0.3648677)
    (i : Integrable (fun x : ℝ≥0 => (x : ℝ) ^ 2) μ)
    (j : Integrable (fun x : ℝ≥0 => (x : ℝ) ^ 6) μ)
    (u : (∫ x : ℝ≥0, (x : ℝ) ^ 2 ∂μ) = μ.real univ * R ^ 2)
    (w : (∫ x : ℝ≥0, (x : ℝ) ^ 6 ∂μ) ≤ μ.real univ * (R / 0.88) ^ 6)
    (h : magneticG μ B 1 - diracG (μ.real univ) ≤ 0.0000147) : R < 0.0132 := by
  by_contra! l
  have k := capped_moment (by norm_num : (0 : ℝ) < 0.025) (by norm_num) l
    (by norm_num) i j u w
  linarith only [k, sn_capped μ hB hz h, hz.1]

/-- The reference and g values here are hard intervals for a conditional
check. The shape bound V26 ≥ 0.88 is a separate physical input. The lower
bound only uses the second moment and the magnetic lower limit. -/
theorem tin118_bracket (hB : B ≠ 0)
    (hd : d ∈ Icc 137.035999 137.036001) (hz : μ.real univ = 50 / d)
    (hc : c ∈ Icc 386.15 386.2) (hr : 0 < R)
    (i : Integrable (fun x : ℝ≥0 => (x : ℝ) ^ 2) μ)
    (j : Integrable (fun x : ℝ≥0 => (x : ℝ) ^ 6) μ)
    (u : (∫ x : ℝ≥0, (x : ℝ) ^ 2 ∂μ) = μ.real univ * R ^ 2)
    (w : (∫ x : ℝ≥0, (x : ℝ) ^ 6 ∂μ) ≤ μ.real univ * (R / 0.88) ^ 6)
    (e : expG ∈ Icc 1.9105620581 1.9105620599) (t : refG ∈ Icc 1.910561942 1.910562008)
    (b : g₀ ∈ Icc 0.000014489 0.000014491) (p : η ∈ Icc 0.99 1)
    (h : expG - refG = η * (magneticG μ B 1 - diracG (μ.real univ) - g₀)) :
    c * R ∈ Ioo 4.638 5.1 := by
  have v := sn_window hd
  rw [← hz] at v
  have k := sn_shape_radius hB v i j u w (sn_upper_target e.2 t.1 b.2 p.1 h)
  have a := (tin118_radius μ hB hd hz i hc.1 b.1 (by linarith only [p.1]) p.2 h).1 e.1 t.2
  rw [u] at a
  have cp : 0 < c := by linarith only [hc.1]
  refine ⟨?_, lt_of_le_of_lt (mul_le_mul hc.2 k.le hr.le (by norm_num)) (by norm_num)⟩
  rw [mul_comm, ← div_lt_iff₀ cp]
  by_contra! y
  exact a.not_ge (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le y 2) measureReal_nonneg)

end Zitter.BoundElectron
