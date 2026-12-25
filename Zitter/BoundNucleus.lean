/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTail

/-!
# An electronic hyperfine ceiling for any positive spherical source
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m E a b : ℝ} {P Q F : ℝ → ℝ}

theorem shells_above_point (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (r : ℝ) (hr : 0 < r) :
    point (μ.real univ) r ≤ shells μ r ∧ shells μ r ≤ 0 := by
  refine ⟨?_, (spherical_source μ).1.nonpos hr⟩
  have e : (∫ R, (max r (R : ℝ))⁻¹ ∂μ) ≤ ∫ _ : ℝ≥0, r⁻¹ ∂μ :=
    integral_mono (shell_int μ hr) (integrable_const _)
      (fun R => inv_anti₀ hr (le_max_left _ _))
  rw [integral_const, smul_eq_mul] at e
  rw [point, shells, neg_div, neg_le_neg_iff, div_eq_mul_inv]
  exact e

theorem subcritical (ha : 0 < a) (hz : 4 * a ^ 2 < 3) :
    a < 1 ∧ 1 / 2 < root a := by
  have hu : a < 1 := by nlinarith
  exact ⟨hu, by nlinarith [root_pos ha hu, root_sq ha hu]⟩

/-- This domain covers Z = 1 through 118 throughout a broad range of alpha. -/
theorem atomic_range {Z α : ℝ} (hz : 0 < Z) (h : Z ≤ 118)
    (ha : 0 < α) (hu : α ≤ 1 / 137) :
    0 < Z * α ∧ 4 * (Z * α) ^ 2 < 3 := by
  have t := mul_le_mul h hu ha.le (by norm_num)
  exact ⟨by positivity, by nlinarith [pow_le_pow_left₀ (mul_pos hz ha).le t 2]⟩

/-- A bound for *two different* magnetic couplings. The input is a finite
nonnegative distribution of spherical electric shells with total coupling
0 < Z alpha < sqrt(3)/2. Supply the upper nodeless sign and regular boundary
conditions for a Cartesian solution above -m. Normalizability, least energy,
energy range, magnetic range and finiteness of the point interaction all follow.

The magnetic distribution can differ from the electric one. It is only required
that its relative radial factor be measurable and between zero and one. -/
theorem spherical_hyperfine (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hz : 0 < μ.real univ) (hs : 4 * (μ.real univ) ^ 2 < 3)
    (hm : 0 < m) (ha : -m < E) (hb : b ≠ 0)
    (h : Eigen m E (shells μ) (spinor P Q spinUp))
    (d : Regular P Q) (p : ∀ r, 0 < r → 0 < P r)
    (fm : Measurable F) (hf : ∀ r, 0 < r → 0 ≤ F r ∧ F r ≤ 1) :
    let g := readout m b (shells μ) P Q
    let ψ := spinor P Q spinUp
    IsLeast (levels m (shells μ)) E ∧ m / 2 < E ∧ E < m ∧ Localized P Q ∧
    0 < probability ψ ∧ 4 / 3 < g ∧ g < 2 ∧
    Integrable (dipoleDensity (fun _ => 1) ψ) ∧ Integrable (dipoleDensity F ψ) ∧
    0 ≤ hyperfine m F ψ ∧ hyperfine m F ψ ≤ hyperfine m (fun _ => 1) ψ ∧
    hyperfine m (fun _ => 1) ψ ≤ ceiling g ∧
    (hyperfine m (fun _ => 1) ψ = ceiling g ↔
      EqOn (shells μ) (point (root (inferred g))) (Ioi 0)) := by
  have a := h.radial
  have v := (spherical_source μ).1
  have c := (spherical_source μ).2
  have t := subcritical hz hs
  have fl := a.lower_bound d hz t.1 ha (shells_above_point μ)
  have lo : m / 2 < E := by linarith [mul_lt_mul_of_pos_left t.2 hm]
  have hE : 0 < E := by linarith
  have he := a.below_mass d v p hm
  have l := a.localized d v c p hE he
  have w := (energy_magnetism_size h d l v p hE he hb).1
  have hg : 4 / 3 < readout m b (shells μ) P Q := by
    have q : 1 / 2 < E / m := (lt_div_iff₀ hm).mpr (by linarith)
    linarith
  have prob : 0 < probability (spinor P Q spinUp) := by
    rw [(probability_eq P Q).1]
    exact mul_pos (by positivity) (a.weight_pos d l)
  have g := zeeman_hyperfine h d l v c (shells_vanish μ) p hE he hb hg fm hf
  have hi : 1 / 2 < betaMean P Q := by
    rw [← a.inferred_mean d l hm hb, inferred]
    linarith
  have j := a.point_probe (a.inverse_int d l hm p (a.flow_order d v c p hE he).2 hi le_rfl)
  exact ⟨a.least_nodeless d v p hE he, lo, he, l, prob, hg, g.1, j.1, g.2⟩

theorem shells_atom (a : ℝ) (ha : 0 < a) :
    EqOn (shells (ENNReal.ofReal a • Measure.dirac (0 : ℝ≥0))) (point a) (Ioi 0) := by
  intro r hr
  change 0 < r at hr
  simp [shells, point, max_eq_left hr.le, integral_smul_measure,
      ENNReal.toReal_ofReal ha.le, div_eq_mul_inv]

end Zitter.BoundElectron
