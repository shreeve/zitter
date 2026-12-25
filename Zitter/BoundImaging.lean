/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundOutward
import Zitter.BoundInference

/-!
# Imaging bounds from the magnetic response of a bound electron
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open Metric
open scoped NNReal

variable {m a E b R : ℝ} {P Q V F : ℝ → ℝ}

theorem ball_difference (P Q U W : ℝ → ℝ) (c R : ℝ) :
    (∫ x in ball (0 : Position) R, radialNorm P Q ‖x‖ - c * radialNorm U W ‖x‖) =
      4 * π * ∫ r in Ioo (0 : ℝ) R, density P Q r - c * density U W r := by
  let G := fun r => radialNorm P Q r - c * radialNorm U W r
  have e : (ball (0 : Position) R).indicator (fun x => G ‖x‖) =
      fun x => (Iio R).indicator G ‖x‖ := by
    ext x
    simp [indicator, Metric.mem_ball]
  change (∫ x in ball (0 : Position) R, G ‖x‖) = _
  rw [← integral_indicator measurableSet_ball, e, volume_radial ((Iio R).indicator G)]
  have j (r : ℝ) : r ^ 2 * (Iio R).indicator G r =
      (Iio R).indicator (fun s => s ^ 2 * G s) r := by rw [indicator_mul_right]
  simp_rw [j]
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
  refine congrArg (4 * π * ·) (setIntegral_congr_fun measurableSet_Ioo ?_)
  intro r hr
  dsimp only [G]
  rw [mul_sub, mul_left_comm _ c, radialNorm_scale _ _ hr.1, radialNorm_scale _ _ hr.1]

theorem Radial.strict_ball (h : Radial m E V P Q) (d : Regular P Q)
    (l : Localized P Q) (v : Source V) (p : ∀ r, 0 < r → 0 < P r)
    (hm : 0 < m) (ha : 0 < a) (hu : a < 1)
    (he : m * root a ≤ E) (hE : E < m)
    (ne : ¬ EqOn V (point a) (Ioi 0)) (hr : 0 < R) :
    chance (spinor P Q spinUp) (ball 0 R) <
      chance (spinor (ground m a) (small m a) spinUp) (ball 0 R) := by
  let U := density (ground m a) (small m a)
  let c := weight P Q / weight (ground m a) (small m a)
  let D := fun r => density P Q r - c * U r
  have g := ground_radial m ha hu
  have w := ground_regular hm ha hu
  have j := g.floor_localized w hm ha hu
  have n := g.weight_pos w j
  have np := h.weight_pos d l
  have i : IntegrableOn D (Ioi 0) := l.norm.integrable.sub (j.norm.integrable.const_mul c)
  have z : (∫ r in Ioi (0 : ℝ), D r) = 0 := by
    unfold D U
    rw [integral_sub l.norm (j.norm.integrable.const_mul c), integral_const_mul,
      ← weight, ← weight]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ n.ne').symm
  have t := h.strict_ratio d v p hm ha hu he hE ne c
  have y := less_inside (D := D) (U := U) hr (fun _ h' =>
    density_positive (ground_pos m a h') _) i z t
  have e := (chance_difference l j np n (ball 0 R)).2.2
  dsimp only at e
  rw [← sub_neg, e, ball_difference]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) y) (by positivity)

/-- Every finite-radius ball loses probability when any of the positive
charge moves away from the center. The magnitude of this loss is bounded
by the observed fraction of the point magnetic binding effect that is lost.
This result compares equal total charges and masses. -/
theorem every_ball (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (hm : 0 < m) (ha : -m < E) (hb : b ≠ 0)
    (h : Eigen m E (shells μ) (spinor P Q spinUp))
    (d : Regular P Q) (p : ∀ r, 0 < r → 0 < P r) (hr : 0 < R) :
    let z := μ.real univ
    let g := readout m b (shells μ) P Q
    let ref := spinor (ground m z) (small m z) spinUp
    let ψ := spinor P Q spinUp
    let loss := chance ref (ball 0 R) - chance ψ (ball 0 R)
    0 ≤ loss ∧ loss ≤ 2 * ((g - diracG z) / (2 - diracG z)) ∧
    (loss = 0 ↔ μ (Ioi 0) = 0) := by
  have q := one_probe_probability μ hz hu hm ha hb h d p
  have t := q.2.2.2.2 (ball 0 R) measurableSet_ball
  rw [abs_sub_comm] at t
  dsimp only
  by_cases zero : μ (Ioi 0) = 0
  · have v := q.2.2.2.1.mpr zero
    rw [← v, sub_self, zero_div, mul_zero] at t ⊢
    rw [abs_nonpos_iff.mp t]
    exact ⟨le_rfl, le_rfl, iff_of_true rfl zero⟩
  have ne : ¬ EqOn (shells μ) (point (μ.real univ)) (Ioi 0) :=
    fun e => zero ((shell_rigidity μ).mp ⟨_, e⟩)
  have a := h.radial
  have v := spherical_source μ
  have he := a.lower_bound d hz hu ha (shells_above_point μ)
  have hE := (mul_pos hm (root_pos hz hu)).trans_le he
  have u := a.below_mass d v.1 p hm
  have l := a.localized d v.1 v.2 p hE u
  have lt := sub_pos.mpr (a.strict_ball d l v.1 p hm hz hu he u ne hr)
  exact ⟨lt.le, (le_abs_self _).trans t, iff_of_false lt.ne' zero⟩

/-- Cartesian form of the two-probe guarantee. The magnetic dipole profile may
be independent of the positive electric source. A region can have any shape. -/
theorem magnetic_imaging (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hz : 0 < μ.real univ) (hs : 4 * (μ.real univ) ^ 2 < 3)
    (hm : 0 < m) (he : -m < E) (hb : b ≠ 0)
    (h : Eigen m E (shells μ) (spinor P Q spinUp))
    (d : Regular P Q) (p : ∀ r, 0 < r → 0 < P r)
    (fm : Measurable F) (hf : ∀ r, 0 < r → 0 ≤ F r ∧ F r ≤ 1) :
    let g := readout m b (shells μ) P Q
    let ψ := spinor P Q spinUp
    let H := hyperfine m F ψ
    let a := root (inferred g)
    let ref := spinor (ground m a) (small m a) spinUp
    4 / 3 < g ∧ g < 2 ∧ 0 ≤ H ∧ H ≤ ceiling g ∧
    readout m b (point a) (ground m a) (small m a) = g ∧
    hyperfine m (fun _ => 1) ref = ceiling g ∧
    1 - waveFidelity ψ ref ≤ 8 / 3 * (1 - H / ceiling g) ∧
    ∀ s : Set Position, MeasurableSet s →
      (chance ψ s - chance ref s) ^ 2 ≤ 8 / 3 * (1 - H / ceiling g) := by
  obtain ⟨_, _, _, l, _, lo, hi, _⟩ := spherical_hyperfine μ hz hs hm he hb h d p fm hf
  obtain ⟨_, hn, hq, _, _, t⟩ := two_probe_fidelity μ hz hs hm he hb h d p fm hf
  obtain ⟨ha, h', _, _, w, _, eq, sat, _⟩ := optimal_reference hm hb lo hi
  have hu := (subcritical ha h').1
  have g := ground_radial m ha hu
  have j := g.floor_localized w hm ha hu
  dsimp only
  rw [← waveFidelity_eq] at t
  refine ⟨lo, hi, hn, hq, eq, sat, t, ?_⟩
  exact fun s ms => (chance_estimate h.radial d l g w j s ms).trans t

end Zitter.BoundElectron
