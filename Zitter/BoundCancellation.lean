/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundRemainder

/-!
# A sign theorem for the conventional reduced g factor
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m E b : ℝ} {P Q : ℝ → ℝ}

/-- A nonperturbative lower bound on the amount by which the energy
subtraction exceeds the static magnetic shift. Only observable quantities
and the charge appear on the right. -/
theorem cancellation_bound (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hz : 0 < μ.real univ) (hs : 4 * (μ.real univ) ^ 2 < 3)
    (hm : 0 < m) (ha : -m < E) (hb : b ≠ 0)
    (h : Eigen m E (shells μ) (spinor P Q spinUp))
    (d : Regular P Q) (p : ∀ r, 0 < r → 0 < P r) :
    let z := μ.real univ
    let g := readout m b (shells μ) P Q
    let u := inferred g
    (2 * root z - 1) * (u - root z) ^ 2 + (1 + 2 * root z) * (z - root u) ^ 2 ≤
      -(3 / 4) * (1 + 2 * u) * reducedShift z g (E / m) := by
  obtain ⟨hu, hg⟩ := subcritical hz hs
  have t := h.radial
  have v := spherical_source μ
  have w := shells_above_point μ
  have he := t.lower_bound d hz hu ha w
  have hE := (mul_pos hm (root_pos hz hu)).trans_le he
  have u := t.below_mass d v.1 p hm
  have l := t.localized d v.1 v.2 p hE u
  have b₁ := t.beta_lt_one d l p
  have j := (energy_magnetism_size h d l v.1 p hE u hb).1
  have b₀ : 0 < betaMean P Q := by
    rw [← t.inferred_mean d l hm hb, inferred]
    linarith [div_pos hE hm]
  have s := t.mean_speed_bound d l b₀ b₁
  have x := t.deficit_nonneg d l v.1 p hE u w
  have eq := t.remainder_identity d l hm hz hu b₀ b₁ w v.2
  dsimp only at eq ⊢
  rw [reduced_scale, t.inferred_mean d l hm hb]
  linarith only [eq, mul_nonneg (by linarith : 0 ≤ 1 + 2 * root (μ.real univ))
    (add_nonneg (mul_nonneg hz.le (sub_nonneg.mpr s)) x)]

/-- Static finite-size shifts of the 1s electron. For a point charge both
shifts vanish. For every positive spherical source with charge at positive
radius the conventional energy subtraction strictly overshoots. -/
theorem reduced_g_sign (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hz : 0 < μ.real univ) (hs : 4 * (μ.real univ) ^ 2 < 3)
    (hm : 0 < m) (ha : -m < E) (hb : b ≠ 0)
    (h : Eigen m E (shells μ) (spinor P Q spinUp))
    (d : Regular P Q) (p : ∀ r, 0 < r → 0 < P r) :
    let z := μ.real univ
    let g := readout m b (shells μ) P Q
    let Δ := E / m - root z
    let δ := g - diracG z
    reducedShift z g (E / m) ≤ 0 ∧
    (reducedShift z g (E / m) = 0 ↔ μ (Ioi 0) = 0) ∧
    (μ (Ioi 0) = 0 → Δ = 0 ∧ δ = 0) ∧
    (μ (Ioi 0) ≠ 0 → 0 < Δ ∧ 4 / 3 * Δ < δ ∧ δ < 4 / 3 * (1 + 2 * root z) * Δ) := by
  obtain ⟨hu, hg⟩ := subcritical hz hs
  have t := h.radial
  have v := spherical_source μ
  have w := shells_above_point μ
  have he := t.lower_bound d hz hu ha w
  have hE := (mul_pos hm (root_pos hz hu)).trans_le he
  have u := t.below_mass d v.1 p hm
  have l := t.localized d v.1 v.2 p hE u
  dsimp only
  by_cases pointMass : μ (Ioi 0) = 0
  · have ep := shells_supported_zero μ pointMass
    have i := t.energy_of_point d p hE u v.1 hz hu ep
    have j := t.point_readout d v.1 p hE u hz hu ep hb
    rw [show E / m = root (μ.real univ) by rw [i, mul_div_cancel_left₀ _ hm.ne'], j]
    simp [reducedShift, pointMass]
  have k := (shell_rigidity μ).not.mpr pointMass
  have gt := t.strict_floor d hm hz hu ha w (by
    by_contra! eq
    exact k ⟨_, fun r hr => eq r hr⟩)
  have x : root (μ.real univ) < E / m := (lt_div_iff₀ hm).mpr (by rwa [mul_comm])
  have j := energy_magnetism_size h d l v.1 p hE u hb
  have a := j.1.lt_of_ne (j.2.2.1.not.mpr (fun e => k ⟨_, e⟩))
  have y : root (μ.real univ) < inferred (readout m b (shells μ) P Q) := by
    rw [inferred]
    linarith
  have i := cancellation_bound μ hz hs hm ha hb h d p
  dsimp only at i
  have f := lt_of_lt_of_le (add_pos_of_pos_of_nonneg
    (mul_pos (by linarith : 0 < 2 * root (μ.real univ) - 1) (sq_pos_of_pos (sub_pos.mpr y)))
    (mul_nonneg (by linarith : 0 ≤ 1 + 2 * root (μ.real univ)) (sq_nonneg _))) i
  have r : reducedShift (μ.real univ) (readout m b (shells μ) P Q) (E / m) < 0 := by
    by_contra! hn
    exact f.not_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)) hn)
  refine ⟨r.le, iff_of_false r.ne pointMass, fun z => (pointMass z).elim,
    fun _ => ⟨sub_pos.mpr x, ?_, ?_⟩⟩
  · unfold diracG
    linarith
  · exact sub_neg.mp r

end Zitter.BoundElectron
