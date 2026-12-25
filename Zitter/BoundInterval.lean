/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSize

/-!
# A sign and an explicit two-moment error bar for the reduced g factor
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m E z g A B b L : ℝ} {P Q : ℝ → ℝ}

/-- Upper bound for the magnitude of the residual. The scale L is free,
strictly between zero and gamma - 1/2. A and B can be upper bounds on the
two moment expressions, so exact moments are unnecessary. -/
def residualCap (z L A B : ℝ) :=
  (8 / 3) * (2 * B + 4 * (1 + 1 / L) * (1 + 2 * root z) * A ^ 2 / (1 - root z)) /
    (2 * root z - 1 - 2 * L)

theorem residual_arithmetic {e M T : ℝ} (hz : 0 < z) (hu : z < 1)
    (hl : 0 < L) (hr : L < root z - 1 / 2) (ne : 0 ≤ e - root z)
    (ng : diracG z ≤ g) (le : e - root z ≤ A) (lm : M ≤ B)
    (sg : reducedShift z g e ≤ 0)
    (eq : (1 + 2 * inferred g) * (e - root z) - (inferred g - root z) = 2 * T)
    (avg : (2 * root z - 1 - 2 * L) * T ≤ 2 * M +
      4 * (1 + 1 / L) * (e - root z) / (1 - root z) * (inferred g - root z)) :
    -reducedShift z g e ≤ residualCap z L A B := by
  have hc : 0 < 2 * root z - 1 - 2 * L := by linarith
  have hp := root_pos hz hu
  have hq := sub_pos.mpr (root_lt_one hz hu)
  have a : 0 ≤ A := ne.trans le
  have q : 0 ≤ inferred g - root z := by
    rw [inferred]
    unfold diracG at ng
    linarith only [ng]
  have i : inferred g - root z ≤ (1 + 2 * root z) * A := by
    rw [reduced_scale, remainder] at sg
    linarith only [sg, mul_le_mul_of_nonneg_left le (show 0 ≤ 1 + 2 * root z by positivity)]
  have j : -reducedShift z g e ≤ 8 / 3 * T := by
    rw [reduced_scale, remainder]
    linarith only [eq, mul_nonneg q ne]
  have k := mul_le_mul le i q a
  have t := mul_le_mul_of_nonneg_left k
    (show 0 ≤ 4 * (1 + 1 / L) / (1 - root z) by positivity)
  rw [show 4 * (1 + 1 / L) / (1 - root z) * ((e - root z) * (inferred g - root z)) =
    4 * (1 + 1 / L) * (e - root z) / (1 - root z) * (inferred g - root z) by ring,
    show 4 * (1 + 1 / L) / (1 - root z) * (A * ((1 + 2 * root z) * A)) =
    4 * (1 + 1 / L) * (1 + 2 * root z) * A ^ 2 / (1 - root z) by ring] at t
  rw [residualCap, le_div_iff₀ hc]
  linarith only [mul_le_mul_of_nonneg_right j hc.le, avg, t, lm]

/-- No eigenvalue, magnetic or wavefunction calculation is required on
the right. The two moment bounds are supplied for the nuclear charge alone. -/
theorem reduced_g_interval (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hz : 0 < μ.real univ) (hs : 4 * (μ.real univ) ^ 2 < 3)
    (hm : 0 < m) (ha : -m < E) (hb : b ≠ 0)
    (h : Eigen m E (shells μ) (spinor P Q spinUp))
    (d : Regular P Q) (p : ∀ r, 0 < r → 0 < P r)
    (hl : 0 < L) (hr : L < root (μ.real univ) - 1 / 2)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ (2 * root (μ.real univ))) μ)
    (j : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ (2 * root (μ.real univ) + 1)) μ)
    (la : energyCap (μ.real univ)
      (sizeFactor m (μ.real univ) μ (2 * root (μ.real univ))) ≤ A)
    (lb : chargeCap (μ.real univ)
      (sizeFactor m (μ.real univ) μ (2 * root (μ.real univ) + 1)) ≤ B) :
    let z := μ.real univ
    let g := readout m b (shells μ) P Q
    E / m - root z ≤ A ∧
    g - diracG z ≤ 4 / 3 * (1 + 2 * root z) * A ∧
    -residualCap z L A B ≤ reducedShift z g (E / m) ∧ reducedShift z g (E / m) ≤ 0 := by
  have v := spherical_source μ
  have w := shells_above_point μ
  have hu := (subcritical hz hs).1
  have t := h.radial
  have he := t.lower_bound d hz hu ha w
  have hE := (mul_pos hm (root_pos hz hu)).trans_le he
  have u := t.below_mass d v.1 p hm
  have l := t.localized d v.1 v.2 p hE u
  have sg := (reduced_g_sign μ hz hs hm ha hb h d p).1
  have ng := (one_probe_probability μ hz hu hm ha hb h d p).2.1
  have a := t.charge_moments μ d l p hm hz hu he u i j
  have z := t.charge_virial d l hm w v.2
  have avg := t.average_control d l v.1 p hm hz hu he u w v.2 hl
  have le := a.1.trans la
  have ne : 0 ≤ E / m - root (μ.real univ) := sub_nonneg.mpr
    ((le_div_iff₀ hm).mpr (by rwa [mul_comm]))
  dsimp only
  refine ⟨le, ?_, neg_le.mpr ?_, sg⟩
  · exact (sub_nonpos.mp sg).trans (mul_le_mul_of_nonneg_left le
      (by have := root_pos hz hu; positivity))
  refine residual_arithmetic (T := 1 - root (μ.real univ) * betaMean P Q -
    (μ.real univ) * meanSpeed P Q + meanDeficit (μ.real univ) (shells μ) P Q)
    hz hu hl hr ne ng le (a.2.trans lb) sg ?_ ?_
  · rw [t.inferred_mean d l hm hb]
    linarith only [z]
  · rw [t.inferred_mean d l hm hb]
    linarith only [avg]

end Zitter.BoundElectron
