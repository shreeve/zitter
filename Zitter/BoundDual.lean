/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCancellation

/-!
# Inferring a state from energy and magnetism together
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m E b : ℝ} {P Q : ℝ → ℝ}

/-- Combination which bounds the integrated square error at the true charge. -/
def pairedError (z g e : ℝ) : ℝ :=
  ((1 + 2 * inferred g) * (e - root z) - (inferred g - root z)) / 2

/-- Total energy and g together can give a much smaller error bar than
either shift alone. The overlap here is the Cartesian four-spinor fidelity. -/
theorem paired_fidelity (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hz : 0 < μ.real univ) (hs : 4 * (μ.real univ) ^ 2 < 3)
    (hm : 0 < m) (ha : -m < E) (hb : b ≠ 0)
    (h : Eigen m E (shells μ) (spinor P Q spinUp))
    (d : Regular P Q) (p : ∀ r, 0 < r → 0 < P r) :
    let z := μ.real univ
    let g := readout m b (shells μ) P Q
    let ref := spinor (ground m z) (small m z) spinUp
    let ψ := spinor P Q spinUp
    1 - waveFidelity ψ ref ≤
      (19 - 11 * root z) / 6 * (pairedError z g (E / m) / (1 - root z)) := by
  obtain ⟨hu, hg⟩ := subcritical hz hs
  have t := h.radial
  have v := spherical_source μ
  have w := shells_above_point μ
  have he := t.lower_bound d hz hu ha w
  have hE := (mul_pos hm (root_pos hz hu)).trans_le he
  have u := t.below_mass d v.1 p hm
  have l := t.localized d v.1 v.2 p hE u
  have i := t.fixed_integral d l v.1 p hm hz hu he u
  have k := t.fixed_frame d l hm hE u hz hu hg w i.1
  have g := t.charge_virial d l hm w v.2
  have j := t.deficit_nonneg d l v.1 p hE u w
  let z := μ.real univ
  let err := pairedError z (readout m b (shells μ) P Q) (E / m)
  have r : (1 + root z) * (∫ r in Ioi (0 : ℝ), across z P Q r ^ 2) ≤
      ((err + root z) - root z) * weight P Q := by
    rw [t.component_square d l hz hu, add_sub_cancel_right]
    apply mul_le_mul_of_nonneg_right _ (t.weight_pos d l).le
    unfold err z
    rw [pairedError, t.inferred_mean d l hm hb]
    linarith only [g, j]
  have q := fixed_arithmetic hm hz hu (t.weight_pos d l) k r
  rw [add_sub_cancel_right] at q
  dsimp only
  rw [waveFidelity_eq]
  exact q

end Zitter.BoundElectron
