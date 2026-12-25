/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFixed

/-!
# State fidelity from a single magnetic reading
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m E a b : ℝ} {P Q : ℝ → ℝ}

theorem fixed_arithmetic {F L N B : ℝ} (hm : 0 < m) (ha : 0 < a) (hu : a < 1)
    (hn : 0 < N)
    (lo : 3 * (m * a / 2) ^ 2 * ((1 + ratio a ^ 2) * (N * (1 - F))) ≤
      m ^ 2 * ((1 + root a) ^ 2 + 15 / 4 * a ^ 2) * L)
    (hi : (1 + root a) * L ≤ (B - root a) * N) :
    1 - F ≤ (19 - 11 * root a) / 6 * ((B - root a) / (1 - root a)) := by
  have h0 := root_pos ha hu
  have h1 : 0 < 1 + root a := by positivity
  have t := sub_pos.mpr (root_lt_one ha hu)
  have s : (1 + root a) * (1 + ratio a ^ 2) = 2 := by
    linarith only [ratio_balance ha hu]
  have u := mul_le_mul_of_nonneg_left lo h1.le
  rw [mul_left_comm, ← mul_assoc (1 + root a), s] at u
  have v := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ m ^ 2 * ((1 + root a) ^ 2 + 15 / 4 * a ^ 2) by positivity)
  have z : 6 * a ^ 2 * (1 - F) ≤ (4 * (1 + root a) ^ 2 + 15 * a ^ 2) * (B - root a) := by
    apply le_of_mul_le_mul_left _ (show 0 < m ^ 2 * N by positivity)
    linarith only [u, v]
  have e : a ^ 2 = (1 + root a) * (1 - root a) := by linarith [root_sq ha hu]
  rw [e, show 4 * (1 + root a) ^ 2 + 15 * ((1 + root a) * (1 - root a)) =
    (1 + root a) * (19 - 11 * root a) by ring] at z
  field_simp
  apply le_of_mul_le_mul_left _ h1
  linarith only [z]

/-- Fidelity with the true-charge point ion, from the uniform probe alone.
The charge, mass and spin orientation are identical in both states. Nuclear
magnetization plays no role. -/
theorem one_probe_fidelity (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hz : 0 < μ.real univ) (hs : 4 * (μ.real univ) ^ 2 < 3)
    (hm : 0 < m) (ha : -m < E) (hb : b ≠ 0)
    (h : Eigen m E (shells μ) (spinor P Q spinUp))
    (d : Regular P Q) (p : ∀ r, 0 < r → 0 < P r) :
    let z := μ.real univ
    let g := readout m b (shells μ) P Q
    let ref := spinor (ground m z) (small m z) spinUp
    let ψ := spinor P Q spinUp
    let F := waveFidelity ψ ref
    0 ≤ F ∧ F ≤ 1 ∧
    1 - F ≤ (19 - 11 * root z) / 6 * ((g - diracG z) / (2 - diracG z)) := by
  obtain ⟨hu, hg⟩ := subcritical hz hs
  have t := h.radial
  have v := spherical_source μ
  have he := t.lower_bound d hz hu ha (shells_above_point μ)
  have hE := (mul_pos hm (root_pos hz hu)).trans_le he
  have u := t.below_mass d v.1 p hm
  have l := t.localized d v.1 v.2 p hE u
  have i := t.fixed_integral d l v.1 p hm hz hu he u
  have k := t.fixed_frame d l hm hE u hz hu hg (shells_above_point μ) i.1
  have w := fixed_arithmetic hm hz hu (t.weight_pos d l) k i.2
  have g := ground_radial m hz hu
  have b' := ground_regular hm hz hu
  have r := fidelity_range t d l g b' (g.floor_localized b' hm hz hu)
  dsimp only
  rw [waveFidelity_eq]
  refine ⟨r.1, r.2, w.trans_eq (congrArg ((19 - 11 * root (μ.real univ)) / 6 * ·) ?_)⟩
  rw [t.readout_eq d l hm hb, t.magnetic_identity d l, diracG]
  have hp := sub_pos.mpr (root_lt_one hz hu)
  have hq : 0 < 2 - 2 / 3 * (1 + 2 * root (μ.real univ)) := by linarith
  rw [div_eq_div_iff hp.ne' hq.ne']
  ring

end Zitter.BoundElectron
