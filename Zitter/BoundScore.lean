/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundDetectors

/-!
# Single crossing of the normalized radial probability densities
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m a E r : ℝ} {P Q V : ℝ → ℝ}

theorem zero_average_crossing {f : ℝ → ℝ} (i : IntegrableOn f (Ioi 0))
    (z : (∫ r in Ioi (0 : ℝ), f r) = 0) (c : ∀ r, 0 < r → ContinuousAt f r) :
    ∃ R, 0 < R ∧ f R = 0 := by
  by_cases v : ∀ r, 0 < r → 0 ≤ f r
  · exact ⟨1, one_pos, zero_on_ray i v c z 1 one_pos⟩
  by_cases w : ∀ r, 0 < r → f r ≤ 0
  · have eq := zero_on_ray i.neg (fun r h => neg_nonneg.mpr (w r h))
      (fun _ h => (c _ h).neg) (by simp only [Pi.neg_apply, integral_neg, z, neg_zero]) 1 one_pos
    exact ⟨1, one_pos, neg_eq_zero.mp eq⟩
  push Not at v w
  obtain ⟨x, u, l⟩ := v
  obtain ⟨y, t, k⟩ := w
  have c' : ContinuousOn f (Ioi 0) := fun r hr => (c r hr).continuousWithinAt
  obtain ⟨r, hr, eq⟩ := isPreconnected_Ioi.intermediate_value u t c'
    (show (0 : ℝ) ∈ Icc (f x) (f y) from ⟨l.le, k.le⟩)
  exact ⟨r, hr, eq⟩

/-- At fixed nuclear charge the wave is everywhere slower in current per
probability than the point ion. A comparison at fixed E works as well. -/
theorem Radial.compare_ratio (h : Radial m E V P Q) (d : Regular P Q)
    (v : Source V) (p : ∀ r, 0 < r → 0 < P r)
    (hm : 0 < m) (ha : 0 < a) (hu : a < 1)
    (he : m * root a ≤ E) (hE : E < m) (hr : 0 < r) :
    0 ≤ Q r ∧ Q r ≤ ratio a * P r := by
  have pos := (mul_pos hm (root_pos ha hu)).trans_le he
  obtain ⟨hl, w, e⟩ := matched_spec pos hE
  rw [e] at h he
  have q := h.ratio_bound d v p hm hl w hr
  have y := (mul_le_mul_iff_right₀ hm).mp he
  have s : matched m E ≤ a := by
    nlinarith [root_sq hl w, root_sq ha hu, root_pos ha hu]
  have t : ratio (matched m E) ≤ ratio a :=
    div_le_div₀ ha.le s (by have := root_pos ha hu; positivity) (by linarith)
  exact ⟨q.1, q.2.trans (mul_le_mul_of_nonneg_right t (p r hr).le)⟩

/-- The mismatch of logarithmic derivatives is nonnegative. The local excess
of the scalar density also controls its magnitude. -/
theorem score_control (hm : 0 < m) (ha : 0 < a) (hu : a < 1)
    (hr : 0 < r) (p : 0 < P r) (q : 0 ≤ Q r) (hq : Q r ≤ ratio a * P r) :
    let X := 2 * (balance P Q r - root a * density P Q r) / r +
      2 * m * (a * density P Q r - flow P Q r)
    let Y := (balance P Q r - root a * density P Q r) / (1 - root a)
    0 ≤ X ∧ 0 ≤ Y ∧ r * X ≤ (2 - 2 * root a + 2 * m * a * r) * Y := by
  have hh := component_bounds ha hu p q hq
  have l := sub_nonneg.mpr hh.2.2.1
  have o : 0 ≤ a * density P Q r - flow P Q r := sub_nonneg.mpr hh.2.1
  have e := sub_pos.mpr (root_lt_one ha hu)
  refine ⟨by positivity, div_nonneg l e.le, ?_⟩
  have b : a * Q r ≤ (1 - root a) * P r := by
    rw [← ratio_left ha hu, mul_assoc]
    exact mul_le_mul_of_nonneg_left hq ha.le
  have j : (1 - root a) * (a * density P Q r - flow P Q r) ≤
      a * (balance P Q r - root a * density P Q r) := by
    unfold density balance flow
    linarith only [mul_le_mul_of_nonneg_right b q]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left j (mul_pos hm hr).le]

/-- A first order scalar transport equation, with X the excess. For
D = density - c * pointDensity the same equation holds for every c. -/
theorem Radial.score_equation (h : Radial m E V P Q) (ha : 0 < a) (hu : a < 1)
    (c : ℝ) (hr : 0 < r) :
    let U := density (ground m a) (small m a)
    let D := fun x => density P Q x - c * U x
    let X := 2 * (balance P Q r - root a * density P Q r) / r +
      2 * m * (a * density P Q r - flow P Q r)
    HasDerivAt D ((2 * root a / r - 2 * m * a) * D r + X) r := by
  have w := angular_match (ground m a) (small m a) r ha hu rfl
  refine ((h.density_deriv hr).sub (((ground_radial m ha hu).density_deriv hr).const_mul
    c)).congr_deriv ?_
  rw [w.1, w.2]
  ring

end Zitter.BoundElectron
