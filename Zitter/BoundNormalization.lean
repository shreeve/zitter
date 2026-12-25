/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundExterior

/-!
# Normalizing a central density using the decaying endpoint
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m E z r R δ : ℝ} {P Q V : ℝ → ℝ}

theorem exterior_estimate {t D y : ℝ} (ht : 0 < t) (hr : 0 < r) (nd : 0 ≤ δ) (n : 0 ≤ D)
    (b : y ≤ 2 / r * D) (c : y ≤ (2 / r - 2 * t) * D + 4 * t * δ * majorant t r * D) :
    (-(2 * t) - (2 / r - 2 * t) * majorant (2 * t) r - 24 * t * δ / (t * r) ^ 4) * D +
      exteriorTest t δ r * y ≤ -(2 * t * (1 - 110 * δ)) * D := by
  have i := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 8 * δ / (t * r) ^ 3)
  have j := mul_le_mul_of_nonneg_left c
    (show 0 ≤ majorant (2 * t) r by unfold majorant; positivity)
  have k := mul_le_mul_of_nonneg_right (majorant_product ht hr)
    (show 0 ≤ 4 * t * δ * D by positivity)
  have e : 8 * δ / (t * r) ^ 3 * (2 / r * D) + 2 / (t * r) ^ 4 * (4 * t * δ * D) =
      24 * t * δ / (t * r) ^ 4 * D := by field_simp; ring
  unfold exteriorTest
  linarith only [i, j, k, e]

theorem Radial.exterior_step (h : Radial m E V P Q)
    (d : Regular P Q) (v : Source V) (p : ∀ r, 0 < r → 0 < P r)
    (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (he : m * root z ≤ E) (hE : E < m)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (nd : 0 ≤ δ) (bd : E / m - root z ≤ z ^ 2 * δ) (hr : 0 < r) :
    ∃ y, HasDerivAt (fun s => exteriorTest (m * z) δ s * density P Q s) y r ∧
      y ≤ -(2 * (m * z) * (1 - 110 * δ)) * density P Q r := by
  obtain ⟨q, b⟩ := h.compare_ratio d v p hm hz hu he hE hr
  have i := (frame_sign hz (p r hr) q b).1
  have j := h.tilt_control d v p hm hz hu he hE w hr
  have a := density_positive (p r hr) Q
  have k : z * density P Q r - flow P Q r ≤ 2 * z * δ * majorant (m * z) r * density P Q r := by
    apply le_of_mul_le_mul_right _ (mul_pos hz i)
    have e : 0 < majorant (m * z) r := by unfold majorant; positivity
    linarith only [mul_le_mul_of_nonneg_left (tilt_speed hz hu b) hz.le,
      mul_le_mul_of_nonneg_right j a.le,
      mul_le_mul_of_nonneg_right bd (mul_pos (mul_pos e i) a).le]
  have u : 2 * balance P Q r / r ≤ 2 / r * density P Q r := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hr]
    unfold density balance
    nlinarith
  refine ⟨_, (exterior_deriv (mul_pos hm hz) hr δ).mul (h.density_deriv hr),
    exterior_estimate (mul_pos hm hz) hr nd a.le ?_ ?_⟩
  · apply le_trans _ u
    apply sub_le_self
    have := p r hr
    unfold flow
    positivity
  · linarith only [u, mul_le_mul_of_nonneg_left k hm.le]

theorem exterior_integral {H D : ℝ → ℝ} {K : ℝ} (hr : 0 < R)
    (hi : IntegrableOn D (Ioi 0)) (nn : ∀ r, 0 < r → 0 ≤ H r)
    (step : ∀ r, 0 < r → ∃ y, HasDerivAt H y r ∧ y ≤ -K * D r) :
    K * (∫ r in Ioi R, D r) ≤ H R := by
  have a (r : ℝ) (h : 0 < r) : HasDerivAt H (deriv H r) r ∧ deriv H r ≤ -K * D r := by
    obtain ⟨_, j, k⟩ := step r h
    rw [j.deriv]
    exact ⟨j, k⟩
  have i := hi.mono_set (Ioi_subset_Ioi hr.le)
  refine le_of_tendsto ((intervalIntegral_tendsto_integral_Ioi R i tendsto_id).const_mul K) ?_
  filter_upwards [eventually_ge_atTop R] with x hx
  have j : IntegrableOn (fun s => -K * D s) (Icc R x) :=
    (hi.mono_set (show Icc R x ⊆ Ioi 0 from fun _ h => hr.trans_le h.1)).integrable.const_mul _
  have t : H x - H R ≤ ∫ s in R..x, -K * D s :=
    intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hx
      (fun s hs => (a s (hr.trans_le hs.1)).1.continuousAt.continuousWithinAt)
      (fun s hs => (a s (hr.trans hs.1)).1.hasDerivWithinAt)
      j (fun s hs => (a s (hr.trans hs.1)).2)
  rw [intervalIntegral.integral_const_mul] at t
  dsimp only [id_eq]
  linarith only [t, nn x (hr.trans_le hx)]

end Zitter.BoundElectron
