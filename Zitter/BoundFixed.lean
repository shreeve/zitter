/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundOneProbe

/-!
# Distance to the point ion with the same total charge
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m E a r : ℝ} {V P Q : ℝ → ℝ}

/-- The unmatched component at fixed charge is bounded locally by
the excess in scalar density. The comparison requires E above the
point floor and the positive sign of the upper component. -/
theorem fixed_error (ha : 0 < a) (hu : a < 1) (q : 0 ≤ Q r)
    (b : Q r ≤ ratio a * P r) :
    (1 + root a) * across a P Q r ^ 2 ≤ balance P Q r - root a * density P Q r := by
  rw [across, ← current_square_defect P Q r ha hu]
  have t := mul_le_mul_of_nonneg_right b q
  have h : 0 < 1 + root a := by have := root_pos ha hu; positivity
  unfold density balance flow
  linarith only [mul_le_mul_of_nonneg_left t h.le,
    congrArg (· * (P r * Q r)) (ratio_right a)]

theorem Radial.fixed_integral (h : Radial m E V P Q) (d : Regular P Q)
    (l : Localized P Q) (v : Source V) (p : ∀ r, 0 < r → 0 < P r)
    (hm : 0 < m) (ha : 0 < a) (hu : a < 1) (he : m * root a ≤ E) (hE : E < m) :
    IntegrableOn (fun r => across a P Q r ^ 2) (Ioi 0) ∧
    (1 + root a) * (∫ r in Ioi (0 : ℝ), across a P Q r ^ 2) ≤
      (betaMean P Q - root a) * weight P Q := by
  have w : IntegrableOn (fun r => invPower 0 r * density P Q r) (Ioi 0) := by
    simpa only [invPower, pow_zero, inv_one, one_mul] using
      (show IntegrableOn (fun r => density P Q r) (Ioi 0) from l.norm)
  have i : IntegrableOn (fun r => (1 + root a) * across a P Q r ^ 2) (Ioi 0) := by
    simpa only [invPower, pow_zero, inv_one, one_mul] using (h.integrated_defect ha hu w).1
  have hp : 0 < 1 + root a := by have := root_pos ha hu; positivity
  constructor
  · apply IntegrableOn.congr_fun (i.integrable.const_mul (1 + root a)⁻¹) _ measurableSet_Ioi
    exact fun r _ => inv_mul_cancel_left₀ hp.ne' _
  · have j := l.norm.integrable.const_mul (root a)
    have k : IntegrableOn (fun r => balance P Q r - root a * density P Q r) (Ioi 0) :=
      (h.balance_int l).integrable.sub j
    have t := setIntegral_mono_on i k measurableSet_Ioi fun r hr => by
      have e := h.compare_ratio d v p hm ha hu he hE hr
      exact fixed_error ha hu e.1 e.2
    rw [integral_const_mul, integral_sub (h.balance_int l) j, integral_const_mul,
      ← weight, ← h.mean_balance d l] at t
    exact t.trans_eq (by ring)

/-- At fixed charge the same flux can be controlled without a dipole probe. -/
theorem fixed_square {u B x : ℝ} (hm : 0 < m)
    (hb : 0 ≤ B) (hb' : B ≤ m * (1 + u + 2 * a * x)) (X Y : ℝ) :
    -(1 + 4 / 3 * x ^ 2) * X ^ 2 - 2 * B * X * Y + 3 * (m * a / 2) ^ 2 * Y ^ 2 ≤
      m ^ 2 * ((1 + u) ^ 2 + 15 / 4 * a ^ 2) * Y ^ 2 := by
  have t : (1 + u + 2 * a * x) ^ 2 ≤
      (1 + 4 / 3 * x ^ 2) * ((1 + u) ^ 2 + 3 * a ^ 2) := by
    linarith only [sq_nonneg (2 * (1 + u) * x - 3 * a)]
  have k : B ^ 2 ≤ (1 + 4 / 3 * x ^ 2) * (m ^ 2 * ((1 + u) ^ 2 + 3 * a ^ 2)) := by
    linarith only [pow_le_pow_left₀ hb hb' 2, mul_le_mul_of_nonneg_left t (sq_pos_of_pos hm).le]
  apply le_of_mul_le_mul_left _ (show 0 < 1 + 4 / 3 * x ^ 2 by positivity)
  linarith only [mul_le_mul_of_nonneg_right k (sq_nonneg Y),
    sq_nonneg ((1 + 4 / 3 * x ^ 2) * X + B * Y)]

theorem Radial.fixed_frame (h : Radial m E V P Q) (d : Regular P Q)
    (l : Localized P Q) (hm : 0 < m) (hE : 0 < E) (he : E < m)
    (ha : 0 < a) (hu : a < 1) (hg : 1 / 2 < root a)
    (v : ∀ r, 0 < r → point a r ≤ V r ∧ V r ≤ 0)
    (i : IntegrableOn (fun r => across a P Q r ^ 2) (Ioi 0)) :
    3 * (m * a / 2) ^ 2 * ((1 + ratio a ^ 2) *
      (weight P Q * (1 - fidelity P Q (ground m a) (small m a)))) ≤
      m ^ 2 * ((1 + root a) ^ 2 + 15 / 4 * a ^ 2) *
        ∫ r in Ioi (0 : ℝ), across a P Q r ^ 2 := by
  apply h.frame_estimate d l hm ha hu i
  intro R _ eq c r r' ne
  have lo : 0 ≤ mixing m E a V r := by
    unfold mixing
    linarith [(v r r').2, mul_pos hm (root_pos ha hu), div_pos ha r']
  have hi : mixing m E a V r ≤ m * (1 + root a + 2 * a * (1 / (m * r))) := by
    rw [mixing, show m * (1 + root a + 2 * a * (1 / (m * r))) =
      m * root a + m - point a r + a / r by unfold point; field_simp; ring]
    linarith [(v r r').1]
  exact flux_estimate r' ne eq hm hg (by linarith [root_sq ha hu])
    (fun X => fixed_square hm lo hi X _) (h.along_deriv ha hu c r')

end Zitter.BoundElectron
