/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundProjection

/-!
# Fidelity from a weighted bound on the unmatched spinor component
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m E a z : ℝ} {V P Q : ℝ → ℝ}

/-- The selected comparison amplitude gives an explicit bound on distance
from the full matched spinor. -/
theorem Radial.frame_estimate {W : ℝ → ℝ} {C : ℝ} (h : Radial m E V P Q) (d : Regular P Q)
    (l : Localized P Q) (hm : 0 < m) (ha : 0 < a) (hu : a < 1)
    (i : IntegrableOn W (Ioi 0))
    (flux : ∀ R, 0 < R → m * a / 2 * R = root a → ∀ c r, 0 < r → r ≠ R →
      ∃ t, HasDerivAt (fun x => multiplier (m * a / 2) R x * along m a P Q c x ^ 2) t r ∧
        t ≤ C * W r - 3 * (m * a / 2) ^ 2 *
          (along m a P Q c r ^ 2 + across a P Q r ^ 2)) :
    3 * (m * a / 2) ^ 2 * ((1 + ratio a ^ 2) *
      (weight P Q * (1 - fidelity P Q (ground m a) (small m a)))) ≤
      C * ∫ r in Ioi (0 : ℝ), W r := by
  obtain ⟨R, c, hr, eq, zero⟩ := align_at hm ha hu P Q
  have g := ground_radial m ha hu
  have w := ground_regular hm ha hu
  have j := g.floor_localized w hm ha hu
  let D := discrepancy P Q (ground m a) (small m a) c
  have ii : IntegrableOn D (Ioi 0) := (integrated_distance h l g j c).1
  have k := i.integrable.const_mul C
  have k' := ii.integrable.const_mul (1 + ratio a ^ 2)
  have k'' := k'.const_mul (3 * (m * a / 2) ^ 2)
  let B := fun r => C * W r -
    3 * (m * a / 2) ^ 2 * ((1 + ratio a ^ 2) * D r)
  have bi : IntegrableOn B (Ioi 0) := k.sub k''
  have lim := along_limits d hm ha hu c
  have y := node_estimate hr (m * a / 2) lim.1 lim.2
    (fun _ r' => (h.along_deriv ha hu c r').differentiableAt) zero bi
  have pos : 0 ≤ ∫ r in Ioi (0 : ℝ), B r := by
    apply y
    intro r r' ne
    unfold B D
    rw [← frame_norm]
    exact flux R hr eq c r r' ne
  unfold B at pos
  rw [integral_sub k k'', integral_const_mul, integral_const_mul, integral_const_mul] at pos
  apply le_trans _ (sub_nonneg.mp pos)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (distance_to_line h d l g w j c) (by positivity)) (by positivity)

theorem Radial.project_estimate (h : Radial m E V P Q) (d : Regular P Q)
    (l : Localized P Q) (hm : 0 < m) (hE : 0 < E) (he : E ≤ m * root a)
    (ha : 0 < a) (hu : a < 1) (hg : 1 / 2 < root a) (hz : 4 * z ^ 2 < 3)
    (v : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (i : IntegrableOn (leakage m a P Q) (Ioi 0)) :
    3 * (m * a / 2) ^ 2 * ((1 + ratio a ^ 2) *
      (weight P Q * (1 - fidelity P Q (ground m a) (small m a)))) ≤
      4 * m ^ 2 * ∫ r in Ioi (0 : ℝ), leakage m a P Q r := by
  apply h.frame_estimate d l hm ha hu i
  intro R _ eq c r r' ne
  have mix := mixing_bound hm hE he ha r' (v r r')
  exact flux_comparison r' ne eq hm hg ha (by linarith [root_sq ha hu])
    hz mix.1 mix.2 (h.along_deriv ha hu c r')

theorem overlap_arithmetic {F L N H : ℝ} (hm : 0 < m) (ha : 0 < a) (hu : a < 1)
    (hn : 0 < N) (hg : 1 / 2 < root a)
    (lo : 3 * (m * a / 2) ^ 2 * ((1 + ratio a ^ 2) * (N * (1 - F))) ≤ 4 * m ^ 2 * L)
    (hi : (1 + root a) * L ≤
      a ^ 2 * N - root a * (2 * root a - 1) / (2 * m ^ 2 * a) * H) :
    1 - F ≤ 8 / 3 * (1 - (H / N / (2 * m ^ 2)) /
      (a ^ 3 / (root a * (2 * root a - 1)))) := by
  have h0 : 0 < root a := by linarith
  have h1 : 0 < 1 + root a := by positivity
  have h2 : 0 < 2 * root a - 1 := by linarith
  have s : (1 + root a) * (1 + ratio a ^ 2) = 2 := by
    linarith only [ratio_balance ha hu]
  have u := mul_le_mul_of_nonneg_left lo h1.le
  rw [mul_left_comm, ← mul_assoc (1 + root a), s] at u
  have v : 3 * a ^ 2 * (N * (1 - F)) ≤ 8 * ((1 + root a) * L) := by
    apply le_of_mul_le_mul_left _ (show 0 < m ^ 2 by positivity)
    linarith only [u]
  have t := v.trans (mul_le_mul_of_nonneg_left hi (by norm_num))
  field_simp at t ⊢
  linarith

end Zitter.BoundElectron
