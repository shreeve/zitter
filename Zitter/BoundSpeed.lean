/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundComparison

/-!
# The speed limit fixed by the binding energy
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open CorrelationCircle

/-- Tangential current divided by probability on the positive x axis.
At other latitudes multiply by sin(theta). No particle paths are assumed. -/
def speed (P Q : ℝ → ℝ) (r : ℝ) : ℝ := 2 * P r * Q r / density P Q r

/-- The canonical comparison charge for a specified energy. -/
def matched (m E : ℝ) := √(1 - (E / m) ^ 2)

variable {m E a r : ℝ} {V P Q : ℝ → ℝ}

theorem matched_spec (hE : 0 < E) (he : E < m) :
    0 < matched m E ∧ matched m E < 1 ∧ E = m * root (matched m E) := by
  have hm : 0 < m := hE.trans he
  have p : 0 < E / m := by positivity
  have u : E / m < 1 := (div_lt_one hm).mpr he
  refine ⟨root_pos p u, root_lt_one p u, ?_⟩
  have e : root (matched m E) = E / m := by
    change √(1 - root (E / m) ^ 2) = _
    rw [root_sq p u, sub_sub_cancel, Real.sqrt_sq p.le]
  rw [e]
  field_simp

theorem density_positive (h : 0 < P r) (Q : ℝ → ℝ) : 0 < density P Q r :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos h) (sq_nonneg _)

theorem ratio_lt_one (ha : 0 < a) (hu : a < 1) : ratio a < 1 := by
  have := root_pos ha hu
  exact (div_lt_one (by positivity : 0 < 1 + root a)).mpr (by linarith)

theorem component_bounds (ha : 0 < a) (hu : a < 1)
    (p : 0 < P r) (q : 0 ≤ Q r) (hq : Q r ≤ ratio a * P r) :
    0 ≤ 2 * P r * Q r ∧ 2 * P r * Q r ≤ a * density P Q r ∧
    root a * density P Q r ≤ balance P Q r ∧
    (2 * P r * Q r = a * density P Q r ↔ Q r = ratio a * P r) ∧
    (root a * density P Q r = balance P Q r ↔ Q r = ratio a * P r) := by
  have h1 : a * density P Q r - 2 * P r * Q r =
      (ratio a * P r - Q r) * ((1 + root a) * P r - a * Q r) := by
    unfold density
    linear_combination -P r ^ 2 * ratio_right a + P r * Q r * ratio_left ha hu
  have h2 : balance P Q r - root a * density P Q r =
      (ratio a * P r - Q r) * ((1 + root a) * (ratio a * P r + Q r)) := by
    unfold balance density
    linear_combination -P r ^ 2 * ratio_balance ha hu
  have h3 : 0 < (1 + root a) * P r - a * Q r := by
    have t : a * Q r ≤ (1 - root a) * P r := by
      rw [← ratio_left ha hu, mul_assoc]
      exact mul_le_mul_of_nonneg_left hq ha.le
    linarith [mul_pos (root_pos ha hu) p]
  have h4 : 0 < (1 + root a) * (ratio a * P r + Q r) := by
    have := root_pos ha hu
    have := ratio_pos ha
    positivity
  refine ⟨by positivity, sub_nonneg.mp (h1.symm ▸ mul_nonneg (sub_nonneg.mpr hq) h3.le),
    sub_nonneg.mp (h2.symm ▸ mul_nonneg (sub_nonneg.mpr hq) h4.le), ?_, ?_⟩
  · rw [eq_comm, ← sub_eq_zero, h1, mul_eq_zero, or_iff_left h3.ne', sub_eq_zero, eq_comm]
  · rw [eq_comm, ← sub_eq_zero, h2, mul_eq_zero, or_iff_left h4.ne', sub_eq_zero, eq_comm]

/-- A single crossing is automatic against the Coulomb solution of the same energy.
The actual charge at infinity is not needed. -/
theorem Radial.ratio_bound (h : Radial m (m * root a) V P Q) (b : Regular P Q)
    (v : Source V) (p : ∀ s, 0 < s → 0 < P s)
    (hm : 0 < m) (ha : 0 < a) (hu : a < 1) (hr : 0 < r) :
    0 ≤ Q r ∧ Q r ≤ ratio a * P r := by
  have q := fun s hs => h.lower_nonneg b
    ((neg_lt_zero.mpr hm).trans (mul_pos hm (root_pos ha hu)))
    v.potential (fun _ ht => v.nonpos ht) p (r := s) hs
  have ho (s : ℝ) (hs : 0 < s) :
      0 ≤ P s * ground m a s + Q s * small m a s :=
    add_nonneg (mul_nonneg (p s hs).le (ground_pos m a hs).le)
      (mul_nonneg (q s hs) (mul_pos (ratio_pos ha) (ground_pos m a hs)).le)
  have e := h.compare (r := r) (ground_radial m ha hu) b (ground_regular hm ha hu) ho
  have cross (s t : ℝ) (hs : 0 < s) (hst : s ≤ t)
      (hi : m * root a - m * root a + V s - point a s < 0) :
      m * root a - m * root a + V t - point a t ≤ 0 := by
    have ht := hs.trans_le hst
    have o : -s * V s ≤ -t * V t := v.charge hs ht hst
    rw [sub_self, zero_add, point, sub_neg, lt_div_iff₀ hs] at hi
    rw [sub_self, zero_add, point, sub_nonpos, le_div_iff₀ ht]
    linarith
  refine ⟨q r hr, (mul_le_mul_iff_left₀ (ground_pos m a hr)).mp ?_⟩
  have t := e cross hr
  unfold small at t
  linarith

theorem Radial.shell_bounds (h : Radial m (m * root a) V P Q) (b : Regular P Q)
    (v : Source V) (p : ∀ s, 0 < s → 0 < P s)
    (hm : 0 < m) (ha : 0 < a) (hu : a < 1) (hr : 0 < r) :
    0 ≤ speed P Q r ∧ speed P Q r ≤ a ∧ root a * density P Q r ≤ balance P Q r ∧
    (speed P Q r = a ↔ Q r = ratio a * P r) ∧
    (root a * density P Q r = balance P Q r ↔ Q r = ratio a * P r) := by
  have q := h.ratio_bound b v p hm ha hu hr
  have d := density_positive (p r hr) Q
  have t := component_bounds ha hu (p r hr) q.1 q.2
  rw [speed, div_le_iff₀ d, div_eq_iff d.ne']
  exact ⟨div_nonneg t.1 d.le, t.2⟩

theorem Radial.speed_limit (h : Radial m E V P Q) (b : Regular P Q)
    (v : Source V) (p : ∀ s, 0 < s → 0 < P s)
    (hE : 0 < E) (he : E < m) (hr : 0 < r) :
    0 ≤ speed P Q r ∧ speed P Q r ≤ √(1 - (E / m) ^ 2) := by
  obtain ⟨ha, hu, e⟩ := matched_spec hE he
  rw [e] at h
  have t := h.shell_bounds b v p (hE.trans he) ha hu hr
  exact ⟨t.1, t.2.1⟩

/-- The full current away from the origin. Every latitude has the same radial
coefficient, with an angular factor given by the projection onto the xy plane. -/
theorem current_profile (P Q : ℝ → ℝ) {x : Position} (hx : 0 < ‖x‖) (p : 0 < P ‖x‖) :
    let j := waveCurrent (spinor P Q spinUp x)
    0 < j 0 ∧ j 1 / j 0 = -(x 1 / ‖x‖) * speed P Q ‖x‖ ∧
      j 2 / j 0 = (x 0 / ‖x‖) * speed P Q ‖x‖ ∧ j 3 = 0 := by
  have d := density_positive p Q
  have dz : 0 < radialNorm P Q ‖x‖ :=
    pos_of_mul_pos_right (by rw [radialNorm_scale P Q hx]; exact d) (sq_nonneg _)
  dsimp only
  rw [spinor, ← column, current_up]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  refine ⟨dz, ?_, ?_, trivial⟩
  · rw [← radialNorm, speed, ← radialNorm_scale P Q hx, largeWave, lowerWave]
    field_simp
  · rw [← radialNorm, speed, ← radialNorm_scale P Q hx, largeWave, lowerWave]
    field_simp

end Zitter.BoundElectron
