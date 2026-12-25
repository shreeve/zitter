/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSpeed

/-!
# Saturation on even one shell singles out the point-charge potential
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m E a r : ℝ} {V P Q : ℝ → ℝ}

/-- A nonnegative differentiable function whose derivative changes from nonnegative
to nonpositive at most once has no interior zero unless it vanishes throughout. -/
theorem peak_rigidity {H D : ℝ → ℝ} (hd : ∀ s, 0 < s → HasDerivAt H (D s) s)
    (hn : ∀ s, 0 < s → 0 ≤ H s)
    (ho : ∀ s t, 0 < s → s ≤ t → D s ≤ 0 → D t ≤ 0)
    (hi : ∀ s t, 0 < s → s ≤ t → 0 ≤ D t → 0 ≤ D s)
    (hr : 0 < r) (hz : H r = 0) : ∀ s, 0 < s → D s = 0 := by
  have lm (t : ℝ) (ht : 0 < t) (e : H t = 0) : D t = 0 := by
    have minH : IsLocalMin H t := by
      filter_upwards [lt_mem_nhds ht] with u hu
      exact e.le.trans (hn u hu)
    exact minH.hasDerivAt_eq_zero (hd t ht)
  have z := lm r hr hz
  have inc : MonotoneOn H (Ioc 0 r) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
      (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht).1).hasDerivWithinAt)
      (fun t ht => hi t r (interior_subset ht).1 (interior_subset ht).2 z.ge)
  have dec := downstream hr hd (fun t ht => ho r t hr ht z.le)
  intro t ht
  apply lm t ht
  apply le_antisymm _ (hn t ht)
  rcases le_total t r with htr | hrt
  · exact (inc ⟨ht, htr⟩ ⟨hr, le_rfl⟩ htr).trans hz.le
  · exact (dec (mem_Ici.mpr le_rfl) hrt hrt).trans hz.le

/-- Equality anywhere forces equality of the potentials everywhere off the origin. -/
theorem Radial.ratio_at_iff (h : Radial m (m * root a) V P Q) (b : Regular P Q)
    (v : Source V) (p : ∀ s, 0 < s → 0 < P s)
    (hm : 0 < m) (ha : 0 < a) (hu : a < 1) (hr : 0 < r) :
    Q r = ratio a * P r ↔ EqOn V (point a) (Ioi 0) := by
  constructor
  · intro e
    let J (s : ℝ) := P s * small m a s - Q s * ground m a s
    let L (s : ℝ) := P s * ground m a s + Q s * small m a s
    have d (s : ℝ) (hs : 0 < s) :
        HasDerivAt J ((V s - point a s) * L s) s := by
      simpa only [J, L, sub_self, zero_add] using h.wronskian (ground_radial m ha hu) hs
    have z : J r = 0 := by
      unfold J
      rw [e, small]
      ring
    have j (s : ℝ) (hs : 0 < s) : 0 ≤ J s := by
      have t := (h.ratio_bound b v p hm ha hu hs).2
      unfold J small
      linarith [mul_le_mul_of_nonneg_right t (ground_pos m a hs).le]
    have l (s : ℝ) (hs : 0 < s) : 0 < L s :=
      add_pos_of_pos_of_nonneg (mul_pos (p s hs) (ground_pos m a hs))
        (mul_nonneg (h.ratio_bound b v p hm ha hu hs).1
          (mul_pos (ratio_pos ha) (ground_pos m a hs)).le)
    have left (s : ℝ) (hs : 0 < s) :
        (V s - point a s) * L s ≤ 0 ↔ a ≤ -s * V s := by
      rw [← not_lt, mul_pos_iff_of_pos_right (l s hs), not_lt, sub_nonpos,
        point, le_div_iff₀ hs]
      constructor <;> intro hh <;> linarith
    have right (s : ℝ) (hs : 0 < s) :
        0 ≤ (V s - point a s) * L s ↔ -s * V s ≤ a := by
      rw [mul_nonneg_iff_of_pos_right (l s hs), sub_nonneg, point, div_le_iff₀ hs]
      constructor <;> intro hh <;> linarith
    have t := peak_rigidity d j
      (fun s t hs st hh => (left t (hs.trans_le st)).2
        (((left s hs).1 hh).trans (v.charge hs (hs.trans_le st) st)))
      (fun s t hs st hh => (right s hs).2
        ((v.charge hs (hs.trans_le st) st).trans ((right t (hs.trans_le st)).1 hh))) hr z
    intro s hs
    exact sub_eq_zero.mp ((mul_eq_zero.mp (t s hs)).resolve_right (l s hs).ne')
  · intro ep
    have bound (s : ℝ) (hs : 0 < s) : point a s ≤ V s ∧ V s ≤ 0 := by
      rw [ep hs]
      exact point_bounds ha s hs
    exact ((h.floor_rigidity b ha hu
      ((neg_lt_zero.mpr hm).trans (mul_pos hm (root_pos ha hu))) bound le_rfl).2 r hr).1

/-- The sharp local current bound. Saturating it at any single positive radius
forces the exact Coulomb potential at every positive radius, with the charge
determined by E/m. The converse is included. -/
theorem Radial.local_test (h : Radial m E V P Q) (b : Regular P Q)
    (v : Source V) (p : ∀ s, 0 < s → 0 < P s)
    (hE : 0 < E) (he : E < m) (hr : 0 < r) :
    0 ≤ speed P Q r ∧ speed P Q r ≤ matched m E ∧
    (speed P Q r = matched m E ↔ EqOn V (point (matched m E)) (Ioi 0)) := by
  obtain ⟨ha, hu, e⟩ := matched_spec hE he
  rw [e] at h
  have t := h.shell_bounds b v p (hE.trans he) ha hu hr
  exact ⟨t.1, t.2.1, t.2.2.2.1.trans (h.ratio_at_iff b v p (hE.trans he) ha hu hr)⟩

theorem ground_speed (hm : 0 < m) (ha : 0 < a) (hu : a < 1) (hr : 0 < r) :
    speed (ground m a) (small m a) r = a := by
  have h := ground_radial m ha hu
  have b := ground_regular hm ha hu
  exact (h.shell_bounds b (source_point ha)
    (fun _ ht => ground_pos m a ht) hm ha hu hr).2.2.2.1.mpr rfl

end Zitter.BoundElectron
