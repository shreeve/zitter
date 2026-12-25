/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCenter

/-!
# A pointwise density estimate requiring no nuclear shape
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m E z R r δ x C A : ℝ} {P Q V : ℝ → ℝ}

/-- Logarithmic decrease of the spatial density. This comparison only
needs the differential inequality from the radial equation. -/
theorem radial_slope {U : ℝ → ℝ} (hR : 0 < R) (n : ∀ r, 0 < r → 0 ≤ U r)
    (a : 0 ≤ A) (step : ∀ r, 0 < r →
      ∃ y, HasDerivAt U y r ∧ y ≤ 0 ∧ (R ≤ r → -A * U r ≤ y)) (hr : 0 < r) :
    U R * (1 - A * r) ≤ U r := by
  have d (t : ℝ) (ht : 0 < t) : HasDerivAt U (deriv U t) t ∧ deriv U t ≤ 0 ∧
      (R ≤ t → -A * U t ≤ deriv U t) := by
    obtain ⟨y, u, v⟩ := step t ht
    rw [u.deriv]
    exact ⟨u, v⟩
  have dec : AntitoneOn U (Ioi 0) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Ioi _) (fun _ h => (d _ h).1.continuousAt.continuousWithinAt)
    (fun _ h => (d _ (interior_subset h)).1.hasDerivWithinAt)
    (fun _ h => (d _ (interior_subset h)).2.1)
  rcases le_total r R with i|i
  · exact (mul_le_of_le_one_right (n R hR) (by linarith [mul_nonneg a hr.le])).trans
      (dec hr hR i)
  have hd (s : ℝ) (hs : R ≤ s) : HasDerivAt (fun s => U s + A * U R * s)
      (deriv U s + A * U R) s := by
    simpa only [mul_one] using (d s (hR.trans_le hs)).1.fun_add
      ((hasDerivAt_id' s).const_mul (A * U R))
  have inc : MonotoneOn (fun s => U s + A * U R * s) (Ici R) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun _ hs => (hd _ hs).continuousAt.continuousWithinAt)
      (fun _ hs => (hd _ (interior_subset hs)).hasDerivWithinAt) ?_
    intro s hs
    have t : R ≤ s := interior_subset hs
    have k := hR.trans_le t
    linarith only [(d s k).2.2 t, mul_le_mul_of_nonneg_left (dec hR k t) a]
  linarith only [inc (mem_Ici.mpr le_rfl) i i,
    mul_nonneg (mul_nonneg a (n R hR)) hR.le]

theorem Radial.spatial_step (h : Radial m E V P Q)
    (d : Regular P Q) (v : Source V) (p : ∀ r, 0 < r → 0 < P r)
    (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (he : m * root z ≤ E) (hE : E < m)
    (hR : 0 < R) (a : 2 * (1 - root z) / R + 2 * m * z ≤ A) (hr : 0 < r) :
    ∃ y, HasDerivAt (fun s => density P Q s / s ^ 2) y r ∧ y ≤ 0 ∧
      (R ≤ r → -A * (density P Q r / r ^ 2) ≤ y) := by
  have u : HasDerivAt (fun s => density P Q s / s ^ 2)
      (2 * (balance P Q r - density P Q r - m * r * flow P Q r) / r ^ 3) r := by
    refine ((h.density_deriv hr).fun_div ((hasDerivAt_id' r).pow 2)
      (pow_ne_zero _ hr.ne')).congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  obtain ⟨q, b⟩ := h.compare_ratio d v p hm hz hu he hE hr
  have j := component_bounds hz hu (p r hr) q b
  refine ⟨_, u, div_nonpos_of_nonpos_of_nonneg ?_ (by positivity), ?_⟩
  · have a := (abs_le.mp (balance_abs P Q r)).2
    have c : 0 ≤ flow P Q r := j.1
    linarith only [a, mul_nonneg (mul_pos hm hr).le c]
  intro h'
  have f := (add_le_add_left (div_le_div_of_nonneg_left
    (by linarith [root_lt_one hz hu] : 0 ≤ 2 * (1 - root z)) hR h') (2 * m * z))
  have y : 2 * (1 - root z) / r + 2 * m * z ≤ A := f.trans a
  rw [← le_sub_iff_add_le, div_le_iff₀ hr] at y
  have n := (density_positive (p r hr) Q).le
  have k : flow P Q r ≤ z * density P Q r := j.2.1
  field_simp
  linarith only [mul_le_mul_of_nonneg_right y n, j.2.2.1,
    mul_le_mul_of_nonneg_left k (mul_pos hm hr).le]

/-- A linear lower envelope for the volume density, global even in
the absence of a nuclear cutoff. C and A are dimensionless. -/
theorem Radial.density_line (h : Radial m E V P Q)
    (d : Regular P Q) (l : Localized P Q) (v : Source V) (p : ∀ r, 0 < r → 0 < P r)
    (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (he : m * root z ≤ E) (hE : E < m)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (nd : 0 ≤ δ) (ed : 110 * δ < 1) (bd : E / m - root z ≤ z ^ 2 * δ)
    (hx : 0 < x) (hs : x ≤ root z) (nc : 0 ≤ C) (hc : C ≤ centralBound z δ x)
    (na : 0 ≤ A) (ha : z * (2 + (2 - 2 * root z) / x) ≤ A) (hr : 0 < r) :
    m ^ 3 * C * weight P Q * (r ^ 2 * (1 - m * A * r)) ≤ density P Q r := by
  let R := x / (m * z)
  have n := h.weight_pos d l
  have a : 0 < R := by unfold R; positivity
  have b : m * z * R = x := mul_div_cancel₀ x (mul_pos hm hz).ne'
  have t := h.density_floor d l v p hm hz hu he hE w nd ed bd a (b.trans_le hs)
  rw [b] at t
  have u : 2 * (1 - root z) / R + 2 * m * z ≤ m * A := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ha hm.le)
    unfold R
    field_simp
    ring
  have j := radial_slope (U := fun r => density P Q r / r ^ 2) a
    (fun s hs' => div_nonneg (density_positive (p s hs') Q).le (sq_nonneg _))
    (mul_nonneg hm.le na) (fun _ hs' => h.spatial_step d v p hm hz hu he hE a u hs') hr
  have i := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ m ^ 3)) n.le).trans t
  rcases le_total 0 (1 - m * A * r) with g|g
  · rw [mul_comm (r ^ 2), ← mul_assoc, ← le_div_iff₀ (by positivity : 0 < r ^ 2)]
    exact (mul_le_mul_of_nonneg_right i g).trans j
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) g)).trans (density_positive (p r hr) Q).le

end Zitter.BoundElectron
