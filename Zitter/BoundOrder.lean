/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundControl

/-!
# Radial monotonicity of the local current for positive spherical charges
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

/-- For a nonnegative spherical charge distribution the effective coupling -rV(r)
is concave. This condition is required for monotonicity, not for the speed limit. -/
def effective (V : ℝ → ℝ) (r : ℝ) : ℝ := -r * V r

variable {m E a r k s t : ℝ} {V P Q : ℝ → ℝ}

/-- A curve vanishing at both ends cannot go from negative to positive
if the negative-derivative region is an interval. -/
theorem no_reverse_crossing {H D : ℝ → ℝ}
    (hl : Tendsto H (𝓝[>] 0) (𝓝 0)) (hr : Tendsto H atTop (𝓝 0))
    (hd : ∀ x, 0 < x → HasDerivAt H (D x) x)
    (well : ∀ x y z, 0 < x → x ≤ y → y ≤ z → D x < 0 → D z < 0 → D y ≤ 0)
    (hs : 0 < s) (hst : s ≤ t) (h : H s < 0) : H t ≤ 0 := by
  by_contra! ht
  have hx : ∃ x, 0 < x ∧ x ≤ s ∧ D x < 0 := by
    by_contra! n
    exact h.not_ge (from_left hs hl hd n)
  have hz : ∃ z, t ≤ z ∧ D z < 0 := by
    by_contra! n
    have e : 0 ≤ -H t := by
      apply from_right (H := fun x => -H x) (hs.trans_le hst)
        (by simpa using hr.neg) (D := fun x => -D x)
        (fun x h' => (hd x h').neg)
      exact fun z hz => neg_nonpos.mpr (n z hz)
    linarith
  obtain ⟨x, hxp, hxs, dx⟩ := hx
  obtain ⟨z, htz, dz⟩ := hz
  have dec : AntitoneOn H (Icc s t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun y hy => (hd y (hs.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (hs.trans_le (interior_subset hy).1)).hasDerivWithinAt)
      (fun y hy => well x y z hxp (hxs.trans (interior_subset hy).1)
        ((interior_subset hy).2.trans htz) dx dz)
  exact (h.trans ht).not_ge (dec (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst)

/-- An affine graph below a concave curve at two radii is below it
throughout the intervening interval. -/
theorem affine_bridge {f : ℝ → ℝ} (c : ConcaveOn ℝ (Ioi 0) f)
    {a b x y z : ℝ} (hx : 0 < x) (xy : x ≤ y) (yz : y ≤ z)
    (lx : a + b * x ≤ f x) (lz : a + b * z ≤ f z) : a + b * y ≤ f y := by
  rcases (xy.trans yz).eq_or_lt with h | h
  · obtain rfl : x = y := le_antisymm xy (by linarith)
    exact lx
  have d : 0 < z - x := sub_pos.mpr h
  let u := (z - y) / (z - x)
  let v := (y - x) / (z - x)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr yz) d.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr xy) d.le
  have e : u + v = 1 := by unfold u v; field_simp; ring
  have r : u * x + v * z = y := by unfold u v; field_simp; ring
  have g := c.2 hx (hx.trans h) hu hv e
  simp only [smul_eq_mul, r] at g
  refine le_trans ?_ g
  calc
    _ = u * (a + b * x) + v * (a + b * z) := by
      linear_combination -a * e - b * r
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left lx hu)
      (mul_le_mul_of_nonneg_left lz hv)

/-- Every component ratio strictly between zero and one occurs in an ordinary
point-charge ground state. -/
theorem comparison_charge (hk : 0 < k) (hu : k < 1) :
    ∃ a, 0 < a ∧ a < 1 ∧ ratio a = k := by
  let a := 2 * k / (1 + k ^ 2)
  have d : 0 < 1 + k ^ 2 := by positivity
  have ha : 0 < a := by unfold a; positivity
  have u : a < 1 := (div_lt_one d).mpr (by nlinarith [sq_pos_of_pos (sub_pos.mpr hu)])
  refine ⟨a, ha, u, ?_⟩
  have e : root a = (1 - k ^ 2) / (1 + k ^ 2) := by
    have e' : root a ^ 2 = ((1 - k ^ 2) / (1 + k ^ 2)) ^ 2 := by
      rw [root_sq ha u]
      unfold a
      field_simp
      ring
    have r : 0 < (1 - k ^ 2) / (1 + k ^ 2) := div_pos (by nlinarith) d
    nlinarith [root_pos ha u]
  rw [ratio, div_eq_iff (by have := root_pos ha u; positivity), e]
  unfold a
  field_simp
  ring

/-- If Q/P decreased, choose the Coulomb reference with a ratio strictly between
those two values. Its Wronskian with this state would have a forbidden crossing. -/
theorem Radial.component_monotone (h : Radial m E V P Q) (d : Regular P Q)
    (v : Source V) (c : ConcaveOn ℝ (Ioi 0) (effective V))
    (p : ∀ r, 0 < r → 0 < P r) (hE : 0 < E) (he : E < m) :
    MonotoneOn (fun r => Q r / P r) (Ioi 0) := by
  have hm := hE.trans he
  obtain ⟨ha, hu, e⟩ := matched_spec hE he
  have h' := h
  rw [e] at h'
  have q (r : ℝ) (hr : 0 < r) := h'.ratio_bound d v p hm ha hu hr
  intro s hs t ht st
  by_contra! rev
  obtain ⟨k, kt, ks⟩ := exists_between rev
  have k0 := lt_of_le_of_lt (div_nonneg (q t ht).1 (p t ht).le) kt
  have k1 := ks.trans ((div_lt_iff₀ (p s hs)).mpr
    ((q s hs).2.trans_lt (mul_lt_mul_of_pos_right (ratio_lt_one ha hu) (p s hs))))
  obtain ⟨a, a0, a1, ak⟩ := comparison_charge k0 k1
  let F := ground m a
  let G := small m a
  let H (r : ℝ) := P r * G r - Q r * F r
  let D (r : ℝ) := (m * root a - E + V r - point a r) * (P r * F r + Q r * G r)
  have b := ground_regular hm a0 a1
  have l : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    simpa only [H, F, G, mul_zero, sub_zero] using
      (d.leftP.mul b.leftQ).sub (d.leftQ.mul b.leftP)
  have r : Tendsto H atTop (𝓝 0) := by
    simpa only [H, F, G, mul_zero, sub_zero] using
      (d.rightP.mul b.rightQ).sub (d.rightQ.mul b.rightP)
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt H (D x) x :=
    h.wronskian (ground_radial m a0 a1) hx
  have sign (x : ℝ) (hx : 0 < x) :
      D x < 0 ↔ a + (m * root a - E) * x < effective V x := by
    have hp : 0 < P x * F x + Q x * G x :=
      add_pos_of_pos_of_nonneg (mul_pos (p x hx) (ground_pos m a hx))
        (mul_nonneg (q x hx).1 (mul_pos (ratio_pos a0) (ground_pos m a hx)).le)
    unfold D
    rw [← neg_pos, ← neg_mul, mul_pos_iff_of_pos_right hp, neg_pos, sub_neg, point,
      lt_div_iff₀ hx, effective]
    constructor <;> intro hh <;> linarith
  have well (x y z : ℝ) (hx : 0 < x) (xy : x ≤ y) (yz : y ≤ z)
      (dx : D x < 0) (dz : D z < 0) : D y ≤ 0 := by
    have hy := hx.trans_le xy
    have hz := hy.trans_le yz
    have w := affine_bridge c hx xy yz ((sign x hx).mp dx).le ((sign z hz).mp dz).le
    have hp : 0 < P y * F y + Q y * G y :=
      add_pos_of_pos_of_nonneg (mul_pos (p y hy) (ground_pos m a hy))
        (mul_nonneg (q y hy).1 (mul_pos (ratio_pos a0) (ground_pos m a hy)).le)
    unfold effective at w
    apply mul_nonpos_of_nonpos_of_nonneg _ hp.le
    rw [sub_nonpos, point, le_div_iff₀ hy]
    linarith
  have eH (x : ℝ) : H x = (k * P x - Q x) * F x := by
    unfold H F G small
    rw [ak]
    ring
  have left : H s < 0 := by
    rw [eH]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr ((lt_div_iff₀ (p s hs)).mp ks))
      (ground_pos m a hs)
  have right := no_reverse_crossing l r hd well hs st left
  rw [eH] at right
  exact right.not_gt (mul_pos (sub_pos.mpr ((div_lt_iff₀ (p t ht)).mp kt))
    (ground_pos m a ht))

end Zitter.BoundElectron
