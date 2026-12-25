/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundChannelOrigin

/-!
# Control of a possibly unbounded lower-to-upper ratio at the origin
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k E e z r x y a b s t u : ℝ} {V F G P Q : ℝ → ℝ}

variable {m : ℝ} {A D : ℝ → ℝ}

private theorem center_barrier (hr : 0 < r)
    (l : Tendsto F (𝓝[>] 0) (𝓝 0))
    (d : ∀ x, 0 < x → HasDerivAt F (G x) x)
    (w : ∀ x, 0 < x → x ≤ r → F x < 0 → 0 ≤ G x) : 0 ≤ F r := by
  have e : Tendsto (fun x => -positiveSq (-F x)) (𝓝[>] 0) (𝓝 0) := by
    simpa [positiveSq] using ((((positiveSq_deriv (-0)).continuousAt.tendsto).comp l.neg).neg)
  have h : 0 ≤ -positiveSq (-F r) := by
    apply from_left (H := fun x => -positiveSq (-F x))
      (D := fun x => -(2 * max (-F x) 0 * -G x)) hr e
      (fun x hx => by
        have t := (positiveSq_deriv ((-F) x)).comp x (d x hx).neg
        exact t.neg)
    intro x hx u
    rcases lt_or_ge (F x) 0 with p|p
    · rw [mul_neg, neg_neg]
      exact mul_nonneg (mul_nonneg two_pos.le (le_max_right _ _)) (w x hx u p)
    rw [max_eq_right (neg_nonpos.mpr p), mul_zero, zero_mul, neg_zero]
  by_contra! y
  rw [positiveSq, max_eq_left (neg_pos.mpr y).le, neg_nonneg] at h
  exact (mul_pos (neg_pos.mpr y) (neg_pos.mpr y)).not_ge h

private theorem ratio_cross {p q z : ℝ} (hk : 1 ≤ k) (hs : 0 < s)
    (u : 0 < p) (c : 0 < a) (v : a * s ≤ 1 / 4)
    (i : 0 < z) (j : -z ≤ b) (h : (1 + 2 * k) * a ≤ z / 4)
    (n : p + a * s * q < 0) :
    0 ≤ -k * p / s - z * q + (a * q + a * s * (b * p + k * q / s)) := by
  have t : 0 ≤ k := by linarith
  have y : q < 0 := neg_of_mul_neg_right
    (show a * s * q < 0 by linarith) (by positivity)
  have g : a * s * p ≤ -q / 4 := by
    linarith only [mul_le_mul_of_nonneg_left n.le (mul_pos c hs).le,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_pos c hs).le v 2) (neg_pos.mpr y).le, y]
  have l : k * a * q ≤ -k * p / s := by
    rw [le_div_iff₀ hs]
    linarith only [mul_le_mul_of_nonneg_left n.le t]
  rw [mul_add (a * s), show a * s * (k * q / s) = k * a * q by field_simp]
  linarith only [l, mul_le_mul_of_nonneg_left j (mul_nonneg (mul_pos c hs).le u.le),
    mul_le_mul_of_nonneg_left g i.le, mul_le_mul_of_nonneg_right h (neg_pos.mpr y).le,
    mul_pos i (neg_pos.mpr y)]

/-- A local ratio estimate. Scaling by the actual potential at r is
essential when the nuclear distribution may have a singularity. -/
theorem Channel.ratio_barrier_of (h : Channel k m E V P Q) (l : Regular P Q)
    (hk : 1 ≤ k) (hm : 0 < m) (he : 0 ≤ E) (v : MonotoneOn V (Ioi 0))
    (w : ∀ r, 0 < r → V r ≤ 0) (p : ∀ x, 0 < x → 0 < P x)
    (hr : 0 < r) :
    -(4 + 4 * (1 + 2 * k) / angularScale m E V r) ≤ Q r / P r := by
  let z := m + E - V r
  let a := z / (4 * (1 + 2 * k + z * r))
  have kp : 0 < k := by linarith
  have zp : 0 < z := by unfold z; linarith only [hm, he, w _ hr]
  have ap : 0 < a := by unfold a; positivity
  have u : a * r ≤ 1 / 4 := by
    unfold a
    field_simp
    linarith only [kp]
  have g : (1 + 2 * k) * a ≤ z / 4 := by
    unfold a
    field_simp
    linarith only [mul_pos zp hr]
  let F := fun x => P x + a * x * Q x
  let G := fun x => -k * P x / x - (m + E - V x) * Q x +
    (a * Q x + a * x * ((E - m - V x) * P x + k * Q x / x))
  have t : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have i := tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
    simpa using! l.leftP.add ((i.const_mul a).mul l.leftQ)
  have d (x : ℝ) (hx : 0 < x) : HasDerivAt F (G x) x := by
    refine ((h.upper x hx).add (((hasDerivAt_id' x).const_mul a).mul
      (h.lower x hx))).congr_deriv ?_
    rw [mul_one]
  have b : 0 ≤ F r := by
    apply center_barrier hr t d
    intro x hx xr n
    have y := w _ hx
    have i : z ≤ m + E - V x := by unfold z; linarith only [v hx hr xr]
    exact ratio_cross hk hx (p x hx) ap ((mul_le_mul_of_nonneg_left xr ap.le).trans u)
      (zp.trans_le i) (by linarith only [y, he]) (by linarith only [g,i]) n
  have j : 4 + 4 * (1 + 2 * k) / angularScale m E V r = 1 / (a * r) := by
    rw [angularScale_eq]
    change 4 + 4 * (1 + 2 * k) / (z * r) = _
    unfold a
    field_simp
    ring
  rw [j, le_div_iff₀ (p r hr), neg_mul, div_mul_eq_mul_div, ← neg_div,
    div_le_iff₀ (mul_pos ap hr)]
  unfold F at b
  linarith only [b]

theorem Channel.ratio_barrier (h : Channel k m E V P Q) (l : Regular P Q)
    (hk : 1 ≤ k) (hm : 0 < m) (he : 0 ≤ E) (v : Source V) (p : ∀ x, 0 < x → 0 < P x)
    (hr : 0 < r) :
    -(4 + 4 * (1 + 2 * k) / angularScale m E V r) ≤ Q r / P r := by
  exact h.ratio_barrier_of l hk hm he v.potential (fun _ hr => v.nonpos hr) p hr

end Zitter.BoundElectron
