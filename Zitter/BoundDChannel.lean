/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTwoMass

/-!
# Endpoint control for the positive-index 3d channel
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k m z E e u v g b c s t r : ℝ} {V P Q A D : ℝ → ℝ}

private theorem no_negative {F G : ℝ → ℝ} (hr : 0 < r)
    (t : Tendsto G atTop (𝓝 0)) (b : ∀ x, 0 < x → G x ≤ F x)
    (d : ∀ x, 0 < x → ∃ v, HasDerivAt F v x ∧ (F x ≤ 0 → v < 0)) :
    0 ≤ F r := by
  by_contra! a
  have j (y : ℝ) (i : r < y) : F y < F r :=
    falling_after hr i a.le (fun _ p => (d _ p).choose_spec.1.differentiableAt)
      (fun x p q => by
        obtain ⟨u, w, f⟩ := d x p
        rw [w.deriv]
        exact f q)
  apply a.not_ge
  apply le_of_tendsto_of_tendsto t tendsto_const_nhds
  filter_upwards [eventually_gt_atTop r] with x hx using (b x (hr.trans hx)).trans (j x hx).le

theorem Channel.d_upper (h : Channel 2 1 E V P Q) (a : Regular P Q)
    (he : 0 < E) (w : Source V) (p : ∀ x, 0 < x → 0 < P x) (hr : 0 < r) :
    Q r ≤ P r := by
  apply sub_nonneg.mp
  refine no_negative (F := fun x => P x - Q x) (G := fun x => P x - Q x) hr
    (by simpa using a.rightP.sub a.rightQ) (fun _ _ => le_rfl) ?_
  intro x hx
  refine ⟨_, (h.upper x hx).sub (h.lower x hx), ?_⟩
  intro i
  have l := sub_nonpos.mp i
  have b := p x hx
  have d := w.nonpos hx
  have f : 0 < 1 + E - V x := by linarith
  have k := mul_le_mul_of_nonneg_left l f.le
  have j := div_pos (by linarith : 0 < 2 * P x) hx
  have o := div_pos (by linarith : 0 < 2 * Q x) hx
  rw [neg_mul, neg_div]
  linarith only [k, j, o, mul_pos (sub_pos.mpr (d.trans_lt he)) b]

private theorem lift_low (x v y p q : ℝ) (i : 0 < x) (h : 0 ≤ y - v) (a : 0 < p)
    (f : q + (2 + 6 / x) * p ≤ 0) :
    0 < (y - 1 - v) * p + 2 * q / x +
      (-6 / x ^ 2 * p + (2 + 6 / x) * (-2 * p / x - (1 + y - v) * q)) := by
  have b : 0 < 2 + 6 / x := by positivity
  have c : 2 / x - (1 + y - v) * (2 + 6 / x) ≤ 0 := by
    simp only [div_eq_mul_inv] at b ⊢
    linarith only [mul_nonneg h b.le, inv_pos.mpr i]
  have d : 0 < (y - 1 - v) + (1 + y - v) * (2 + 6 / x) ^ 2 -
      4 / x * (2 + 6 / x) - 6 / x ^ 2 := by
    have l : 0 < -1 + (2 + 6 / x) ^ 2 - 4 / x * (2 + 6 / x) - 6 / x ^ 2 := by
      field_simp
      nlinarith
    linarith only [l, h, mul_nonneg h (sq_nonneg (2 + 6 / x))]
  have j := add_pos_of_nonneg_of_pos (mul_nonneg_of_nonpos_of_nonpos c f) (mul_pos d a)
  convert j using 1
  ring

theorem Channel.d_lower (h : Channel 2 1 E V P Q) (a : Regular P Q)
    (he : 0 < E) (w : Source V) (p : ∀ x, 0 < x → 0 < P x) (hr : 0 < r) :
    -(2 + 6 / r) * P r ≤ Q r := by
  let F := fun x : ℝ => Q x + (2 + 6 / x) * P x
  have j (x : ℝ) (hx : 0 < x) : ∃ v, HasDerivAt F v x ∧ (F x ≤ 0 → 0 < v) := by
    have b : HasDerivAt (fun x : ℝ => 2 + 6 / x) (-6 / x ^ 2) x := by
      simpa using (((hasDerivAt_const x (6 : ℝ)).div (hasDerivAt_id' x) hx.ne').const_add 2)
    exact ⟨_, (h.lower x hx).add (b.mul (h.upper x hx)),
      lift_low _ _ _ _ _ hx (sub_nonneg.mpr ((w.nonpos hx).trans he.le)) (p x hx)⟩
  have k : 0 ≤ F (r⁻¹)⁻¹ := by
    refine no_negative (F := fun x => F x⁻¹) (G := fun x => Q x⁻¹)
      (inv_pos.mpr hr) (a.leftQ.comp tendsto_inv_atTop_nhdsGT_zero) ?_ ?_
    · intro x hx
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (p _ (by positivity)).le)
    intro x hx
    obtain ⟨v, d, u⟩ := j x⁻¹ (by positivity)
    refine ⟨_, d.comp x (hasDerivAt_inv hx.ne'), fun i => ?_⟩
    exact mul_neg_of_pos_of_neg (u i) (by simp [sq_pos_of_pos hx])
  rw [inv_inv] at k
  rw [neg_mul]
  exact neg_le_iff_add_nonneg.mpr k

end Zitter.BoundElectron
