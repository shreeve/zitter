/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenCompare
import Zitter.ScreenCurve

/-!
# The last 56 logarithmic units determine a narrow band

Compare solutions or subsolutions of the one-dimensional ratio
equation. Over the earlier 36 units the slope in z is negative.
This makes the endpoint insensitive to the starting ratio.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {T : ℝ} {f g F G : ℝ → ℝ}

theorem screen_diff {w h f y z : ℝ} :
    screenRate w h f y - screenRate w h f z =
      (w - h) / w * (y + z - 1) * (y - z) := by
  unfold screenRate
  ring

private theorem screen_compare {u : ℝ → ℝ}
    (cf : ContinuousOn f (Icc (T - 56) T)) (cg : ContinuousOn g (Icc (T - 56) T))
    (df : ∀ t ∈ Ioo (T - 56) T, HasDerivAt f (F t) t)
    (dg : ∀ t ∈ Ioo (T - 56) T, HasDerivAt g (G t) t)
    (h0 : f (T - 56) - g (T - 56) ≤ 0.05)
    (h1 : ∀ t ∈ Ioo (T - 56) T, 4.7 ≤ u t ∧ f t + g t ≤ 2.2)
    (h2 : ∀ t ∈ Ioo (T - 56) (T - 20), 24.7 ≤ u t ∧ f t + g t ≤ 0.241)
    (h3 : ∀ t ∈ Ioo (T - 56) T, F t - G t ≤
      screenRate (u t) 1 1 (f t) - screenRate (u t) 1 1 (g t) - 2.5 / 10 ^ 13) :
    f T ≤ g T := by
  apply sub_nonpos.mp
  refine screen_forget (D := fun t => f t - g t) (F := fun t => F t - G t)
    (cf.sub cg) (fun t ht => (df t ht).sub (dg t ht)) ?_ h0 ?_
  · intro t ht h
    obtain ⟨hu, hz⟩ := h1 t ht
    have hp : 0 < u t := by linarith
    have he : (u t - 1) / u t * (f t + g t - 1) ≤ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hp]
      linarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ u t - 1 by linarith)]
    have ha := h3 t ht
    rw [screen_diff] at ha
    linarith [mul_le_mul_of_nonneg_right he h.le]
  · intro t ht h
    obtain ⟨hu, hz⟩ := h2 t ht
    have hp : 0 < u t := by linarith
    have he : (u t - 1) / u t * (f t + g t - 1) ≤ -0.725 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hp]
      linarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ u t - 1 by linarith)]
    have ha := h3 t ⟨ht.1, by linarith [ht.2]⟩
    rw [screen_diff] at ha
    linarith [mul_le_mul_of_nonneg_right he h.le]

/-- A lower comparison starting with arbitrary small nonnegative f.
The endpoint would exceed the allowed ultraviolet ratio. -/
theorem screen_lower (cf : ContinuousOn f (Icc (T - 56) T))
    (df : ∀ t ∈ Ioo (T - 56) T, HasDerivAt f (F t) t)
    (hf : ∀ t ∈ Icc (T - 56) T, f t ∈ Icc 0 1)
    (he : ∀ t ∈ Icc (T - 56) (T - 20), f t ≤ 0.14)
    (hr : ∀ t ∈ Ioo (T - 56) T,
      let v := 4.71348682647 + (T - t)
      1.4 / 10 ^ 9 ≤ (F t - screenRate v 1 1 (f t)) * v ^ 2) :
    1 < f T := by
  let u (t : ℝ) := 4.71348682647 + (T - t)
  let g (t : ℝ) := screenCurve (u t)
  have hu (t : ℝ) (ht : t ∈ Icc (T - 56) T) : u t ∈ Icc 4.7 61 := by
    unfold u
    constructor <;> linarith [ht.1, ht.2]
  have hn (t : ℝ) (ht : t ∈ Icc (T - 56) T) :=
    screen_curve_range (hu t ht).1
  have dg (t : ℝ) (ht : t ∈ Icc (T - 56) T) :
      HasDerivAt g (curveRate (u t)) t := by
    apply screen_curve_deriv (hu t ht).1
    exact ((hasDerivAt_id' t).const_sub T).const_add _
  have cg : ContinuousOn g (Icc (T - 56) T) :=
    fun t ht => (dg t ht).continuousAt.continuousWithinAt
  have h0 : g (T - 56) - f (T - 56) ≤ 0.05 := by
    have h := (hf (T - 56) ⟨le_rfl, by linarith⟩).1
    have h1 := screen_curve_start (u := u (T - 56)) (by unfold u; linarith)
    unfold g
    linarith
  have hT : 1 < g T := by simpa [g, u] using screen_curve_crossing.1
  refine hT.trans_le (screen_compare (u := u) cg cf
    (fun t ht => dg t (Ioo_subset_Icc_self ht)) df h0 ?_ ?_ ?_)
  · intro t ht
    have hx := Ioo_subset_Icc_self ht
    exact ⟨(hu t hx).1, by unfold g; linarith [(hf t hx).2, (hn t hx).1.2]⟩
  · intro t ht
    have hx : t ∈ Icc (T - 56) T := ⟨ht.1.le, by linarith [ht.2]⟩
    have hp : 24.7 ≤ u t := by unfold u; linarith [ht.2]
    exact ⟨hp, by unfold g; linarith [he t (Ioo_subset_Icc_self ht), (hn t hx).2 hp]⟩
  · intro t ht
    have hx := hu t (Ioo_subset_Icc_self ht)
    have hp : 0 < u t := by linarith [hx.1]
    have h := (screen_residual hx.1).2
    have h1 : 1.4 / 10 ^ 9 ≤ (F t - screenRate (u t) 1 1 (f t)) * (u t) ^ 2 := hr t ht
    unfold g
    apply le_of_mul_le_mul_right _ (pow_pos hp 2)
    linarith only [h, h1, pow_le_pow_left₀ hp.le hx.2 2]

/-- An upper comparison that misses the ultraviolet boundary
from below, even at maximal threshold factor. -/
theorem screen_upper (cf : ContinuousOn f (Icc (T - 56) T))
    (df : ∀ t ∈ Ioo (T - 56) T, HasDerivAt f (F t) t)
    (hf : ∀ t ∈ Icc (T - 56) T, f t ∈ Icc 0 1)
    (he : ∀ t ∈ Icc (T - 56) (T - 20), f t ≤ 0.14)
    (hstart : f (T - 56) ≤ 0.05)
    (hr : ∀ t ∈ Ioo (T - 56) T,
      let v := 4.7134868265 + (T - t)
      1 / 10 ^ 9 ≤ (screenRate v 1 1 (f t) - F t) * v ^ 2) :
    f T < 1 := by
  let u (t : ℝ) := 4.7134868265 + (T - t)
  let g (t : ℝ) := screenCurve (u t)
  have hu (t : ℝ) (ht : t ∈ Icc (T - 56) T) : u t ∈ Icc 4.7 61 := by
    unfold u
    constructor <;> linarith [ht.1, ht.2]
  have hn (t : ℝ) (ht : t ∈ Icc (T - 56) T) :=
    screen_curve_range (hu t ht).1
  have dg (t : ℝ) (ht : t ∈ Icc (T - 56) T) :
      HasDerivAt g (curveRate (u t)) t := by
    apply screen_curve_deriv (hu t ht).1
    exact ((hasDerivAt_id' t).const_sub T).const_add _
  have cg : ContinuousOn g (Icc (T - 56) T) :=
    fun t ht => (dg t ht).continuousAt.continuousWithinAt
  have h0 : f (T - 56) - g (T - 56) ≤ 0.05 := by
    have h1 := (hn (T - 56) ⟨le_rfl, by linarith⟩).1.1
    unfold g
    linarith
  have hT : g T < 1 := by simpa [g, u] using screen_curve_crossing.2
  refine lt_of_le_of_lt (screen_compare (u := u) cf cg df
    (fun t ht => dg t (Ioo_subset_Icc_self ht)) h0 ?_ ?_ ?_) hT
  · intro t ht
    have hx := Ioo_subset_Icc_self ht
    exact ⟨(hu t hx).1, by unfold g; linarith [(hf t hx).2, (hn t hx).1.2]⟩
  · intro t ht
    have hx : t ∈ Icc (T - 56) T := ⟨ht.1.le, by linarith [ht.2]⟩
    have hp : 24.7 ≤ u t := by unfold u; linarith [ht.2]
    exact ⟨hp, by unfold g; linarith [he t (Ioo_subset_Icc_self ht), (hn t hx).2 hp]⟩
  · intro t ht
    have hx := hu t (Ioo_subset_Icc_self ht)
    have hp : 0 < u t := by linarith [hx.1]
    have h := (screen_residual hx.1).1
    have h1 : 1 / 10 ^ 9 ≤ (screenRate (u t) 1 1 (f t) - F t) * (u t) ^ 2 := hr t ht
    unfold g
    apply le_of_mul_le_mul_right _ (pow_pos hp 2)
    linarith only [mul_nonneg h (sq_nonneg (u t)), h1, pow_le_pow_left₀ hp.le hx.2 2]

end Zitter.MassScale
