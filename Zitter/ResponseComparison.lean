/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ResponseFlux

/-!
# A comparison argument for two coupled radial equations

Use a bounded, increasing test function of the positive part of each
ratio. The two coupling terms combine to a nonnegative quantity. Only
the unweighted Wronskians need to vanish at the ends. This avoids a
boundary assumption on ratios of exponentially small amplitudes.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology

private def testPos (x : ℝ) : ℝ := (max x 0) ^ 2 / (1 + (max x 0) ^ 2)

private theorem testPos_mono : Monotone testPos := by
  intro x y h
  unfold testPos
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [pow_le_pow_left₀ (le_max_right x 0) (max_le_max h (le_refl 0)) 2]

private theorem testPos_diff (x : ℝ) : DifferentiableAt ℝ testPos x := by
  have h : DifferentiableAt ℝ (fun y : ℝ => (max y 0) ^ 2) x := by
    rcases lt_trichotomy x 0 with h | rfl | h
    · refine (differentiableAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h] with y hy
      simp [max_eq_right hy.le]
    · suffices HasDerivAt (fun y : ℝ => (max y 0) ^ 2) 0 0 from this.differentiableAt
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have e : (fun t : ℝ => t⁻¹ • ((max (0 + t) 0) ^ 2 - (max (0:ℝ) 0) ^ 2)) =
          fun t : ℝ => max t 0 := by
        funext t
        rcases le_or_gt t 0 with h | h
        · simp [max_eq_right h]
        · simp only [smul_eq_mul, zero_add, max_self, max_eq_left h.le]
          field_simp
          ring
      rw [e]
      simpa using (continuousWithinAt_id (x := (0:ℝ)) (s := {0}ᶜ)).tendsto.max
        (tendsto_const_nhds (x := (0:ℝ)))
    · refine ((hasDerivAt_id' x).differentiableAt.pow 2).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h] with y hy
      simp [max_eq_left hy.le]
  exact h.div (h.const_add 1) (by positivity)

private theorem testPos_times (x : ℝ) : 0 ≤ testPos x * x := by
  rcases le_or_gt x 0 with h | h
  · simp [testPos, max_eq_right h]
  · unfold testPos
    positivity

private theorem testPos_strict {x : ℝ} (hx : 0 < x) : 0 < testPos x * x := by
  simp only [testPos, max_eq_left hx.le]
  positivity

private theorem testPos_vanish {u X : ℝ → ℝ} {l : Filter ℝ} (h : Tendsto X l (𝓝 0)) :
    Tendsto (fun r => testPos (u r) * X r) l (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun _ => abs_nonneg _) (g := fun r => |X r|) ?_ (by simpa using h.abs)
  intro r
  rw [Function.comp_apply, abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  unfold testPos
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  linarith

private theorem comparison_terms (u v X Y a b c d e g : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d) (he : 0 ≤ e) (hg : 0 ≤ g) :
    let t := deriv testPos u * (a * X) * X + testPos u * (c * u + e * (u - v) + g) +
      (deriv testPos v * (b * Y) * Y + testPos v * (d * v + e * (v - u)))
    0 ≤ t ∧ (t = 0 → u ≤ 0 ∧ v ≤ 0) := by
  intro t
  have xy : 0 ≤ (testPos u - testPos v) * (u - v) := by
    rcases le_total u v with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (testPos_mono h)) (sub_nonpos.mpr h)
    · exact mul_nonneg (sub_nonneg.mpr (testPos_mono h)) (sub_nonneg.mpr h)
  have hx := mul_nonneg (mul_nonneg (testPos_mono.deriv_nonneg (x := u)) ha) (sq_nonneg X)
  have hy := mul_nonneg (mul_nonneg (testPos_mono.deriv_nonneg (x := v)) hb) (sq_nonneg Y)
  have hu := mul_nonneg hc.le (testPos_times u)
  have hv := mul_nonneg hd.le (testPos_times v)
  have hn : 0 ≤ testPos u := by unfold testPos; positivity
  have hs : c * (testPos u * u) + d * (testPos v * v) ≤ t := by
    dsimp [t]
    linarith only [hx, hy, mul_nonneg he xy, mul_nonneg hn hg]
  refine ⟨(add_nonneg hu hv).trans hs, fun ht => ⟨?_, ?_⟩⟩
  · by_contra! h
    linarith [mul_pos hc (testPos_strict h)]
  · by_contra! h
    linarith [mul_pos hd (testPos_strict h)]

/-- For two cooperative radial modes, the Wronskians X and Y vanish
at both endpoints. A positive source for the first Wronskian forces
both ratios nonpositive. The ratios themselves may be unbounded. -/
theorem radial_comparison {u v X Y : ℝ → ℝ}
    (x₀ : Tendsto X (𝓝[>] 0) (𝓝 0)) (y₀ : Tendsto Y (𝓝[>] 0) (𝓝 0))
    (xEnd : Tendsto X atTop (𝓝 0)) (yEnd : Tendsto Y atTop (𝓝 0))
    (eq : ∀ r, 0 < r → ∃ a b c d e g : ℝ,
      0 ≤ a ∧ 0 ≤ b ∧ 0 < c ∧ 0 < d ∧ 0 ≤ e ∧ 0 ≤ g ∧
      HasDerivAt u (a * X r) r ∧ HasDerivAt v (b * Y r) r ∧
      HasDerivAt X (c * u r + e * (u r - v r) + g) r ∧
      HasDerivAt Y (d * v r + e * (v r - u r)) r) :
    ∀ r, 0 < r → u r ≤ 0 ∧ v r ≤ 0 := by
  let A := fun r => testPos (u r) * X r + testPos (v r) * Y r
  have h (r : ℝ) (hr : 0 < r) :
      DifferentiableAt ℝ A r ∧ 0 ≤ deriv A r ∧ (deriv A r = 0 → u r ≤ 0 ∧ v r ≤ 0) := by
    obtain ⟨a, b, c, d, e, g, ha, hb, hc, hd, he, hg, hu, hv, hx, hy⟩ := eq r hr
    have hx' := (testPos_diff (u r)).hasDerivAt.comp r hu
    have hy' := (testPos_diff (v r)).hasDerivAt.comp r hv
    have hA := (hx'.fun_mul hx).fun_add (hy'.fun_mul hy)
    refine ⟨hA.differentiableAt, ?_⟩
    have de : deriv A r = _ := hA.deriv
    rw [de]
    exact comparison_terms _ _ _ _ _ _ _ _ _ _ ha hb hc hd he hg
  have hd : DifferentiableOn ℝ A (Ioi 0) :=
    fun x hx => (h x hx).1.differentiableWithinAt
  have hm : MonotoneOn A (Ioi 0) := monotoneOn_of_deriv_nonneg (convex_Ioi _)
    hd.continuousOn (hd.mono interior_subset) (fun x hx => (h x (interior_subset hx)).2.1)
  have vanish (l : Filter ℝ) (hx : Tendsto X l (𝓝 0)) (hy : Tendsto Y l (𝓝 0)) :
      Tendsto A l (𝓝 0) := by
    simpa only [zero_add] using
      (testPos_vanish (u := u) hx).add (testPos_vanish (u := v) hy)
  have zero (x : ℝ) (hx : 0 < x) : A x = 0 := by
    refine le_antisymm (ge_of_tendsto (vanish _ xEnd yEnd) ?_) (le_of_tendsto (vanish _ x₀ y₀) ?_)
    · filter_upwards [eventually_ge_atTop x] with y hy using hm hx (hx.trans_le hy) hy
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)]
        with y hp hy using hm hp hx hy.le
  intro r hr
  apply (h r hr).2.2
  have ht : A =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [lt_mem_nhds hr] with y hy using zero y hy
  rw [ht.deriv_eq, deriv_const]

end Zitter.SelfField
