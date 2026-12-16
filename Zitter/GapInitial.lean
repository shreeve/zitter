/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GapKernel
import Zitter.GapDilation

/-!
# The exact initial value problem on every finite band

Set the dimensionless initial mass to 1. Rather than divide by
squared momentum x at zero we evolve Y = M + x M' and recover M
by averaging. A temporary floor d² on the denominator is inactive
on the resulting solution, including at the initial point.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

variable {a L d : ℝ} {Y : ℝ → ℝ}

private theorem floor_inactive (ha : 0 < a) (hd : 0 < d)
    (hs : (a + 1) * d ≤ 1) (hy : Continuous Y)
    (he : ∀ x ∈ Icc 0 L, Y x = 1 + ∫ t in (0 : ℝ)..x,
      -a * gapAverage Y t / max (t + gapAverage Y t ^ 2) (d ^ 2))
    (x : ℝ) (hx : x ∈ Icc 0 L) : d ^ 2 ≤ x + gapAverage Y x ^ 2 := by
  rcases le_total (d ^ 2) x with h | h
  · exact h.trans (le_add_of_nonneg_right (sq_nonneg _))
  have lower (t : ℝ) (ht : t ∈ Icc 0 x) : d ≤ Y t := by
    let f (s : ℝ) := -a * gapAverage Y s / max (s + gapAverage Y s ^ 2) (d ^ 2)
    have hb (s : ℝ) (hs' : s ∈ Ι (0 : ℝ) t) : ‖f s‖ ≤ a / d := by
      rw [uIoc_of_le ht.1] at hs'
      exact (Real.norm_eq_abs _).trans_le (gap_driver_size hd ha hs'.1.le _)
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hh
    have ht' := mul_le_mul_of_nonneg_left (ht.2.trans h) (by positivity : 0 ≤ a / d)
    rw [show a / d * d ^ 2 = a * d by field_simp] at ht'
    rw [he t ⟨ht.1, ht.2.trans hx.2⟩]
    unfold f at hh
    linarith [(abs_le.mp hh).1]
  have hh : d ≤ gapAverage Y x := by
    have h1 : Continuous (fun t => Y (x * t)) := by fun_prop
    have e := intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const (y := d)).intervalIntegrable (μ := volume) 0 1)
      (h1.intervalIntegrable _ _) (fun t ht =>
        lower (x * t) ⟨mul_nonneg hx.1 ht.1, mul_le_of_le_one_right hx.1 ht.2⟩)
    simpa [gapAverage, intervalIntegral.integral_const] using e
  nlinarith [hx.1]

/-- For every positive constant a and every finite band one solution
with M(0) = 1 reaches the end of the band. Each intermediate upper
endpoint R has source Y(R). No source has been set in advance. -/
theorem gap_initial (ha : 0 < a) (hl : 0 < L) :
    ∃ Y : ℝ → ℝ, Continuous Y ∧ Y 0 = 1 ∧ ∀ R ∈ Ioc 0 L,
      LadderGap (fun _ => a) R (Y R) (gapAverage Y)
        (fun t => t * (Y t - gapAverage Y t)) := by
  let d := 1 / (a + 1)
  have hd : 0 < d := by unfold d; positivity
  let F (t u : ℝ) := -a * u / max (t + u ^ 2) (d ^ 2)
  have hc (M : ℝ → ℝ) (hm : Continuous M) : Continuous fun t => F t (M t) := by
    unfold F
    exact (continuous_const.mul hm).div (by fun_prop) (fun _ =>
      (lt_of_lt_of_le (sq_pos_of_pos hd) (le_max_right _ _)).ne')
  obtain ⟨Y, hy, he⟩ := gap_volterra (F := F) (c := 6 * a / d ^ 2) hl (by positivity) hc
    (fun t ht => gap_driver_bound (by positivity) ha ht.1)
  have h0 : Y 0 = 1 := by simpa using he 0 ⟨le_rfl, hl.le⟩
  have hs : (a + 1) * d ≤ 1 := le_of_eq (by unfold d; field_simp)
  have hu := floor_inactive ha hd hs hy he
  have hm := gapAverage_continuous hy
  have dy (x : ℝ) (hx : x ∈ Ioo 0 L) :
      HasDerivAt Y (-a * gapAverage Y x / (x + gapAverage Y x ^ 2)) x := by
    have hF := hc _ hm
    have h := intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 x)
      (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt
    refine ((h.const_add 1).congr_deriv ?_).congr_of_eventuallyEq ?_
    · exact congrArg (-a * gapAverage Y x / ·) (max_eq_left (hu x (Ioo_subset_Icc_self hx)))
    · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht using he _ (Ioo_subset_Icc_self ht)
  refine ⟨Y, hy, h0, ?_⟩
  intro R hR
  refine ⟨hR.1, hm.continuousOn, (continuous_id.mul (hy.sub hm)).continuousOn,
    zero_mul _, by ring, ?_, ?_⟩
  · intro x hx
    have hx' := hx.1
    refine (gapAverage_deriv hy hx'.ne').congr_deriv ?_
    field_simp
  · intro x hx
    have hx' := hx.1
    have e := dy x ⟨hx', hx.2.trans_le hR.2⟩
    have hD : 0 < x + gapAverage Y x ^ 2 := by positivity
    refine ((hasDerivAt_id' x).fun_mul (e.sub (gapAverage_deriv hy hx'.ne'))).congr_deriv ?_
    dsimp
    field_simp
    ring

end Zitter.MassScale
