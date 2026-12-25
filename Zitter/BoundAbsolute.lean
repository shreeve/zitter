/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTransfer

/-!
# An explicit L1 comparison with the point-ion radial law
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {L t R : ℝ} {D X Y : ℝ → ℝ}

private def primitive (L t R : ℝ) (D : ℝ → ℝ) (r : ℝ) :=
  if r < R then innerTest L t R r * D r else R * D r

theorem inner_cont (L t R : ℝ) : Continuous (innerTest L t R) := by
  by_cases j : t * R ≤ L + 2
  · simp only [funext (fun r => show innerTest L t R r =
      r * (1 + t * (r - R) / (L + 2)) by simp [innerTest, j])]
    fun_prop
  · have z : innerTest L t R = fun _ => 0 := by funext x; simp [innerTest, j]
    rw [z]
    exact continuous_const

private theorem primitive_cont (z : D R = 0) (L t : ℝ) {r : ℝ} (h : ContinuousAt D r) :
    ContinuousAt (primitive L t R D) r := by
  have a := (inner_cont L t R).continuousAt.mul h
  have b := continuousAt_const (y := R) |>.mul h
  rcases lt_trichotomy r R with w|w|w
  · exact a.congr (by filter_upwards [gt_mem_nhds w] with x hx using
      (ite_eq_left (mem_Iio.mp hx)).symm)
  · subst r
    have aa : Tendsto (fun r => innerTest L t R r * D r) (𝓝 R) (𝓝 0) := by
      exact (show Tendsto (innerTest L t R * D) (𝓝 R) (𝓝 0) by
        simpa only [z, mul_zero, Pi.mul_apply] using a.tendsto)
    have bb : Tendsto (fun r => R * D r) (𝓝 R) (𝓝 0) := by
      exact (show Tendsto ((fun _ => R) * D) (𝓝 R) (𝓝 0) by
        simpa only [z, mul_zero, Pi.mul_apply] using b.tendsto)
    rw [ContinuousAt, show primitive L t R D R = 0 by simp [primitive, z]]
    apply tendsto_def.mpr
    intro s hs
    filter_upwards [aa hs, bb hs] with x hx hy
    change primitive L t R D x ∈ s
    unfold primitive
    split <;> assumption
  · exact b.congr (by filter_upwards [lt_mem_nhds w] with x hx using
      (ite_eq_right (mem_Ioi.mp hx).not_gt).symm)

/-- If D has integral zero, changes sign from minus to plus at R, and
D' = (L/r - t) D + X, a positive source term rX ≤ (2-L+tr)Y implies
half the L1 distance is at most twice the total Y. The crossing radius
does not occur in the answer. -/
theorem transfer_abs (hl : 0 ≤ L) (hu : L < 2) (ht : 0 < t)
    (hr : 0 < R) (hz : D R = 0) (hi : IntegrableOn D (Ioi 0))
    (total : (∫ r in Ioi (0 : ℝ), D r) = 0) (yi : IntegrableOn Y (Ioi 0))
    (left : Tendsto D (𝓝[>] 0) (𝓝 0)) (right : Tendsto D atTop (𝓝 0))
    (neg : ∀ r, 0 < r → r < R → D r ≤ 0) (pos : ∀ r, R < r → 0 ≤ D r)
    (de : ∀ r, 0 < r → HasDerivAt D ((L / r - t) * D r + X r) r)
    (q : ∀ r, 0 < r → 0 ≤ X r ∧ 0 ≤ Y r ∧ r * X r ≤ (2 - L + t * r) * Y r) :
    (∫ r in Ioi (0 : ℝ), |D r|) ≤ 4 * ∫ r in Ioi (0 : ℝ), Y r := by
  let K := 2 - L + t * R
  let c := ((L + 2 - t * R) / 2 - (t * R - L)) / 2
  let B := fun r => K * Y r + c * D r - K / 4 * |D r|
  have j := yi.integrable.const_mul K
  have k := hi.integrable.const_mul c
  have b := hi.integrable.abs.const_mul (K / 4)
  have jk : IntegrableOn (fun r => K * Y r + c * D r) (Ioi 0) := j.add k
  have i : IntegrableOn B (Ioi 0) := jk.integrable.sub b
  have h0 : primitive L t R D 0 = 0 := by simp [primitive, hr, innerTest]
  have out : 0 ≤ ∫ r in Ioi (0 : ℝ), B r := by
    refine split_ray hr ?_ h0 (fun r h => primitive_cont hz L t (de r h).continuousAt) ?_ i ?_
    · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, h0]
      have s := ((inner_cont L t R).continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.mul left
      rw [mul_zero] at s
      apply s.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with x hx
      rw [primitive, ite_eq_left (mem_Iio.mp hx)]
    · have s := right.const_mul R
      rw [mul_zero] at s
      exact s.congr' (by filter_upwards [eventually_ge_atTop R] with x hx using
        (ite_eq_right (not_lt.mpr hx)).symm)
    · intro r r' ne
      obtain ⟨u, v, w⟩ := q r r'
      rcases ne.lt_or_gt with h|h
      · obtain ⟨A, da, p⟩ := test_left hl hu ht r' h (neg r r' h) u v w
        refine ⟨_, (da.mul (de r r')).congr_of_eventuallyEq ?_, ?_⟩
        · filter_upwards [gt_mem_nhds h] with x hx using ite_eq_left (mem_Iio.mp hx)
        · unfold B K c
          rw [abs_of_nonpos (neg r r' h)]
          linarith only [p]
      · refine ⟨_, ((de r r').const_mul R).congr_of_eventuallyEq ?_, ?_⟩
        · filter_upwards [lt_mem_nhds h] with x hx using ite_eq_right (mem_Ioi.mp hx).not_gt
        · unfold B K c
          rw [abs_of_nonneg (pos r h)]
          linarith only [test_right hl hu hr h (pos r h) v w]
  unfold B at out
  rw [integral_sub jk b, integral_add j k, integral_const_mul, integral_const_mul,
    integral_const_mul, total] at out
  apply le_of_mul_le_mul_left _ (show 0 < K by unfold K; linarith [mul_pos ht hr])
  linarith

end Zitter.BoundElectron
