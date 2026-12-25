/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPhaseMatch

/-!
# Vanishing of the radial pair at the origin
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k E e z r x y a b s t u : ℝ} {V F G P Q : ℝ → ℝ}

variable {c R : ℝ}

/-- Logarithmic derivative of the length of the radial pair. -/
def lengthSlope (k : ℝ) (F : ℝ → ℝ) (r : ℝ) :=
  -k * cos (2 * F r) / r - sin (2 * F r)

/-- An overall normalization is fixed by choosing length one at radius one. -/
def logLength (k : ℝ) (F : ℝ → ℝ) (r : ℝ) := ∫ x in (1 : ℝ)..r, lengthSlope k F x

theorem length_step (d : ∀ r, 0 < r → HasDerivAt F (phaseField k E V r (F r)) r) (hr : 0 < r) :
    HasDerivAt (logLength k F) (lengthSlope k F r) r := by
  have c : ContinuousOn F (Ioi 0) := fun x hx => (d _ hx).continuousAt.continuousWithinAt
  have h : ContinuousOn (lengthSlope k F) (Ioi 0) := by
    unfold lengthSlope
    fun_prop (disch := intro x hx; exact (mem_Ioi.mp hx).ne')
  have t : IntervalIntegrable (lengthSlope k F) volume 1 r :=
    ContinuousOn.intervalIntegrable (h.mono (fun _ i => (lt_min one_pos hr).trans_le i.1))
  exact intervalIntegral.integral_hasDerivAt_right t
    (h.stronglyMeasurableAtFilter isOpen_Ioi r hr) (h.continuousAt (lt_mem_nhds hr))

theorem log_left {u : ℝ} (hu : 0 < u) (hr : 0 < R)
    (d : ∀ x, 0 < x → HasDerivAt F (G x) x)
    (h : ∀ x, 0 < x → x ≤ R → u / x - 1 ≤ G x) :
    Tendsto F (𝓝[>] 0) atBot := by
  let H := fun r => F r - u * log r + r
  have i (r : ℝ) (p : 0 < r) : HasDerivAt H (G r - u * r⁻¹ + 1) r :=
    ((d r p).sub ((hasDerivAt_log p.ne').const_mul u)).add (hasDerivAt_id' _)
  have j : MonotoneOn H (Ioc 0 R) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
      (fun _ u => (i _ u.1).continuousAt.continuousWithinAt)
      (fun _ u => (i _ (interior_subset u).1).hasDerivWithinAt) ?_
    intro x hx
    have t : x ∈ Ioc (0 : ℝ) R := interior_subset hx
    rw [← div_eq_mul_inv]
    linarith only [h x t.1 t.2]
  rw [tendsto_atBot]
  intro y
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr),
    tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot ((y - H R) / u))] with x hx hR hy
  have t := j (show x ∈ Ioc (0 : ℝ) R from ⟨hx, (mem_Iio.mp hR).le⟩)
    ⟨hr, le_rfl⟩ (mem_Iio.mp hR).le
  change F x - u * log x + x ≤ H R at t
  linarith only [t, mem_Ioi.mp hx, (le_div_iff₀ hu).mp hy]

theorem phase_left (hk : k ≤ -1 ∨ 1 ≤ k) (p : 0 < c) (u : c < π / 4) (hr : 0 < R)
    (d : ∀ r, 0 < r → HasDerivAt F (phaseField k E V r (F r)) r)
    (v : ∀ x, 0 < x → x ≤ R → F x ∈ Icc (startAngle k) (startAngle k + c)) :
    Tendsto (logLength k F) (𝓝[>] 0) atBot := by
  have y : 0 < cos (2 * c) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have a : 1 ≤ |k| := by rw [le_abs]; rcases hk with i|i <;> grind
  apply log_left (mul_pos (zero_lt_one.trans_le a) y) hr (fun x h => length_step d h)
  intro x h l
  have t := v _ h l
  have s := (start_turn k (F x - startAngle k)).2
  rw [add_sub_cancel] at s
  have j := cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ 2 * (F x - startAngle k) by linarith only [t.1])
    (show 2 * c ≤ π by linarith [pi_pos]) (by linarith only [t.2])
  rw [lengthSlope, s]
  exact sub_le_sub (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left j (abs_nonneg _)) h.le) (sin_le_one _)

end Zitter.BoundElectron
