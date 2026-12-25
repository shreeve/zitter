/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundScreenRotation

/-!
# Rigidity of a first-order comparison with singular coefficients
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {Z q a₀ E₀ e₀ : ℝ} {W F G Y : ℝ → ℝ}

variable {C H : ℝ → ℝ}

private theorem left_wall (hr : 0 < r)
    (l : Tendsto F (𝓝[>] 0) (𝓝 0)) (d : ∀ x, 0 < x → HasDerivAt F (G x) x)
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
    · rw [mul_neg,neg_neg]
      exact mul_nonneg (mul_nonneg two_pos.le (le_max_right _ _)) (w x hx u p)
    rw [max_eq_right (neg_nonpos.mpr p),mul_zero,zero_mul,neg_zero]
  by_contra! y
  rw [positiveSq,max_eq_left (neg_pos.mpr y).le,neg_nonneg] at h
  exact (mul_pos (neg_pos.mpr y) (neg_pos.mpr y)).not_ge h

/-- A nonnegative forcing term in w' = Cw + H is impossible unless
it vanishes. C may be unbounded at either end. -/
theorem line_rigidity (l : Tendsto F (𝓝[>] 0) (𝓝 0)) (u : Tendsto F atTop (𝓝 0))
    (d : ∀ r, 0 < r → HasDerivAt F (C r * F r + H r) r)
    (g : ContinuousOn C (Ioi 0)) (i : ∀ᶠ r in 𝓝[>] 0, C r ≤ 0)
    (j : ∀ᶠ r in atTop, 0 ≤ C r) (p : ∀ r, 0 < r → 0 ≤ H r) :
    ∀ r, 0 < r → H r = 0 := by
  obtain ⟨a,ha,y⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp i
  obtain ⟨b,z⟩ := eventually_atTop.1 j
  let W := fun x => exp (-(∫ t in (1 : ℝ)..x, C t))
  have w (r : ℝ) (hr : 0 < r) : HasDerivAt (fun x => W x * F x) (W r * H r) r := by
    have t : IntervalIntegrable C volume 1 r :=
      ContinuousOn.intervalIntegrable (g.mono (fun _ v => (lt_min one_pos hr).trans_le v.1))
    have e := intervalIntegral.integral_hasDerivAt_right t
      (g.stronglyMeasurableAtFilter isOpen_Ioi r hr) (g.continuousAt (lt_mem_nhds hr))
    refine (e.neg.exp.mul (d r hr)).congr_deriv ?_
    simp only [Pi.neg_apply,W]
    ring
  have m : MonotoneOn (fun r => W r * F r) (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
      (fun _ hx => (w _ hx).continuousAt.continuousWithinAt)
      (fun _ hx => (w _ (interior_subset hx)).hasDerivWithinAt) ?_
    exact fun _ hx => mul_nonneg (exp_pos _).le (p _ (interior_subset hx))
  have h (r : ℝ) (hr : 0 < r) : W r * F r = 0 := by
    have v := lt_min (mem_Ioi.mp ha) hr
    have t := hr.trans_le (le_max_right b r)
    have c₁ : 0 ≤ F (min a r) := left_wall v l d (fun x hx xr q =>
      add_nonneg (mul_nonneg_of_nonpos_of_nonpos (y ⟨hx,xr.trans (min_le_left _ _)⟩) q.le)
        (p x hx))
    have c₂ : F (max b r) ≤ 0 := right_wall t u d (fun x xr q =>
      add_nonneg (mul_nonneg (z _ ((le_max_left _ _).trans xr)) q.le) (p x (t.trans_le xr)))
    exact le_antisymm ((m hr t (le_max_right _ _)).trans
      (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le c₂))
      ((mul_nonneg (exp_pos _).le c₁).trans (m v hr (min_le_right _ _)))
  intro r hr
  have x : HasDerivAt (fun t => W t * F t) 0 r :=
    (hasDerivAt_const r 0).congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds hr] with x hx using h x hx)
  exact (mul_eq_zero.mp ((w _ hr).unique x)).resolve_left (exp_pos _).ne'

end Zitter.BoundElectron
