/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundAngularFlux

/-!
# The occupied channel is the only one realizing the least regular level
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z k E r c : ℝ} {V P Q : ℝ → ℝ} {a : Orbital}

theorem angular_barrier (h : k ≤ -1 ∨ 1 ≤ k) :
    ∃ c, (c = 0 ∨ 1 ≤ k) ∧ ∀ y r T u, 0 < y → 0 < r → 0 < T → 0 < u →
      0 ≤ barrierCost k c y r T u ∧ (barrierCost k c y r T u = 0 → k = -1) := by
  rcases h with i|i
  · refine ⟨0, Or.inl rfl, fun y r T u hy hr _ _ => ?_⟩
    simp only [barrierCost, zero_mul, zero_div, add_zero]
    have b : 0 ≤ 0 - k - 1 := by linarith
    refine ⟨by positivity, fun e => ?_⟩
    by_contra n
    have := b.lt_of_ne (by intro he; apply n; linarith)
    exact (by positivity : 0 < 2 * (0 - k - 1) * y / r).ne e.symm
  refine ⟨k + 1, Or.inr i, fun y r T u hy hr ht hu => ?_⟩
  have w : 0 < k := by linarith
  have d : 0 ≤ 2 * k - (k + 1) := by linarith
  have n : 0 < barrierCost k (k + 1) y r T u := by
    unfold barrierCost
    rw [show k + 1 - k - 1 = 0 by ring, mul_zero, zero_mul, zero_div]
    positivity
  exact ⟨n.le, fun x => (n.ne x.symm).elim⟩

theorem Channel.flux_continuous (h : Channel k m E V P Q) (f : Fits m z V a) (c : ℝ) :
    ContinuousOn (angularFlux m a V P Q c) (Ioi 0) := by
  have p : ContinuousOn P (Ioi 0) := fun _ hr =>
    (h.upper _ hr).continuousAt.continuousWithinAt
  have q : ContinuousOn Q (Ioi 0) := fun _ hr =>
    (h.lower _ hr).continuousAt.continuousWithinAt
  have y : ContinuousOn (fun r => a.Q r / a.P r) (Ioi 0) :=
    fun _ hr => (f.radial.ratio_deriv hr (f.pos _ hr)).continuousAt.continuousWithinAt
  have v : ContinuousOn (angularScale m a.E V) (Ioi 0) :=
    (continuousOn_const.mul continuousOn_id).add (f.concave.continuousOn isOpen_Ioi)
  exact ((p.mul q).sub (y.mul (p.pow 2))).add
    (continuousOn_const.mul ((p.pow 2).div v (fun _ hr => (f.scale_pos hr).ne')))

/-- All real angular indices of absolute value at least one, all radial
node counts, no extra integrability or asymptotic conditions. Equality
requires k = -1, the 1s channel in the sign convention used here. -/
theorem Fits.least_channel (f : Fits m z V a) (h : Channel k m E V P Q)
    (b : Regular P Q) (e : -m < E) : a.E ≤ E ∧ (a.E = E → k = -1) := by
  rcases lt_or_ge a.E E with i|i
  · exact ⟨i.le, fun j => (i.ne j).elim⟩
  obtain ⟨c, hc, y⟩ := angular_barrier h.index
  obtain ⟨l, j⟩ := f.angular_limits h b e i hc
  have d (r : ℝ) (hr : 0 < r) (u : ℝ) (hu : 0 < u) :=
    y _ _ _ _ (div_pos (f.small_pos hr) (f.pos r hr)) hr (f.scale_pos hr) hu
  have v (r : ℝ) (hr : 0 < r) : 0 < m + E - V r := by linarith [(f.bounds _ hr).2]
  have t := right_rigidity l j (h.flux_continuous f c) (fun r hr => by
    obtain ⟨u, hu, du⟩ := f.scale_right hr
    refine ⟨_, h.angular_flux f c hr du, ?_⟩
    exact sub_nonpos.mpr ((sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr i) (by positivity)) (sq_nonneg _)).trans
      (mul_nonneg (v _ hr).le (sq_nonneg _)))).trans (mul_nonneg (d r hr u hu).1 (sq_nonneg _))))
  obtain ⟨r, hr, live⟩ := b.live
  obtain ⟨u, hu, du⟩ := f.scale_right hr
  have w := t _ hr _ (h.angular_flux f c hr du)
  let x := a.Q r / a.P r - c / angularScale m a.E V r
  have p : P r ≠ 0 := by
    intro n
    have q := live.resolve_left (not_ne_iff.mpr n)
    rw [n] at w
    norm_num at w
    exact (v _ hr).ne' (w.resolve_right q)
  have a' := mul_nonneg (v _ hr).le (sq_nonneg (Q r - x * P r))
  have b' := mul_nonneg (d _ hr u hu).1 (sq_nonneg (P r))
  have s : 0 < (1 + x ^ 2) * P r ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_ne_zero p)
  have o : a.E ≤ E := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ s
    unfold x at *
    linarith only [w, a', b']
  refine ⟨o, fun he => (d _ hr u hu).2 ?_⟩
  apply (mul_eq_zero.mp (show barrierCost k c (a.Q r / a.P r) r
    (angularScale m a.E V r) u * P r ^ 2 = 0 from ?_)).resolve_right (pow_ne_zero 2 p)
  rw [← he, sub_self, zero_mul] at w
  rw [← he] at a'
  unfold x at a'
  linarith only [w, a', b']

/-- The union of the separated regular levels over all physical angular
channels, with the lower continuum and its edge excluded. -/
def partialLevels (m : ℝ) (V : ℝ → ℝ) : Set ℝ :=
  {E | -m < E ∧ ∃ (k : ℤ) (P Q : ℝ → ℝ), Channel k m E V P Q ∧ Regular P Q}

theorem Fits.least_all (f : Fits m z V a) : IsLeast (partialLevels m V) a.E := by
  refine ⟨⟨f.above, -1, a.P, a.Q, ?_, f.regular⟩, ?_⟩
  · simpa using f.radial.channel
  rintro E ⟨e, k, P, Q, h, b⟩
  exact (f.least_channel h b e).1

theorem partial_not_below (m : ℝ) (V : ℝ → ℝ) : -m ∉ partialLevels m V :=
  fun h => (lt_irrefl _) h.1

end Zitter.BoundElectron
