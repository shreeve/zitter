/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CompactContinuation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Two-sided comparison for the planar system

A weighted spinor amplitude grows at most exponentially in
distance from the central plane. The same comparison controls
the electric and magnetic potentials and their derivatives.
-/
noncomputable section
namespace Zitter.SelfField
open Set Filter Topology Real

variable {f g h : ℝ → ℝ} {a b s t T c : ℝ}

theorem planar_increasing
    (d : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (h : ∀ x ∈ Icc a b, 0 ≤ g x) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun x hx => (d x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => h x (interior_subset hx))

private theorem positive_bound (hs : 0 ≤ s)
    (d : ∀ x ∈ Icc 0 s, HasDerivAt f (g x) x)
    (h : ∀ x ∈ Icc 0 s, g x ≤ c * f x) :
    f s ≤ f 0 * exp (c*s) := by
  let F := fun x => f x * exp (-(c*x))
  have a (x) (hx : x ∈ Icc 0 s) :
      HasDerivAt F (g x * exp (-(c*x)) + f x * (exp (-(c*x)) * -c)) x := by
    simpa only [F, mul_one] using! (d x hx).mul (((hasDerivAt_id' x).const_mul c).neg.exp)
  have b : AntitoneOn F (Icc 0 s) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x hx => (a x hx).continuousAt.continuousWithinAt)
      (fun x hx => (a x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    nlinarith only [mul_le_mul_of_nonneg_right (h x (interior_subset hx))
      (exp_pos (-(c*x))).le]
  have v := b (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  simpa only [F, mul_zero, neg_zero, exp_zero, mul_one, exp_neg, div_one, ← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _)] using v

/-- Outward derivative inequalities on either side of zero give
a uniform bound over the whole interval. -/
theorem planar_exp_bound (hs : s ∈ Icc (-t) t) (ht : t ≤ T) (c₀ : 0 ≤ c)
    (p : 0 ≤ f 0) (d : ∀ x ∈ Icc (-t) t, HasDerivAt f (g x) x)
    (h : ∀ x ∈ Icc (-t) t, (0 ≤ x → g x ≤ c * f x) ∧ (x ≤ 0 → -g x ≤ c * f x)) :
    f s ≤ f 0 * exp (c*T) := by
  have sub (x) (hx : x ≤ T) : f 0 * exp (c*x) ≤ f 0 * exp (c*T) :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx c₀)) p
  obtain ⟨a,b⟩ := hs
  rcases le_total 0 s with e | e
  · refine le_trans (positive_bound (g := g) e ?_ ?_) (sub s (b.trans ht))
    · exact fun x hx => d x ⟨by linarith [hx.1], hx.2.trans b⟩
    exact fun x hx => (h x ⟨by linarith [hx.1], hx.2.trans b⟩).1 hx.1
  · have v (x) (hx : x ∈ Icc 0 (-s)) : -x ∈ Icc (-t) t :=
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have u (x) (hx : x ∈ Icc 0 (-s)) :
        HasDerivAt (fun z => f (-z)) (-g (-x)) x := by
      simpa using! (d _ (v x hx)).comp x (hasDerivAt_id' x).neg
    have w := positive_bound (neg_nonneg.mpr e) u
      (fun x hx => (h _ (v x hx)).2 (neg_nonpos.mpr hx.1))
    rw [neg_neg, neg_zero] at w
    exact w.trans (sub _ (by linarith))

/-- A convex function with vanishing slope at zero is bounded
below there. Its slope points outwards on both half intervals. -/
theorem planar_floor (hs : s ∈ Icc (-t) t) (z : g 0 = 0)
    (d : ∀ x ∈ Icc (-t) t, HasDerivAt f (g x) x)
    (p : ∀ x ∈ Icc (-t) t, HasDerivAt g (h x) x)
    (r : ∀ x ∈ Icc (-t) t, 0 ≤ h x) :
    f 0 ≤ f s ∧ (0 ≤ s → 0 ≤ g s) ∧ (s ≤ 0 → g s ≤ 0) := by
  have ht : 0 ≤ t := by linarith [hs.1, hs.2]
  have w : 0 ∈ Icc (-t) t := ⟨neg_nonpos.mpr ht, ht⟩
  have m := planar_increasing p r
  refine ⟨?_, fun e => z ▸ m w hs e, fun e => z ▸ m hs w e⟩
  rcases le_total 0 s with e | e
  · have i := Icc_subset_Icc w.1 hs.2
    have l := planar_increasing (fun x hx => d x (i hx))
      (fun x hx => z ▸ m w (i hx) hx.1)
    exact l (left_mem_Icc.mpr e) (right_mem_Icc.mpr e) e
  · have i := Icc_subset_Icc hs.1 w.2
    have l : AntitoneOn f (Icc s 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (fun x hx => (d x (i hx)).continuousAt.continuousWithinAt)
        (fun x hx => (d x (i (interior_subset hx))).hasDerivWithinAt)
        (fun x hx => z ▸ m (i (interior_subset hx)) w (interior_subset hx).2)
    exact l (left_mem_Icc.mpr e) (right_mem_Icc.mpr e) e

/-- Once the acceleration is bounded by a multiple of the potential,
the potential and its slope are bounded on each finite interval. -/
theorem planar_pair_bound (hs : s ∈ Icc (-t) t) (ht : t ≤ T) (c₀ : 0 ≤ c)
    (d : ∀ x ∈ Icc (-t) t, HasDerivAt f (g x) x)
    (p : ∀ x ∈ Icc (-t) t, HasDerivAt g (h x) x)
    (r : ∀ x ∈ Icc (-t) t, 0 ≤ f x ∧ 0 ≤ h x ∧ h x ≤ c * f x) :
    f s ^ 2 + g s ^ 2 ≤ (f 0 ^ 2 + g 0 ^ 2) * exp ((1+c)*T) := by
  have v (x) (hx : x ∈ Icc (-t) t) :
      HasDerivAt (fun y => f y ^ 2 + g y ^ 2) (2 * g x * (f x + h x)) x := by
    convert ((d x hx).fun_pow 2).add ((p x hx).fun_pow 2) using 1
    ring
  apply planar_exp_bound hs ht (by positivity) (by positivity) v
  intro x hx
  obtain ⟨a,b,e⟩ := r x hx
  have l : |2 * g x * (f x + h x)| ≤ (1+c) * (f x ^ 2 + g x ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_nonneg (add_nonneg a b)]
    calc
      _ ≤ 2 * |g x| * (f x + c * f x) :=
        mul_le_mul_of_nonneg_left (add_le_add_right e _) (by positivity)
      _ ≤ _ := by
        have u := mul_nonneg (add_nonneg zero_le_one c₀) (sq_nonneg (f x - |g x|))
        nlinarith only [u, sq_abs (g x), congrArg (c * ·) (sq_abs (g x))]
  exact ⟨fun _ => (abs_le.mp l).2, fun _ => neg_le.mp (abs_le.mp l).1⟩

end Zitter.SelfField
