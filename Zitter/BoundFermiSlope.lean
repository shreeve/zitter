/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundDensityCrossing

/-!
# The two-parameter Fermi comparison by divided slopes
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m n a b c d z u v x y r : ℝ}

/-- Reciprocal of a Fermi volume profile, with a positive scale u.
The diffuseness is a and the half-density parameter is c. -/
def fermiInverse (u a c r : ℝ) := u * (1 + exp ((r - c) / a))

theorem fermiInverse_pos (p : 0 < u) (a c r : ℝ) : 0 < fermiInverse u a c r := by
  unfold fermiInverse
  positivity

theorem fermiInverse_deriv (u a c r : ℝ) :
    HasDerivAt (fermiInverse u a c) (u / a * exp ((r - c) / a)) r := by
  refine (((((hasDerivAt_id' r).sub_const c).div_const a).exp.const_add 1).const_mul
    u).congr_deriv ?_
  ring

def slopeFactor (u v a b c d r : ℝ) :=
  u / a - v / b * exp ((r - d) / b - (r - c) / a)

theorem slope_factor (u v a b c d r : ℝ) :
    HasDerivAt (fun x => fermiInverse u a c x - fermiInverse v b d x)
      (slopeFactor u v a b c d r * exp ((r - c) / a)) r := by
  refine ((fermiInverse_deriv u a c r).fun_sub (fermiInverse_deriv v b d r)).congr_deriv ?_
  rw [slopeFactor, sub_mul, mul_assoc (v / b), ← Real.exp_add, sub_add_cancel]

theorem slope_falls (a' : b ≤ a) (p : 0 < b) (v' : 0 < v) (u c d : ℝ) :
    Antitone (slopeFactor u v a b c d) := by
  intro x y h
  unfold slopeFactor
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  simp only [div_eq_mul_inv]
  have w : (y - x) / a ≤ (y - x) / b :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr h) p a'
  simp only [div_eq_mul_inv] at w
  linarith only [w]

/-- The softer profile can be smaller only on a single interval. -/
theorem fermi_middle (a' : b ≤ a) (p : 0 < b) (v' : 0 < v)
    (i : x ≤ r) (j : r ≤ y)
    (l : fermiInverse v b d x < fermiInverse u a c x)
    (h : fermiInverse v b d y < fermiInverse u a c y) :
    fermiInverse v b d r < fermiInverse u a c r := by
  let F := fun t => fermiInverse u a c t - fermiInverse v b d t
  let G := slopeFactor u v a b c d
  have q (t : ℝ) : HasDerivAt F (G t * exp ((t - c) / a)) t := slope_factor _ _ _ _ _ _ t
  have k := slope_falls a' p v' u c d
  apply sub_pos.mp
  rcases le_total (G r) 0 with w|w
  · have t : AntitoneOn F (Ici r) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun _ _ => (q _).continuousAt.continuousWithinAt)
      (fun _ _ => (q _).hasDerivWithinAt)
      (fun _ hs => mul_nonpos_of_nonpos_of_nonneg ((k (interior_subset hs)).trans w) (exp_pos _).le)
    exact (sub_pos.mpr h).trans_le (t (mem_Ici.mpr le_rfl) j j)
  have t : MonotoneOn F (Iic r) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic _)
    (fun _ _ => (q _).continuousAt.continuousWithinAt)
    (fun _ _ => (q _).hasDerivWithinAt)
    (fun _ hs => mul_nonneg (w.trans (k (interior_subset hs))) (exp_pos _).le)
  exact (sub_pos.mpr l).trans_le (t i (mem_Iic.mpr le_rfl) i)

theorem fermiInverse_unique (p : 0 < u) (q : 0 < v) (ha : 0 < a) (hb : 0 < b)
    (e : EqOn (fermiInverse u a c) (fermiInverse v b d) (Ioi 0)) :
    a = b ∧ c = d ∧ u = v := by
  have h (r : ℝ) (hr : 0 < r) : u / a * exp ((r - c) / a) = v / b * exp ((r - d) / b) :=
    (fermiInverse_deriv u a c r).unique ((fermiInverse_deriv v b d r).congr_of_eventuallyEq
      (by filter_upwards [lt_mem_nhds hr] with t ht using e ht))
  have i := h 1 one_pos
  have j := h 2 two_pos
  rw [show (2 - c) / a = (1 - c) / a + 1 / a by ring, exp_add, ← mul_assoc, i,
    show (2 - d) / b = (1 - d) / b + 1 / b by ring, exp_add, ← mul_assoc] at j
  have f := exp_injective (mul_left_cancel₀
    (show v / b * exp ((1 - d) / b) ≠ 0 by positivity) j)
  have w : a = b := by field_simp at f; linarith
  subst b
  have g := e (mem_Ioi.mpr one_pos)
  unfold fermiInverse at g
  field_simp at i
  have n : u = v := by linarith only [i, g]
  subst v
  have s := exp_injective (mul_left_cancel₀ (show u / a ≠ 0 by positivity) (h 1 one_pos))
  field_simp at s
  exact ⟨rfl, by linarith, rfl⟩

end Zitter.BoundElectron
