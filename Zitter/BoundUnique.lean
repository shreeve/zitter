/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundExistence

/-!
# Simplicity of the lowest radial level, without a node assumption on competitors
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z E : ℝ} {V P Q F G : ℝ → ℝ}

/-- Two regular solutions at the same energy are proportional on the
positive ray if one has a strictly positive upper component. -/
theorem Radial.proportional (h : Radial m E V P Q) (g : Radial m E V F G)
    (d : Regular P Q) (c : Regular F G) (p : ∀ r, 0 < r → 0 < P r) :
    ∃ k : ℝ, k ≠ 0 ∧ ∀ r, 0 < r → F r = k * P r ∧ G r = k * Q r := by
  have w (r : ℝ) (hr : 0 < r) : Q r * F r = P r * G r := by
    have l := (d.leftP.mul c.leftQ).sub (d.leftQ.mul c.leftP)
    have u (s : ℝ) (hs : 0 < s) :
        HasDerivAt (fun t => P t * G t - Q t * F t) 0 s := by
      simpa only [sub_self, zero_add, zero_mul] using h.wronskian g hs
    have a := from_left hr (by simpa using l) u (fun _ _ _ => le_rfl)
    have b := from_left hr (by simpa only [mul_zero, sub_zero, neg_zero] using! l.neg)
      (fun t ht => (u t ht).neg)
      (fun _ _ _ => neg_nonneg.mpr le_rfl)
    exact le_antisymm (sub_nonneg.mp a) (sub_nonpos.mp (neg_nonneg.mp b))
  have f (s : ℝ) (hs : 0 < s) : HasDerivAt (fun t => F t / P t) 0 s := by
    refine ((g.upper _ hs).fun_div (h.upper _ hs) (p _ hs).ne').congr_deriv ?_
    have n : (F s / s - (m + E - V s) * G s) * P s -
        F s * (P s / s - (m + E - V s) * Q s) = 0 := by
      linear_combination (m + E - V s) * w s hs
    rw [n, zero_div]
  let k := F 1 / P 1
  have z (r : ℝ) (hr : 0 < r) : F r = k * P r ∧ G r = k * Q r := by
    have a : F r = k * P r := (div_eq_iff (p r hr).ne').mp
      (isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
        (fun _ hx => (f _ hx).differentiableAt.differentiableWithinAt)
        (fun _ hx => (f _ hx).deriv) hr (mem_Ioi.mpr one_pos))
    refine ⟨a, mul_left_cancel₀ (p r hr).ne' ?_⟩
    rw [← w _ hr, a]
    ring
  refine ⟨k, ?_, z⟩
  intro he
  obtain ⟨r, hr, n⟩ := c.live
  simp [(z r hr).1, (z r hr).2, he] at n

/-- Every regular state at the least energy has the same radial shapes.
The overall amplitude, spin direction and values at nonpositive radii are free. -/
theorem spherical_unique (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hm : 0 < m) (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (e : IsLeast (levels m (shells μ)) E) (h : Eigen m E (shells μ) (spinor F G spinUp))
    (c : Regular F G) :
    E = (orbital μ m).E ∧ ∃ k : ℝ, k ≠ 0 ∧ ∀ r, 0 < r →
      F r = k * (orbital μ m).P r ∧ G r = k * (orbital μ m).Q r := by
  have a := orbital_spec μ hm hz hu
  have i := e.unique a.least
  subst E
  exact ⟨rfl, a.radial.proportional h.radial a.regular c a.pos⟩

end Zitter.BoundElectron
