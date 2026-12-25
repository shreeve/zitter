/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundChannelSquare

/-!
# A minimum and strict comparison in each angular channel
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k E e z r x y a b s t u : ℝ} {V F G P Q : ℝ → ℝ}

variable {m : ℝ} {A D : ℝ → ℝ}

variable {W : ℝ → ℝ}

/-- Compare the positive-upper solution with any regular test state for a
weaker attractive source. A tie forces both proportionality and equality
of the potentials everywhere away from zero. -/
theorem Channel.compare (h : Channel k m E V P Q) (l : Regular P Q)
    (hm : 0 < m) (he : 0 ≤ E) (v : Source V)
    (p : ∀ r, 0 < r → 0 < P r ∧ Q r ≤ P r ∧ (k < 0 → 0 ≤ Q r))
    (g : Channel k m e W A D) (b : Regular A D) (w : Source W) (n : -m < e)
    (a : ∀ r, 0 < r → V r ≤ W r) :
    E ≤ e ∧ (e = E → EqOn V W (Ioi 0) ∧ ∃ C : ℝ, C ≠ 0 ∧
      ∀ r, 0 < r → A r = C * P r ∧ D r = C * Q r) := by
  rcases lt_or_ge E e with y|y
  · exact ⟨y.le, fun t => False.elim (y.ne t.symm)⟩
  have z : Tendsto (angularScale m E V) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_id.const_mul_atTop (add_pos_of_pos_of_nonneg hm he))
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr hr.le) (v.nonpos hr))
  have lo := h.square_end l hm he v p self_mem_nhdsWithin b.leftP b.leftQ
    (g.square_start b n y w a)
  have hi := h.square_end l hm he v p (eventually_gt_atTop _) b.rightP b.rightQ
    (fun _ => (b.rightP.pow 2).div_atTop z)
  have i (r : ℝ) (hr : 0 < r) : 0 < m + e - W r := by linarith only [n, w.nonpos hr]
  have j (r : ℝ) (hr : 0 < r) :
      (e - E + V r - W r) * (1 + (Q r / P r) ^ 2) * A r ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [y,a r hr]) (by positivity))
      (sq_nonneg _)
  have o := vanish_of_decreasing lo hi (fun r hr => h.index_square g hr (p r hr).1)
    (fun r hr => sub_nonpos.mpr ((j r hr).trans (mul_nonneg (i r hr).le (sq_nonneg _))))
  have t (r : ℝ) (hr : 0 < r) :
      D r = Q r / P r * A r ∧ (A r ≠ 0 → E = e ∧ V r = W r) := by
    have eq := sub_eq_zero.mp (o r hr).2
    have s := nonpos_of_mul_nonpos_right (eq ▸ j r hr) (i r hr)
    refine ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm s (sq_nonneg _))), ?_⟩
    intro u
    have l₁ := nonneg_of_mul_nonneg_left
      (show 0 ≤ (e - E + V r - W r) * (1 + (Q r / P r) ^ 2) * A r ^ 2 from
        (mul_nonneg (i r hr).le (sq_nonneg _)).trans eq.ge) (sq_pos_of_ne_zero u)
    have l₂ := nonneg_of_mul_nonneg_left l₁ (by positivity)
    constructor <;> linarith only [l₂, y, a r hr]
  obtain ⟨r, hr, q⟩ := b.live
  have ar : A r ≠ 0 := by
    intro h₁
    exact (q.resolve_left (not_not.mpr h₁)) (by rw [(t r hr).1, h₁, mul_zero])
  have en := (t r hr).2 ar
  refine ⟨en.1.le, fun eq => ?_⟩
  let C := A r / P r
  have cp : C ≠ 0 := div_ne_zero ar (p _ hr).1.ne'
  have d (x : ℝ) (hx : 0 < x) : HasDerivAt (fun t => A t / P t) 0 x := by
    have l := (p x hx).1.ne'
    refine ((g.upper x hx).fun_div (h.upper x hx) l).congr_deriv ?_
    rw [(t x hx).1, eq]
    by_cases na : A x = 0
    · simp [na]
    rw [((t x hx).2 na).2]
    field_simp
    ring
  have m₁ (x : ℝ) (hx : 0 < x) : A x = C * P x :=
    (div_eq_iff (p x hx).1.ne').mp
      (isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
        (fun _ hy => (d _ hy).differentiableAt.differentiableWithinAt)
        (fun _ hy => (d _ hy).deriv) hx hr)
  refine ⟨fun x hx => ((t x hx).2 (by rw [m₁ x hx]; exact mul_ne_zero cp (p _ hx).1.ne')).2,
    C, cp, fun x hx => ⟨m₁ x hx, ?_⟩⟩
  rw [(t x hx).1, m₁ x hx]
  have y₁ := (p x hx).1
  field_simp

end Zitter.BoundElectron
