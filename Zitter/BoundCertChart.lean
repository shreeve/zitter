/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertTrial

/-!
# A continuous angle across the first radial node
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

variable {σ δ w X : ℝ} {n m l : ℕ}


/-- Direction of (p,q) on the plane slit along the downward
vertical ray. This branch also represents a single-node shot. -/
def chart (p q : ℝ) :=
  if 0 < q then π / 2 - arctan (p / q)
  else if 0 < p then arctan (q / p) else π + arctan (q / p)

theorem chart_right (p : 0 < x) (y : ℝ) : chart x y = arctan (y / x) := by
  unfold chart
  rw [ite_eq_left p]
  split_ifs with q
  · rw [show x / y = (y / x)⁻¹ by rw [inv_div],arctan_inv_of_pos (div_pos q p)]
    ring
  · rfl

theorem chart_left (p : x < 0) (y : ℝ) : chart x y = π + arctan (y / x) := by
  unfold chart
  split_ifs with q
  · rw [show x / y = (y / x)⁻¹ by rw [inv_div],arctan_inv_of_neg (div_neg_of_pos_of_neg q p)]
    ring
  · linarith
  · rfl

theorem chart_top (x : ℝ) (q : 0 < y) : chart x y = π / 2 - arctan (x / y) := by
  rw [chart,ite_eq_left q]

theorem atan_quotient (p : HasDerivAt P a r) (q : HasDerivAt Q b r) (l : P r ≠ 0) :
    HasDerivAt (fun x => arctan (Q x / P x))
      ((P r * b - a * Q r) / (P r ^ 2 + Q r ^ 2)) r := by
  refine ((hasDerivAt_arctan _).comp r (q.div p l)).congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp

theorem chart_deriv (p : HasDerivAt P a r) (q : HasDerivAt Q b r)
    (s : P r ≠ 0 ∨ 0 < Q r) :
    HasDerivAt (fun x => chart (P x) (Q x))
      ((P r * b - a * Q r) / (P r ^ 2 + Q r ^ 2)) r := by
  rcases s with s|s
  · rcases lt_or_gt_of_ne s with i|i
    · refine ((atan_quotient p q s).const_add π).congr_of_eventuallyEq ?_
      filter_upwards [p.continuousAt.eventually (gt_mem_nhds i)] with x hx
      exact chart_left hx _
    refine (atan_quotient p q s).congr_of_eventuallyEq ?_
    filter_upwards [p.continuousAt.eventually (lt_mem_nhds i)] with x hx
    exact chart_right hx _
  have t := (atan_quotient q p s.ne').const_sub (π / 2)
  rw [show -((Q r * a - b * P r) / (Q r ^ 2 + P r ^ 2)) =
    (P r * b - a * Q r) / (P r ^ 2 + Q r ^ 2) by ring] at t
  refine t.congr_of_eventuallyEq ?_
  filter_upwards [q.continuousAt.eventually (lt_mem_nhds s)] with x hx
  exact chart_top _ hx

end Zitter.BoundElectron.Parity
