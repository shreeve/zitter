/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityTop

/-!
# The positive-index phase stays below its final direction
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {n : ℕ}

theorem edge_sin (i : e ∈ Ico (0 : ℝ) 1) : 0 < sin (2 * edge e) :=
  sin_pos_of_pos_of_lt_pi (mul_pos two_pos (edge_bounds i).1)
    (by linarith only [(edge_bounds i).2,pi_pos])

theorem edge_field (v : Electric z V Z) (hk : 0 < k) (i : e ∈ Ico (0 : ℝ) 1)
    (hr : 0 < r) (l : edge e + n * π ≤ x) (u : x ≤ π / 4 + n * π) :
    0 < phaseField k e V r x := by
  let y := x - n * π
  have b : edge e ≤ y := le_sub_iff_add_le.mpr l
  have c : y ≤ π / 4 := sub_le_iff_le_add.mpr u
  have p := (edge_bounds i).1.trans_le b
  have a := phase_cos_order (x := edge e) (y := y)
    ⟨(edge_bounds i).1.le,by linarith only [(edge_bounds i).2,pi_pos]⟩
    ⟨p.le,by linarith only [c,pi_pos]⟩ b
  rw [edge_cos i] at a
  have j := sin_pos_of_pos_of_lt_pi (mul_pos two_pos p) (by linarith only [c,pi_pos])
  rw [show x = y + n * π by simp [y],shift_field,phaseField]
  exact add_pos_of_nonneg_of_pos (by linarith only [a,(v.box _ hr).2])
    (mul_pos (div_pos hk hr) j)

theorem Mode.under (h : Mode k n e V F) (v : Electric z V Z) (hk : 0 < k)
    (hr : 0 < r) : F r < edge e + n * π := by
  have m (x : ℝ) (hx : 0 < x) : F x ≤ edge e + n * π := by
    by_contra! a
    apply a.not_ge
    apply ge_of_tendsto h.far
    filter_upwards [eventually_ge_atTop x] with s hs
    exact (phase_up hx hs h.step (fun _ ht =>
      (edge_field v hk h.energy (hx.trans_le ht.1) a.le (h.bounds v hx).2.2).le)).1 le_rfl
  refine (m r hr).lt_of_ne ?_
  intro a
  have j : IsLocalMax F r := by
    filter_upwards [lt_mem_nhds hr] with x hx using (m _ hx).trans a.ge
  exact (edge_field v hk h.energy hr a.ge (h.bounds v hr).2.2).ne'
    (j.hasDerivAt_eq_zero (h.step _ hr))

end Zitter.BoundElectron.Parity
