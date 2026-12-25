/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityFar

/-!
# The radial label and the finite-norm wave at that energy
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

variable {n m : ℕ}

theorem shift_field (k e : ℝ) (V : ℝ → ℝ) (r x : ℝ) (n : ℕ) :
    phaseField k e V r (x + n * π) = phaseField k e V r x := by
  rw [phaseField,phaseField,show 2 * (x + n * π) = 2 * x + n * (2 * π) by ring,
    sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi]

theorem tail_limit (v : Electric z V Z) (n : ℕ)
    (d : ∀ r, 0 < r → HasDerivAt F (phaseField k e V r (F r)) r)
    (t : ∀ᶠ r in atTop, F r ∈ Icc (n * π) (π / 4 + n * π)) :
    Tendsto F atTop (𝓝 (edge e + n * π)) := by
  have w := edge_limit (k := k) (e := e) (F := fun x => F x - n * π) v (by
    intro r hr
    refine ((d _ hr).sub_const _).congr_deriv ?_
    rw [← shift_field k e V r (F r - n * π) n,sub_add_cancel]) (by
      filter_upwards [t] with r hr
      exact ⟨sub_nonneg.mpr hr.1,sub_le_iff_le_add.mpr (by linarith only [hr.2,pi_pos])⟩)
  simpa using! w.add_const (n * π)

/-- n counts the positive half-turns of the phase before reaching
the decaying direction at infinity. -/
structure Mode (k : ℝ) (n : ℕ) (e : ℝ) (V F : ℝ → ℝ) : Prop extends Shot k e V F where
  energy : e ∈ Ico (0 : ℝ) 1
  far : Tendsto F atTop (𝓝 (edge e + n * π))

theorem Mode.decay (h : Mode k n e V F) : Tendsto (logLength k F) atTop atBot := by
  have t : Tendsto (lengthSlope k F) atTop (𝓝 (-sin (2 * edge e))) := by
    have x := h.far.const_mul 2
    have v := (continuous_cos.tendsto _).comp x
    have u := (continuous_sin.tendsto _).comp x
    have m := ((v.const_mul (-k)).div_atTop tendsto_id).sub u
    rw [zero_sub,show 2 * (edge e + n * π) = 2 * edge e + n * (2 * π) by ring,
      sin_add_nat_mul_two_pi] at m
    exact m
  obtain ⟨a,b⟩ := edge_bounds h.energy
  have p := sin_pos_of_pos_of_lt_pi (mul_pos two_pos a) (by linarith only [b,pi_pos])
  have j : -sin (2 * edge e) < -(sin (2 * edge e) / 2) := by linarith only [p]
  obtain ⟨R,l⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    (t.eventually (gt_mem_nhds j)))
  exact log_right (half_pos p) (l R le_rfl).1 (fun _ hr => length_step h.step hr)
    (fun _ i => (mem_Iio.mp (l _ i).2).le)

theorem Mode.reg (h : Mode k n e V F) : Regular (large k F) (small k F) :=
  h.regular h.decay

theorem Mode.level (h : Mode k n e V F) : e ∈ channelLevels k V :=
  ⟨by linarith only [h.energy.1],_,_,h.channel,h.reg⟩

theorem Mode.higher (h : Mode k n e V F) (g : Mode k m E V G) (j : n < m) : e < E := by
  by_contra! i
  have a := le_of_tendsto_of_tendsto g.far h.far
    (by filter_upwards [eventually_gt_atTop 0] with r hr using g.order h.toShot i hr)
  have b : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j
  linarith only [a, (edge_bounds h.energy).2, (edge_bounds g.energy).1,
    mul_le_mul_of_nonneg_right b pi_pos.le,pi_pos]

theorem Mode.unique (h : Mode k n e V F) (g : Mode k n E V G) : e = E := by
  have w {x y : ℝ} {X Y : ℝ → ℝ} (a : Mode k n x V X) (b : Mode k n y V Y)
      (i : x < y) : False := by
    have d := le_of_tendsto_of_tendsto a.far b.far
      (by filter_upwards [eventually_gt_atTop 0] with r hr using a.order b.toShot i.le hr)
    exact (edge_strict a.energy b.energy i).not_ge (le_of_add_le_add_right d)
  exact le_antisymm (not_lt.mp (w g h)) (not_lt.mp (w h g))

end Zitter.BoundElectron.Parity
