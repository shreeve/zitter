/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCriticalBoundary

/-!
# Comparison with a zero-binding wave in the free exterior
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {n : ℕ}

theorem Shot.under_free (h : Shot k e V F) (ha : 0 < a) (i : a ≤ r)
    (p : ∀ x ∈ Icc a r, e - V x ≤ 1) (j : F a ≤ target k n a) : F r ≤ target k n r := by
  have t := scalar_barrier (F := fun x => F x - target k n x) (K := 2 + 2 * |k| / a) ha i
    (fun x hx => (h.step x hx).sub (target_step _ _ hx)) (fun x hx => by
      have d := (abs_le.mp (phase_lip k e ha hx.1 V (F x) (target k n x))).2
      unfold phaseField at *
      linarith only [d,p x hx])
  exact sub_nonpos.mp (t.1 (sub_nonpos.mpr j))

theorem Shot.over_free (h : Shot k e V F) (ha : 0 < a) (i : a ≤ r)
    (p : ∀ x ∈ Icc a r, 1 ≤ e - V x) (j : target k n a < F a) : target k n r < F r := by
  have t := scalar_barrier (F := fun x => target k n x - F x) (K := 2 + 2 * |k| / a) ha i
    (fun x hx => (target_step _ _ hx).sub (h.step x hx)) (fun x hx => by
      have d := (abs_le.mp (phase_lip k e ha hx.1 V (target k n x) (F x))).2
      unfold phaseField at *
      linarith only [d,p x hx])
  exact lt_of_not_ge (fun u => j.not_ge (sub_nonneg.mp (t.2 (sub_nonneg.mpr u))))

theorem Mode.outside (h : Mode k n e V F) (ha : 0 < a)
    (p : ∀ x, a ≤ x → V x = 0) : target k n a < F a := by
  by_contra! i
  have j := le_of_tendsto_of_tendsto h.far (target_limit k n) (by
    filter_upwards [eventually_ge_atTop a] with r hr
    exact h.under_free ha hr (fun _ hx => by rw [p _ hx.1,sub_zero]; exact h.energy.2.le) i)
  linarith only [j,(edge_bounds h.energy).1]

end Zitter.BoundElectron.Parity
