/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundShiftSlope
import Zitter.BoundTrialBound

/-!
# From a phase displacement to a sharp interval inequality
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {F G W : ℝ → ℝ} {E₀ e₀ L : ℝ}

/-- Comparison of two energies at once, allowing different angular
indices and a small component that changes sign. The reference solution
in channel n has constant ratio t. -/
theorem Channel.shift_bound_of (h : Channel k 1 e V P Q) (l : Regular P Q)
    (v : ∀ r, 0 < r → V r ≤ 0)
    (he : -1 < e) (p : ∀ r, 0 < r → 0 < P r)
    (df : ∀ r, 0 < r → HasDerivAt F
      ((1 + F r ^ 2) * (E - V r + spinTurn n r (F r))) r)
    (dg : ∀ r, 0 < r → HasDerivAt G
      ((1 + G r ^ 2) * (e₀ - W r + spinTurn k r (G r))) r)
    (b : ∀ r, 0 < r → spinTurn n r t = -(E₀ - W r))
    (i : ∀ r, 0 < r → F r ∈ Icc 0 t)
    (j : ∀ r, 0 < r → 0 < 1 + G r * turnRatio t (F r) ∧
      |turnRatio (G r) (turnRatio t (F r))| ≤ L)
    (o : ∀ r, 0 < r → spinTurn n r t ≤ spinTurn k r (G r) ∧
      spinLength k r (G r) < spinLength n r t) :
    E - e ≤ E₀ - e₀ ∧ (E - e = E₀ - e₀ → ∀ r, 0 < r → F r = t) := by
  let R := fun x => turnRatio (G x) (turnRatio t (F x))
  let H := fun r => spinTurn n r (F r) - spinTurn k r (R r) -
    (spinTurn n r t - spinTurn k r (G r))
  have d (r : ℝ) (hr : 0 < r) :
      HasDerivAt R ((1 + R r ^ 2) * (E - (E₀ - e₀) - V r + spinTurn k r (R r) + H r)) r :=
    shift_slope (df r hr) (dg r hr) (b r hr)
      (add_pos_of_pos_of_nonneg one_pos
        (mul_nonneg ((i r hr).1.trans (i r hr).2) (i r hr).1)) (j r hr).1
  have w (r : ℝ) (hr : 0 < r) : 0 ≤ H r ∧ (H r = 0 → F r = t) :=
    shift_positive (i r hr) (j r hr).1 (o r hr).1 (o r hr).2
  have a := h.trial_phase_of l v he p (fun r hr => (d r hr).continuousAt.continuousWithinAt)
    (fun r hr => (d r hr).hasDerivWithinAt) (fun r hr => (w r hr).1)
    (trial_end l.leftP (a := L) (by
      filter_upwards [self_mem_nhdsWithin] with r hr using (j r hr).2))
    (trial_end l.rightP (a := L) (by
      filter_upwards [eventually_gt_atTop 0] with r hr using (j r hr).2))
  exact ⟨by linarith only [a.1], fun eq r hr => (w r hr).2 (a.2 (by linarith) r hr)⟩

theorem Channel.shift_bound (h : Channel k 1 e V P Q) (l : Regular P Q) (v : Source V)
    (he : -1 < e) (p : ∀ r, 0 < r → 0 < P r)
    (df : ∀ r, 0 < r → HasDerivAt F
      ((1 + F r ^ 2) * (E - V r + spinTurn n r (F r))) r)
    (dg : ∀ r, 0 < r → HasDerivAt G
      ((1 + G r ^ 2) * (e₀ - W r + spinTurn k r (G r))) r)
    (b : ∀ r, 0 < r → spinTurn n r t = -(E₀ - W r))
    (i : ∀ r, 0 < r → F r ∈ Icc 0 t)
    (j : ∀ r, 0 < r → 0 < 1 + G r * turnRatio t (F r) ∧
      |turnRatio (G r) (turnRatio t (F r))| ≤ L)
    (o : ∀ r, 0 < r → spinTurn n r t ≤ spinTurn k r (G r) ∧
      spinLength k r (G r) < spinLength n r t) :
    E - e ≤ E₀ - e₀ ∧ (E - e = E₀ - e₀ → ∀ r, 0 < r → F r = t) := by
  exact h.shift_bound_of l (fun _ hr => v.nonpos hr) he p df dg b i j o

end Zitter.BoundElectron
