/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertComparison

/-!
# A comparison certificate needs no unknown initial direction
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

variable {σ δ w X : ℝ} {n m l : ℕ}


theorem Shot.compare_curve (f : Shot k 1 V F)
    (d : ∀ r, 0 < r → HasDerivAt H (G r) r)
    (g : ∀ᶠ r in 𝓝[>] 0, |H r - startAngle k| < π / 4)
    (q : ∀ r, 0 < r → 0 < σ * (phaseField k 1 V r (H r) - G r))
    (p : 0 < a)
    (t : Tendsto (fun r => r * (σ * (phaseField k 1 V r (H r) - G r))) (𝓝[>] 0) (𝓝 a))
    (hr : 0 < r) : 0 < σ * (F r - H r) := by
  obtain ⟨b,_,i,w⟩ := f.origin
  have m := w.mono (fun _ j => j.trans_lt i)
  have l : ∀ᶠ x in 𝓝[>] 0, -(2 * |σ|) * x + x + x *
      (σ * (phaseField k 1 V x (H x) - G x)) > a / 2 := by
    have e : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have v := ((e.const_mul (-(2 * |σ|))).add e).add t
    rw [mul_zero,zero_add,zero_add] at v
    exact v.eventually (lt_mem_nhds (half_lt_self p))
  refine rises_from_zero (H := fun x => σ * (F x - H x))
    (fun _ hx => ((f.step _ hx).sub (d _ hx)).const_mul _) ?_ (half_pos p)
      (a := -(|σ| * (π / 2))) ?_ ?_ hr
  · intro x hx j
    have s := q x hx
    rcases mul_eq_zero.mp j with a|a
    · rw [a,zero_mul] at s
      exact (lt_irrefl _ s).elim
    rw [sub_eq_zero.mp a]
    exact s
  · filter_upwards [m,g] with x b c
    apply (abs_le.mp _).1
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (abs_sub_le _ (startAngle k) _).trans (by
      rw [abs_sub_comm (startAngle k)]
      linarith only [b,c])
  filter_upwards [self_mem_nhdsWithin,m,g,l] with x hx b c y
  intro j
  have s := mul_le_mul_of_nonneg_right
    (origin_delta (mem_Ioi.mp hx) b c j 1 V) (mem_Ioi.mp hx).le
  rw [sub_le_iff_le_add,div_le_iff₀ (mem_Ioi.mp hx)]
  linarith only [s,y]

end Zitter.BoundElectron.Parity
