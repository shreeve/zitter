/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPhaseBarrier

/-!
# A common shooting condition for positive and screened charges
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The radial velocity at angle π/4 changes sign at most once, from
negative to positive. The sufficient conditions below use two distinct
monotonicity arguments. -/
structure PhaseSource (k : ℝ) (V : ℝ → ℝ) : Prop where
  potential : MonotoneOn V (Ioi 0)
  nonpos : ∀ {r}, 0 < r → V r ≤ 0
  upper : ∀ {E r s}, 0 ≤ E → 0 < r → r ≤ s →
    (phaseField k E V s (π / 4) ≤ 0 → phaseField k E V r (π / 4) ≤ 0) ∧
    (0 ≤ phaseField k E V r (π / 4) → 0 ≤ phaseField k E V s (π / 4))

theorem phase_above (k E : ℝ) (V : ℝ → ℝ) (hr : 0 < r) :
    r * phaseField k E V r (π / 4) = r * E + effective V r + k := by
  rw [phaseField, show 2 * (π / 4) = π / 2 by ring, cos_pi_div_two, sin_pi_div_two, effective]
  field_simp
  ring

theorem Source.phase (v : Source V) (k : ℝ) : PhaseSource k V := by
  refine ⟨v.potential,fun hr => v.nonpos hr,?_⟩
  intro E r s h hr hs
  have t := hr.trans_le hs
  have b : r * phaseField k E V r (π / 4) ≤ s * phaseField k E V s (π / 4) := by
    rw [phase_above k E V hr, phase_above k E V t]
    exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_right hs h)
      (v.charge hr t hs)) _
  exact ⟨fun i => nonpos_of_mul_nonpos_right (b.trans (mul_nonpos_of_nonneg_of_nonpos t.le i)) hr,
    fun i => nonneg_of_mul_nonneg_right ((mul_nonneg hr.le i).trans b) t⟩

theorem phase_reject (k : ℝ) : ¬ PhaseSource k (fun _ => 1) :=
  fun h => one_pos.not_ge (h.nonpos one_pos)

/-- Another sufficient condition. It allows the effective charge to
*decrease* while the potential is still attractive. -/
theorem phase_of_edge (hk : k ≤ -1 ∨ 1 ≤ k)
    (v : MonotoneOn V (Ioi 0)) (p : ∀ r, 0 < r → V r ≤ 0)
    (d : MonotoneOn (fun r => -V r - 1 / r) (Ioi 0)) : PhaseSource k V := by
  refine ⟨v,fun hr => p _ hr,?_⟩
  intro E r s h hr hs
  have t := hr.trans_le hs
  simp only [phaseField, show 2 * (π / 4) = π / 2 by ring, cos_pi_div_two,
    sin_pi_div_two, mul_one, sub_zero]
  rcases hk with i|i
  · have l := d hr t hs
    dsimp only at l
    have y : (-(k+1)) * (1 / s) ≤ (-(k+1)) * (1 / r) :=
      mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hr hs) (by linarith only [i])
    rw [← mul_div_assoc,← mul_div_assoc,mul_one] at y
    rw [neg_div,neg_div,add_div,add_div] at y
    constructor <;> intro j <;> linarith only [l,y,j]
  have u := zero_lt_one.trans_le i
  exact ⟨fun j => False.elim (by linarith only [j,h,p s t,div_pos u t]),
    fun _ => by linarith only [h,p s t,div_pos u t]⟩

end Zitter.BoundElectron
