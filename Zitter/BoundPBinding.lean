/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPDoublet

/-!
# A test for the 2p interval using the lower state's binding energy
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {M B δ : ℝ}

/-- B is the positive binding energy of the lower member and δ is the
positive splitting, in the same units as the rest energy M. -/
theorem p_binding_algebra (hm : 0 < M) (i : 0 < e) (j : e < E)
    (h : E ^ 2 - e ^ 2 ≤ (1 - e ^ 2) ^ 2) (u : E < 1)
    (a : B = M * (1 - e)) (b : δ = M * (E - e)) :
    0 < B ∧ 0 < δ ∧ (M - B) * δ < 2 * B ^ 2 := by
  subst B δ
  have l := j.trans u
  have c : (1 - e ^ 2) ^ 2 < 4 * (1 - e) ^ 2 := by
    have y : (1 + e) ^ 2 < 4 := by nlinarith only [l,i]
    linarith only [mul_lt_mul_of_pos_right y (sq_pos_of_pos (sub_pos.mpr l))]
  have w : e * (E - e) < 2 * (1 - e) ^ 2 := by
    linarith only [c,h,sq_nonneg (E-e)]
  exact ⟨mul_pos hm (sub_pos.mpr l),mul_pos hm (sub_pos.mpr j),by
    linarith only [mul_lt_mul_of_pos_left w (sq_pos_of_pos hm)]⟩

theorem p_binding (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hm : 0 < M) :
    let B := M * (1 - channelEnergy μ 1)
    let δ := M * spinOrbitGap μ 1
    0 < B ∧ 0 < δ ∧ (M - B) * δ < 2 * B ^ 2 := by
  have v := p_doublet hz hu
  have i := (channel_minimum μ (k := 1) (by norm_num) hz hu).2.1
  have j := (channel_minimum μ (k := -2) (by norm_num) hz hu).2.1
  rw [spinOrbitGap,show (1 : ℝ) + 1 = 2 by norm_num]
  exact p_binding_algebra hm i.1 v.1 v.2.2.1 j.2 rfl rfl

/-- An upper bound on the fitted rest energy from spectroscopy alone.
The inequality is deliberately a little weaker than the sharp quartic. -/
theorem p_mass_ceiling (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (hm : 0 < M) (a : B = M * (1 - channelEnergy μ 1))
    (b : δ = M * spinOrbitGap μ 1) :
    M < B + 2 * B ^ 2 / δ := by
  obtain ⟨_,p,h⟩ := p_binding hz hu hm
  rw [a,b, ← sub_lt_iff_lt_add', lt_div_iff₀ p]
  exact h

end Zitter.BoundElectron
