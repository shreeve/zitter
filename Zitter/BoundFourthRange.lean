/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFourthMatch

/-!
# The exact energy interval at two fixed nuclear moments
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z w E : ℝ} {A H : ℝ≥0}

/-- Exact second and fourth moments. A center plus one shell gives
the lower endpoint. The thin shell at A remains the supremum even
though it has too small a fourth moment to be admissible. -/
theorem fourth_energy_range (hm : 0 < m) (hz : 0 < z) (hu : z < 1)
    (ha : 0 < (A : ℝ)) (hH : (A : ℝ) < H) (pw : 0 ≤ w) (qw : w ≤ z)
    (e : w * (H : ℝ) ^ 2 = z * (A : ℝ) ^ 2) :
    (∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧ μ.real univ = z ∧
      Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ ∧
      Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 4) μ ∧
      (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) = z * (A : ℝ) ^ 2 ∧
      (∫ R : ℝ≥0, (R : ℝ) ^ 4 ∂μ) = z * (A : ℝ) ^ 2 * (H : ℝ) ^ 2 ∧
      IsLeast (finiteLevels m (shells μ)) E) ↔
    E ∈ Ico (orbital (endpoints z w H) m).E (orbital (singleShell z A) m).E := by
  have e4 : w * (H : ℝ) ^ 4 = z * (A : ℝ) ^ 2 * (H : ℝ) ^ 2 := by rw [← e]; ring
  constructor
  · rintro ⟨μ, i, v, j, k, x, y, l⟩
    subst z
    rw [l.unique (orbital_spec μ hm hz hu).finite_least]
    have h := sharp_rms_ceiling μ hm hz hu ha j x.le
    refine ⟨(sharp_fourth_floor μ hm hz hu pw qw j k (e.trans x.symm).le
      (y.trans e4.symm).le).1, h.1.lt_of_ne (fun u => ?_)⟩
    conv_lhs at y => rw [h.2.mp u, single_eval hz.le]
    have g := pow_lt_pow_left₀ hH ha.le (by decide : 2 ≠ 0)
    linarith only [y, mul_lt_mul_of_pos_left g (show 0 < μ.real univ * (A : ℝ) ^ 2 by positivity)]
  · rintro ⟨l, u⟩
    have a := endpoints_total pw qw H
    have b := single_total hz.le A
    have d := (endpoints_square pw qw H).trans e
    have f := (endpoints_fourth pw qw H).trans e4
    have x := orbital_strict (endpoints z w H) hm (by rwa [a]) (by rwa [a])
      (second_positive _ (by rw [d]; positivity))
    rw [finiteShift, a, sub_pos, lt_div_iff₀ hm, mul_comm] at x
    obtain ⟨S, ⟨_, y⟩, _⟩ := shell_calibration hm hz hu (x.trans_le l)
      (u.trans (orbital_spec _ hm (by rwa [b]) (by rwa [b])).bound)
    have st : (S.toNNReal : ℝ) < A := by
      rw [← y, shellEnergy] at u
      exact (shell_monotone hm hz hu).lt_iff_lt.mp u
    obtain ⟨ν, i, c, j, k, p, q, h⟩ := match_fourth hm hz hu st hH
    rw [show (orbital (singleShell z S.toNNReal) m).E = E from y] at h
    obtain ⟨t, ht, r⟩ := blend_energy hm hz hu a c l h.le
    have v := blend_total ht a c
    have j' := blend_eval ht (endpoints_int z w H _) j
    have k' := blend_eval ht (endpoints_int z w H _) k
    refine ⟨_, inferInstance, v, j'.1, k'.1, ?_, ?_, ?_⟩
    · rw [j'.2, d, p]; ring
    · rw [k'.2, f, q]; ring
    · rw [← r]
      exact (orbital_spec _ hm (by rwa [v]) (by rwa [v])).finite_least

end Zitter.BoundElectron
