/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFourth
import Zitter.BoundInverse

/-!
# Matching two charge moments with a prescribed inner radius
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z : ℝ} {S A H : ℝ≥0}

theorem shell_monotone (hm : 0 < m) (hz : 0 < z) (hu : z < 1) :
    StrictMono (fun R : ℝ≥0 => (orbital (singleShell z R) m).E) := by
  intro X Y h
  simpa only [shellEnergy, Real.toNNReal_coe] using
    shell_rises hm hz hu (show (X : ℝ) ∈ Ici 0 from X.prop)
      (show (Y : ℝ) ∈ Ici 0 from Y.prop) h

/-- A two-shell competitor with exact moments and level at least that of
the inner shell. The remote shell has no fixed upper radius. -/
theorem match_fourth (hm : 0 < m) (hz : 0 < z) (hu : z < 1)
    (p : (S : ℝ) < A) (q : (A : ℝ) < H) :
    ∃ ν : Measure ℝ≥0, IsFiniteMeasure ν ∧ ν.real univ = z ∧
      Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) ν ∧
      Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 4) ν ∧
      (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂ν) = z * (A : ℝ) ^ 2 ∧
      (∫ R : ℝ≥0, (R : ℝ) ^ 4 ∂ν) = z * (A : ℝ) ^ 2 * (H : ℝ) ^ 2 ∧
      (orbital (singleShell z S) m).E < (orbital ν m).E := by
  have v := pow_lt_pow_left₀ p S.prop (by decide : 2 ≠ 0)
  have k := pow_lt_pow_left₀ q A.prop (by decide : 2 ≠ 0)
  have a := lt_of_le_of_lt S.prop p
  let X := (A : ℝ) ^ 2 * ((H : ℝ) ^ 2 - (S : ℝ) ^ 2) / ((A : ℝ) ^ 2 - (S : ℝ) ^ 2)
  have e : X * ((A : ℝ) ^ 2 - (S : ℝ) ^ 2) =
      (A : ℝ) ^ 2 * ((H : ℝ) ^ 2 - (S : ℝ) ^ 2) :=
    div_mul_cancel₀ _ (sub_pos.mpr v).ne'
  have u : (A : ℝ) ^ 2 < X := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr v).le
    rw [e]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  let T : ℝ≥0 := ⟨√X, by positivity⟩
  have b : (T : ℝ) ^ 2 = X := Real.sq_sqrt ((sq_nonneg _).trans u.le)
  have w : S < T := by
    change (S : ℝ) < (T : ℝ)
    nlinarith [T.prop]
  let t := ((A : ℝ) ^ 2 - (S : ℝ) ^ 2) / (X - (S : ℝ) ^ 2)
  have d := sub_pos.mpr (v.trans u)
  have i : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr v) d, (div_lt_one d).mpr (by linarith)⟩
  have h := Ioo_subset_Icc_self i
  have jt := div_mul_cancel₀ ((A : ℝ) ^ 2 - (S : ℝ) ^ 2) d.ne'
  change t * (X - (S : ℝ) ^ 2) = _ at jt
  have j := blend_eval h (single_int z S (fun r => (r : ℝ) ^ 2)) (single_int z T _)
  have l := blend_eval h (single_int z S (fun r => (r : ℝ) ^ 4)) (single_int z T _)
  have c := single_total hz.le S
  have f := single_total hz.le T
  refine ⟨_, inferInstance, blend_total h c f, j.1, l.1, ?_, ?_, ?_⟩
  · rw [j.2, single_eval hz.le, single_eval hz.le, b]
    linear_combination z * jt
  · rw [l.2, single_eval hz.le, single_eval hz.le,
      show (T : ℝ) ^ 4 = X ^ 2 by rw [← b]; ring]
    linear_combination z * (X + (S : ℝ) ^ 2) * jt + z * e
  · have y := shell_monotone hm hz hu w
    have ne : singleShell z S ≠ singleShell z T :=
      fun r => y.ne (congrArg (fun μ => (orbital μ m).E) r)
    refine lt_trans ?_ (energy_strict_concave _ _ hm (by rwa [c]) (by rwa [c])
      (by rwa [f]) (by rwa [f]) ne i)
    linarith only [mul_pos i.1 (sub_pos.mpr y)]

end Zitter.BoundElectron
