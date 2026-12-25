/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCurvature

/-!
# A magnetic estimate for arbitrary nonnegative trial densities
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {z h b k x m r : ℝ} {n : ℝ → ℝ}

/-- Select the angle using a scalar quadratic, clamping only when a
trial density would put the maximum outside the physical interval. -/
def bestRatio (z h b k : ℝ) :=
  if angleResidual h b k 0 ≤ 0 then 0 else
  if 0 ≤ angleResidual h b k (ratio z) then ratio z else
  (2 * b - k) / (2 * h + √((2 * h) ^ 2 + (2 * b) ^ 2 - k ^ 2))

theorem angleResidual_root (hh : 0 ≤ h) (hb : 0 ≤ b) (hx : x ∈ Icc (0 : ℝ) 1)
    (u : k < 2 * b) (e : angleResidual h b k x = 0) :
    (2 * b - k) / (2 * h + √((2 * h) ^ 2 + (2 * b) ^ 2 - k ^ 2)) = x := by
  have p := hx.1
  have q : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.2]
  let T := (2 * h * (1 - x ^ 2) + 4 * b * x) / (1 + x ^ 2)
  have i : 0 ≤ T := by unfold T; positivity
  have a := (sub_eq_zero.mp e).symm
  have v : (2 * h) ^ 2 + (2 * b) ^ 2 - k ^ 2 = T ^ 2 := by
    rw [a]
    unfold T
    field_simp
    ring
  have j : 2 * b - k = x * (2 * h + T) := by
    rw [a]
    unfold T
    field_simp
    ring
  rw [v, Real.sqrt_sq i, div_eq_iff]
  · exact j
  have n : 0 < x * (2 * h + T) := j ▸ sub_pos.mpr u
  exact (pos_of_mul_pos_right n p).ne'

theorem bestRatio_spec (hz : 0 < z) (hu : z < 1) (hh : 0 ≤ h) (hb : 0 ≤ b) (k : ℝ) :
    SlopeChoice z h b k (bestRatio z h b k) := by
  have p := ratio_pos hz
  unfold bestRatio
  split
  next t => exact ⟨left_mem_Icc.mpr p.le, fun v => (lt_irrefl _ v).elim, fun _ => t⟩
  next v =>
    split
    next t => exact ⟨right_mem_Icc.mpr p.le, fun _ => t, fun q => (lt_irrefl _ q).elim⟩
    next t =>
      have c : Continuous (angleResidual h b k) := by
        unfold angleResidual
        fun_prop (disch := intro x; positivity)
      have i := lt_of_not_ge v
      obtain ⟨x, hx, j⟩ := intermediate_value_Icc' p.le c.continuousOn
        (show (0 : ℝ) ∈ Icc _ _ from ⟨(lt_of_not_ge t).le, i.le⟩)
      have a : k < 2 * b := by simpa [angleResidual] using i
      rw [angleResidual_root hh hb ⟨hx.1, hx.2.trans (ratio_lt_one hz hu).le⟩ a j]
      exact ⟨hx, fun _ => j.ge, fun _ => j.le⟩

theorem choice_wrong (hz : 0 < z) : ¬ SlopeChoice z 1 1 0 0 := by
  intro h
  have i := h.2.2 (ratio_pos hz)
  norm_num [angleResidual] at i

/-- A bounded scalar observable defined even if the trial density has
zeros or its slope is incompatible with a physical ground state. -/
def trialRatio (m z : ℝ) (n : ℝ → ℝ) (r : ℝ) :=
  bestRatio z (m * n r) (n r / r) (deriv n r)

def trialScalar (m z : ℝ) (n : ℝ → ℝ) (r : ℝ) :=
  scalarPart (trialRatio m z n r) * n r

def trialMean (m z : ℝ) (n : ℝ → ℝ) :=
  (∫ r in Ioi (0 : ℝ), trialScalar m z n r) / ∫ r in Ioi (0 : ℝ), n r

def trialG (m z : ℝ) (n : ℝ → ℝ) := 2 / 3 * (1 + 2 * trialMean m z n)

theorem TrialDensity.choice (u : TrialDensity n) (hm : 0 < m) (hz : 0 < z)
    (hu : z < 1) (hr : 0 < r) :
    SlopeChoice z (m * n r) (n r / r) (deriv n r) (trialRatio m z n r) :=
  bestRatio_spec hz hu (mul_nonneg hm.le (u.nonneg _ hr)) (div_nonneg (u.nonneg _ hr) hr.le) _

end Zitter.BoundElectron
