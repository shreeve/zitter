/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTestVariation

/-!
# Two free families for count-based inference
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z k L r : ℝ}

def rationalCurve (k L r : ℝ) := k * r / (L + r)
def rootCurve (k L r : ℝ) := k * r / √(L ^ 2 + r ^ 2)

theorem rational_deriv (k : ℝ) (p : 0 ≤ L) (hr : 0 < r) :
    HasDerivAt (rationalCurve k L) (k * L / (L + r) ^ 2) r := by
  have i := hasDerivAt_id' r
  refine ((i.const_mul k).div (i.const_add L) (add_pos_of_nonneg_of_pos p hr).ne').congr_deriv ?_
  ring

theorem rational_curve (p : 0 ≤ L) (h : k ∈ Ioc 0 (ratio z)) :
    CountCurve z (rationalCurve k L) := by
  have q := h.1
  refine ⟨?_, fun _ hr => (rational_deriv k p hr).differentiableAt, ?_, ?_⟩
  · intro r hr
    unfold rationalCurve
    refine ⟨by positivity, le_trans ?_ h.2⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · intro r hr
    rw [(rational_deriv k p hr).deriv, rationalCurve]
    refine ⟨by positivity, ?_⟩
    field_simp
    linarith
  intro r hr
  have d := (hasDerivAt_const r (k * L)).div (((hasDerivAt_id' r).const_add L).pow 2)
    (by change (L + r) ^ 2 ≠ 0; positivity)
  refine ⟨_, d.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hr] with x hx using (rational_deriv k p hx).deriv), ?_⟩
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply, zero_mul, zero_sub]
  exact div_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity)) (sq_nonneg _)

theorem curve_sqrt (L : ℝ) (hr : 0 < r) :
    HasDerivAt (fun r => √(L ^ 2 + r ^ 2)) (r / √(L ^ 2 + r ^ 2)) r := by
  refine ((((hasDerivAt_id' r).pow 2).const_add (L ^ 2)).sqrt
    (by change L ^ 2 + r ^ 2 ≠ 0; positivity)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
  field_simp

theorem root_deriv (k L : ℝ) (hr : 0 < r) :
    HasDerivAt (rootCurve k L) (k * L ^ 2 / √(L ^ 2 + r ^ 2) ^ 3) r := by
  have i : 0 < L ^ 2 + r ^ 2 := by positivity
  refine (((hasDerivAt_id' r).const_mul k).div (curve_sqrt L hr)
    (Real.sqrt_pos.mpr i).ne').congr_deriv ?_
  field_simp
  rw [Real.sq_sqrt i.le]
  ring

theorem root_curve (L : ℝ) (h : k ∈ Ioc 0 (ratio z)) :
    CountCurve z (rootCurve k L) := by
  have q := h.1
  refine ⟨?_, fun _ hr => (root_deriv k L hr).differentiableAt, ?_, ?_⟩
  · intro r hr
    unfold rootCurve
    refine ⟨by positivity, le_trans ?_ h.2⟩
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by nlinarith)) q.le
  · intro r hr
    rw [(root_deriv k L hr).deriv, rootCurve]
    refine ⟨by positivity, ?_⟩
    field_simp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith
  intro r hr
  have d := (hasDerivAt_const r (k * L ^ 2)).div ((curve_sqrt L hr).pow 3)
    (by change √(L ^ 2 + r ^ 2) ^ 3 ≠ 0; positivity)
  refine ⟨_, d.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hr] with x hx using (root_deriv k L hx).deriv), ?_⟩
  simp only [Nat.cast_ofNat, Nat.reduceSub, Pi.pow_apply, zero_mul, zero_sub]
  exact div_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity)) (sq_nonneg _)

/-- Both parameter families used in the numerical count test are
admissible for the stated coupling range, including L = 0. -/
theorem explicit_tests (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (hg : 1 / 2 ≤ root z)
    (p : 0 ≤ L) (h : k ∈ Ioc 0 (ratio z)) :
    CumulativeWeight m z (testWeight m (rationalCurve k L)) ∧
      CumulativeWeight m z (testWeight m (rootCurve k L)) :=
  ⟨(rational_curve p h).cumulative hm hz hu hg, (root_curve L h).cumulative hm hz hu hg⟩

end Zitter.BoundElectron
