/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundDChannel

/-!
# A trial estimate without discarding the small Dirac component
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k m z E e u v g b c s t r : ℝ} {V P Q A D : ℝ → ℝ}

theorem Channel.ratio_slope (h : Channel k m E V P Q) (hr : 0 < r) (p : 0 < P r) :
    HasDerivAt (fun x => Q x / P x)
      (E - m - V r + 2 * k / r * (Q r / P r) + (m + E - V r) * (Q r / P r) ^ 2) r := by
  refine ((h.lower r hr).fun_div (h.upper r hr) p.ne').congr_deriv ?_
  field_simp
  ring

theorem Channel.trial_slope (h : Channel k m E V P Q) (f : Channel k m e (point z) A D)
    (hr : 0 < r) (p : 0 < P r) :
    let G := m + E - V r
    let J := m + e + z / r
    let T := Q r / P r * A r
    HasDerivAt (fun x => Q x / P x * A x ^ 2 - A x * D x)
      ((E - e - (V r - point z r)) * A r ^ 2 +
        (G * T ^ 2 - 2 * J * T * D r + J * D r ^ 2)) r := by
  refine (((h.ratio_slope hr p).mul ((f.upper r hr).pow 2)).sub
    ((f.upper r hr).mul (f.lower r hr))).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply, point]
  ring

private theorem trial_residue (C H v t x y : ℝ) (c : 0 < C) (l : 0 ≤ H)
    (a : v ≤ 0) (d : 0 ≤ v + t) :
    -((v + t) * (1 + t / C) * y ^ 2) ≤
      (C + H - v) * x ^ 2 - 2 * (C + t) * x * y + (C + t) * y ^ 2 := by
  apply le_of_mul_le_mul_left _ c
  have k : 0 ≤ C * H * x ^ 2 + C * -v * (x - y) ^ 2 +
      (C * (x - y) - (v + t) * y) ^ 2 + -v * (v + t) * y ^ 2 := by
    have := neg_nonneg.mpr a
    positivity
  field_simp
  linarith only [k]

theorem Channel.trial_bound (h : Channel k 1 E V P Q) (f : Channel k 1 e (point z) A D)
    (he : 0 < e) (j : e ≤ E)
    (hr : 0 < r) (p : 0 < P r) (v : point z r ≤ V r ∧ V r ≤ 0) :
    ∃ u, HasDerivAt (fun x => Q x / P x * A x ^ 2 - A x * D x) u r ∧
      (E - e) * A r ^ 2 - (V r - point z r) *
        (A r ^ 2 + (1 + z / r / (1 + e)) * D r ^ 2) ≤ u := by
  refine ⟨_, h.trial_slope f hr p, ?_⟩
  have a : 0 ≤ V r + z / r := by
    have b := v.1
    rw [point, neg_div] at b
    linarith
  have b := trial_residue (1 + e) (E - e) _ _ (Q r / P r * A r) (D r)
    (by positivity) (sub_nonneg.mpr j) v.2 a
  rw [point, neg_div]
  linarith only [b]

end Zitter.BoundElectron
